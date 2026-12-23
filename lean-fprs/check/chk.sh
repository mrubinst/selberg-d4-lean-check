#!/bin/bash
# Independent check of SF.main (FPRS variant, Theorem 1.5) on cpu162, from fresh copies.
#  w   : fresh build, #print axioms, leanchecker replay of our modules, leanexport, six kernels
#  cmp : comparator only (`lake comparator --paranoid`), never compiled by us before
# Each has its own fresh clone of Gu–Iskander's library (pinned commit). Everything runs under sb35.sh nonet,
# except `lake exe cache get` (sb35.sh net, TCP 443 only), which runs no repository code.
ulimit -n $(ulimit -Hn); ulimit -s unlimited 2>/dev/null || true
B=/tmp/mrubinst_claude_fprslean; C=$B/chk; Z=/u/mrubinst/zrh/bin
TB=/u/mrubinst/.elan/toolchains/leanprover--lean4---v4.35.0/bin
GI=/tmp/mrubinst_claude_sd10lean/ws/gi
GICOMMIT=21907d939437288abdd4844a940c44a18998a55a; GITREE=ef45250e9d5fc9cf9d14fd106f1c6ceb91ce52d1; THM=SF.main; THREADS=32
mkdir -p $C/logs $C/kernels $C/replay
st(){ echo "$(date -u +%FT%TZ) $(hostname -s) $*" >> $C/STAGES; }
sb(){ $Z/sb35.sh "$@"; }
st "begin; sources sha256 $(sha256sum $C/src.tar | cut -c1-16)"
for d in w cmp; do
  rm -rf $C/$d; mkdir -p $C/$d/proj && cd $C/$d/proj && tar xf $C/src.tar || { st "untar FAILED"; exit 1; }
  git clone -q $GI gi && git -C gi checkout -q $GICOMMIT || { st "clone gi FAILED"; exit 1; }
  h=$(git -C gi rev-parse HEAD) t=$(git -C gi rev-parse HEAD^{tree})
  [ "$h" = "$GICOMMIT" ] && [ "$t" = "$GITREE" ] || { st "gi commit/tree MISMATCH $h $t"; exit 1; }
  sed -i 's#path = "../gi/lean"#path = "gi/lean"#' lakefile.toml
  sed -i 's#"dir": "../gi/lean"#"dir": "gi/lean"#' lake-manifest.json
  st "fresh copy $d: gi commit $h tree $t"
done
cp $C/w/proj/check/OurAxioms.lean $C/w/proj/
cp $C/cmp/proj/check/SFChallenge.lean $C/cmp/proj/check/SFChallengeInputs.lean $C/cmp/proj/check/SFChallengeFPRS.lean $C/cmp/proj/check/comparator.json $C/cmp/proj/
# our challenge module is named SFChallenge: the GRH package has its own module `Challenge`
printf '\n[[lean_lib]]\nname = "SFChallenge"\nglobs = ["SFChallenge", "SFChallengeInputs", "SFChallengeFPRS"]\n' >> $C/cmp/proj/lakefile.toml
FP=()
for d in w cmp; do
  ( t0=$(date +%s); cd $C/$d/proj && sb net $C/$d -- lake exe cache get > $C/logs/fetch.$d.log 2>&1; st "fetch $d rc=$? $(( $(date +%s)-t0 ))s: $(tail -1 $C/logs/fetch.$d.log | cut -c1-80)" ) &
  FP+=($!)
done; wait "${FP[@]}"
( st "comparator begin (lake comparator --paranoid, inner sandbox disabled, inside sb35 nonet)"; t0=$(date +%s)
  cd $C/cmp/proj && sb nonet $C/cmp -- lake comparator --paranoid --config comparator.json --inadvisably-no-sandbox > $C/logs/comparator.log 2>&1; rc=$?
  st "comparator rc=$rc $(( $(date +%s)-t0 ))s: $(grep -v -e landrun -e '^\s*$' $C/logs/comparator.log | tail -1 | cut -c1-160)" ) &
CMP=$!
cd $C/w/proj; st "build begin"; t0=$(date +%s)
sb nonet $C/w -- lake build SelbergFPRS > $C/logs/build.log 2>&1; rc=$?
st "build rc=$rc $(( $(date +%s)-t0 ))s; errors $(grep -c '^error' $C/logs/build.log); sorry-warnings $(grep -c "declaration uses .sorry" $C/logs/build.log); $(grep -oE 'Build completed successfully[^)]*\)?' $C/logs/build.log | tail -1)"
[ $rc -eq 0 ] || { wait; st "finished (build failed)"; exit 1; }
sb nonet $C/w -- lake env lean OurAxioms.lean > $C/logs/our_axioms.out 2>&1
st "axioms: $(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' $C/logs/our_axioms.out)/$(grep -c '#print' OurAxioms.lean) theorems with exactly [propext, Classical.choice, Quot.sound]; sorryAx $(grep -c sorryAx $C/logs/our_axioms.out)"
( ls SelbergFPRS/*.lean SelbergFPRS/*/*.lean SelbergFPRS/*/*/*.lean 2>/dev/null | sed 's/\.lean$//; s#/#.#g'; echo SelbergFPRS ) > $C/replay/modules
( : > $C/replay/ok; : > $C/replay/bad; mkdir -p $C/replay/logs
  xargs -P 32 -I{} bash -c "$Z/sb35.sh nonet $C/w -- lake env leanchecker {} > $C/replay/logs/{}.log 2>&1 && echo {} >> $C/replay/ok || echo {} >> $C/replay/bad" < $C/replay/modules
  st "leanchecker replay of our $(wc -l < $C/replay/modules) modules: ok=$(wc -l < $C/replay/ok) bad=$(wc -l < $C/replay/bad)" ) &
EXP=$C/w/export.ndjson; K=$C/kernels
AX="propext Quot.sound Classical.choice"
PRIM="Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
st "export begin (leanexport SelbergFPRS.Main -- $THM)"; t0=$(date +%s)
sb nonet $C/w -- lake env leanexport SelbergFPRS.Main -- $PRIM $THM $AX > $EXP.tmp 2> $K/export.err; rc=$?
if [ $rc -eq 0 ] && [ -s $EXP.tmp ]; then mv -f $EXP.tmp $EXP; sha256sum $EXP | cut -c1-64 > $K/export.sha256
  st "export ok $(( $(date +%s)-t0 ))s $(du -h $EXP | cut -f1) $(wc -l < $EXP) lines sha256=$(cut -c1-16 $K/export.sha256)"
else st "export FAILED rc=$rc: $(tail -1 $K/export.err | cut -c1-160)"; wait; st "finished"; exit 1; fi
printf '{"use_stdin":false,"export_file_path":"%s","permitted_axioms":["propext","Quot.sound","Classical.choice"],"unpermitted_axiom_hard_error":true,"num_threads":%d,"nat_extension":true,"string_extension":true}' "$EXP" $THREADS > $C/w/nanoda.json
kcmd(){ case $1 in
  lean) echo "$TB/leanchecker --silent --from-export $EXP";; paranoid) echo "$TB/leanchecker-paranoid --silent --from-export $EXP";;
  lean4lean) echo "$TB/lean4lean --import $EXP";; nanoda) echo "$TB/nanoda_bin $C/w/nanoda.json";;
  conleche) echo "$TB/con-leche --jobs=$THREADS $EXP";; conron) echo "$TB/con-ron --jobs=$THREADS $EXP";; esac; }
for k in nanoda lean conron conleche paranoid lean4lean; do
  ( c=$(kcmd $k); st "kernel $k begin"; t0=$(date +%s)
    sb nonet $C/w -- $c > $K/$k.log 2>&1; rc=$?; dt=$(( $(date +%s)-t0 ))
    if [ $rc -eq 0 ]; then st "kernel $k ok ${dt}s: $(grep -v landrun $K/$k.log | tail -1 | cut -c1-100)"
    else st "kernel $k FAILED rc=$rc ${dt}s: $(grep -v landrun $K/$k.log | tail -1 | cut -c1-140)"; fi ) &
done
wait
st "finished"
