#!/bin/bash
# Pull the stage log and small logs from cpu162, copy the Lean sources, regenerate index.html.
# Commits and pushes only if PUSH=1 (the repository is not published yet).
cd "$(dirname "$0")"
UW="ssh -o BatchMode=yes -o ConnectTimeout=20 -J mrubinst@biglinux.math.uwaterloo.ca mrubinst@cpu162"
C=/tmp/mrubinst_claude_sd4lean/chk
# The check is finished; if the build machine cannot be reached, keep the last stage log.
if st=$($UW "cat $C/STAGES"); then { echo "now=$(date -u +'%Y-%m-%d %H:%M UTC')"; echo '--- stages'; echo "$st"; } > remote.txt
else echo "cpu162 unreachable; using the saved stage log"; sed -i '' "1s/.*/now=$(date -u +'%Y-%m-%d %H:%M UTC')/" remote.txt; fi
mkdir -p logs kernels replay
[ -n "$st" ] && $UW "cd $C && tar cf - \$(ls logs/our_axioms.out logs/comparator3.log replay/ok replay/bad kernels/*.log kernels/export.sha256 2>/dev/null | xargs -r ls -l | awk '\$5<2000000{print \$NF}')" | tar xf - 2>/dev/null
L=../expository/selberg_counterexample/lean_d4
mkdir -p lean paper && rsync -a --delete --exclude .lake --exclude '.DS_Store' $L/SelbergD4 $L/SelbergD4.lean $L/lakefile.toml $L/lake-manifest.json $L/lean-toolchain $L/check $L/notes $L/README.md lean/
cp -f ../expository/selberg_counterexample/selberg-d4.pdf paper/
python3 -I gen.py > /dev/null || exit 1
if [ "$PUSH" = 1 ]; then git add -A; git diff --cached --quiet || { git commit -qm "status $(date -u +'%Y-%m-%d %H:%M UTC')"; git push -q origin HEAD:main; }; fi
tail -1 STAGES 2>/dev/null; tail -2 remote.txt
