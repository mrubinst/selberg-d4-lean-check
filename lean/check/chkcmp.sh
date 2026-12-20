#!/bin/bash
# Rerun of the comparator stage only (first run picked up the GRH package's own `Challenge` module).
ulimit -n $(ulimit -Hn); ulimit -s unlimited 2>/dev/null || true
B=/tmp/mrubinst_claude_sd4lean; C=$B/chk; Z=/u/mrubinst/zrh/bin
st(){ echo "$(date -u +%FT%TZ) $(hostname -s) $*" >> $C/STAGES; }
cd $C/cmp/proj || exit 1
rm -f Challenge.lean; cp $C/fix/SD4Challenge.lean $C/fix/comparator.json . && cp $C/fix/SD4Challenge.lean $C/fix/comparator.json $C/fix/mkchallenge.py check/
grep -q 'name = "SD4Challenge"' lakefile.toml || printf '\n[[lean_lib]]\nname = "SD4Challenge"\n' >> lakefile.toml
st "comparator rerun begin (challenge module renamed SD4Challenge; lake comparator --paranoid, inner sandbox disabled, inside sb35 nonet)"; t0=$(date +%s)
$Z/sb35.sh nonet $C/cmp -- lake comparator --paranoid --config comparator.json --inadvisably-no-sandbox > $C/logs/comparator2.log 2>&1; rc=$?
st "comparator rc=$rc $(( $(date +%s)-t0 ))s: $(grep -v -e landrun -e '^\s*$' $C/logs/comparator2.log | tail -1 | cut -c1-160)"
