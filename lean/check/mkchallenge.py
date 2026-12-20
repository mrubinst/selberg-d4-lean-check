# Builds check/Challenge.lean from the frozen Inputs.lean and Statement.lean (verbatim bodies),
# importing only Mathlib and Gu–Iskander's Statement.lean.  Usage: python3 -I mkchallenge.py <lean_d4 dir>
import sys, re, pathlib
d = pathlib.Path(sys.argv[1])
def body(f):
    s = (d / f).read_text()
    s = re.sub(r'^import .*\n', '', s, flags=re.M)
    return s
inp, st = body('SelbergD4/Inputs.lean'), body('SelbergD4/Statement.lean')
st = st.replace('end SD4', '/-- Theorem 1.2 (i)–(iv), assuming (2.2)–(2.4). To be proved. -/\ntheorem main : MainStatement := by\n  sorry\n\nend SD4')
out = 'import Mathlib\nimport SelbergOrthogonality.Statement\n\n/-! Challenge for the comparator, written by the checker from the frozen\n`SelbergD4/Inputs.lean` and `SelbergD4/Statement.lean` (bodies verbatim). -/\n' + inp + '\n' + st
(d / 'check' / 'SD4Challenge.lean').write_text(out)
print('wrote', d / 'check' / 'SD4Challenge.lean', len(out))
