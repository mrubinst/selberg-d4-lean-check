# Builds the comparator challenge from the frozen files, verbatim:
#   SFChallengeInputs.lean = SelbergFPRS/Inputs.lean (imports Mathlib only)
#   SFChallengeFPRS.lean   = SelbergFPRS/FPRSAxioms.lean (imports Mathlib only)
#   SFChallenge.lean       = SelbergFPRS/Statement.lean with `import SelbergFPRS.Inputs` and
#                            `import SelbergFPRS.FPRSAxioms` replaced by `import SFChallengeInputs` and
#                            `import SFChallengeFPRS`, plus `theorem main : MainStatement := by sorry`.
# So every definition the statement uses (other than Mathlib and Gu–Iskander's Statement.lean) is frozen
# in the challenge, not taken from the solution library.
# Usage: python3 -I mkchallenge.py <lean_fprs dir>
import sys, pathlib
d = pathlib.Path(sys.argv[1])
inp = (d / 'SelbergFPRS/Inputs.lean').read_text()
fp = (d / 'SelbergFPRS/FPRSAxioms.lean').read_text()
st = (d / 'SelbergFPRS/Statement.lean').read_text()
for f in (inp, fp):
    assert [l for l in f.splitlines() if l.startswith('import')] == ['import Mathlib']
assert st.count('import SelbergFPRS.Inputs') == 1 and st.count('import SelbergFPRS.FPRSAxioms') == 1
assert st.count('end SF') == 1
assert [l for l in st.splitlines() if l.startswith('import')] == [
    'import SelbergOrthogonality.Statement', 'import SelbergFPRS.Inputs', 'import SelbergFPRS.FPRSAxioms']
st = st.replace('import SelbergFPRS.Inputs', 'import SFChallengeInputs')
st = st.replace('import SelbergFPRS.FPRSAxioms', 'import SFChallengeFPRS')
st = st.replace('end SF', '/-- To be proved. -/\ntheorem main : MainStatement := by\n  sorry\n\nend SF')
(d / 'check' / 'SFChallengeInputs.lean').write_text(inp)
(d / 'check' / 'SFChallengeFPRS.lean').write_text(fp)
(d / 'check' / 'SFChallenge.lean').write_text(st)
print('wrote SFChallengeInputs.lean, SFChallengeFPRS.lean, SFChallenge.lean')
