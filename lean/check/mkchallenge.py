# Builds the comparator challenge from the frozen files, verbatim:
#   SD4ChallengeInputs.lean = SelbergD4/Inputs.lean (imports Mathlib only)
#   SD4Challenge.lean       = SelbergD4/Statement.lean with `import SelbergD4.Inputs` replaced by
#                             `import SD4ChallengeInputs`, plus `theorem main : MainStatement := by sorry`.
# Two modules, mirroring the project's two, so that auxiliary constants Lean generates for numerals
# (named after the first declaration of a module that needs them) get the same names in both.
# Usage: python3 -I mkchallenge.py <lean_d4 dir>
import sys, pathlib
d = pathlib.Path(sys.argv[1])
inp = (d / 'SelbergD4/Inputs.lean').read_text()
st = (d / 'SelbergD4/Statement.lean').read_text()
assert st.count('import SelbergD4.Inputs') == 1 and st.count('end SD4') == 1
st = st.replace('import SelbergD4.Inputs', 'import SD4ChallengeInputs')
st = st.replace('end SD4', '/-- To be proved. -/\ntheorem main : MainStatement := by\n  sorry\n\nend SD4')
(d / 'check' / 'SD4ChallengeInputs.lean').write_text(inp)
(d / 'check' / 'SD4Challenge.lean').write_text(st)
print('wrote SD4ChallengeInputs.lean, SD4Challenge.lean')
