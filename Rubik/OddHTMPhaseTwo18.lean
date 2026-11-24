module

public import Rubik.OddHTMPhaseTwoBound
public meta import Rubik.OddHTMPhaseTwoBound
import Mathlib.Tactic

/-! Exhaust the identity coset to obtain the phase-two bound. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 8192 in
theorem checkPhaseTwoBound_eighteen : checkPhaseTwoBound 18 = true := by
  decide +native

/-- In particular, every position in the identity coset has an at-most
18-turn solution. -/
theorem phaseTwo_solvedBy_eighteen (g : preservedPhase) : SolvedBy 18 g.val :=
  checkPhaseTwoBound_sound checkPhaseTwoBound_eighteen g

theorem solvedBy_twenty_of_short_entry (p g : cubeGroup) (entry : List Turn)
    (hlen : entry.length ≤ 2) (hphase : phaseOne g.val = phaseOne p.val)
    (hentry : phaseOne (eval action entry * p.val) = phaseOne 1) :
    SolvedBy 20 g.val :=
  solvedBy_twenty_of_short_entry_checked checkPhaseTwoBound_eighteen p g entry hlen hphase hentry

end Rubik.Cube.Odd.HTM
