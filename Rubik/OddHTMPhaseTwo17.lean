module

public import Rubik.OddHTMPhaseTwo17Data
public import Rubik.OddHTMRowExceptions
public meta import Rubik.OddHTMRowExceptions
import Mathlib.Tactic

/-! The seventeen-turn phase-two bound outside the recorded exceptions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

set_option maxRecDepth 8192 in
theorem radius17Exceptions_checked : checkPhaseTwoExcept 17 radius17Exceptions = true := by
  decide +native

theorem phaseTwo_hit_seventeen_of_not_exception (g : preservedPhase)
    (hg : rowCoords g ∉ radius17Exceptions) : CosetHit 1 17 g.val :=
  checkPhaseTwoExcept_sound radius17Exceptions_checked g hg

end Rubik.Cube.Odd.HTM
