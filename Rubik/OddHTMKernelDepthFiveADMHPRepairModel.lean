module

public import Rubik.OddHTMFastRoutedWord
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveADMHPBase : List (Fin 18) := [0, 3, 12, 7, 15]

def depthFiveADMHPUndo : List (Fin 18) := [17, 7, 14, 5, 2]

theorem depthFiveADMHPUndo_correct :
    eval action (depthFiveADMHPUndo.map turnAt) = (eval action (depthFiveADMHPBase.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def chooseADMHPRepairs (cut : Nat) (left right : Fin 40320 → List CosetSolutionColumn)
    (c : Fin 40320) : List CosetSolutionColumn :=
  if c.val < cut then left c else right c

theorem chooseADMHPRepairs_checked {cut : Nat} {left right : Fin 40320 → List CosetSolutionColumn}
    (hl : ∀ c, (left c).all (CosetSolutionColumn.check depthFiveADMHPUndo 20) = true)
    (hr : ∀ c, (right c).all (CosetSolutionColumn.check depthFiveADMHPUndo 20) = true)
    (c : Fin 40320) :
    (chooseADMHPRepairs cut left right c).all (CosetSolutionColumn.check depthFiveADMHPUndo 20) = true := by
  unfold chooseADMHPRepairs
  split
  · exact hl c
  · exact hr c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
