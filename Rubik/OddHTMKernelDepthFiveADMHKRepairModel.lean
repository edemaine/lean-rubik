module

public import Rubik.OddHTMKernelCosetSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveADMHKBase : List (Fin 18) := [0, 3, 12, 7, 10]

def depthFiveADMHKUndo : List (Fin 18) := [10, 7, 14, 5, 2]

theorem depthFiveADMHKUndo_correct :
    eval action (depthFiveADMHKUndo.map turnAt) = (eval action (depthFiveADMHKBase.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def chooseADMHKRepairs (cut : Nat) (left right : Fin 40320 → List CosetSolutionColumn)
    (c : Fin 40320) : List CosetSolutionColumn :=
  if c.val < cut then left c else right c

theorem chooseADMHKRepairs_checked {cut : Nat} {left right : Fin 40320 → List CosetSolutionColumn}
    (hl : ∀ c, (left c).all (CosetSolutionColumn.check depthFiveADMHKUndo 20) = true)
    (hr : ∀ c, (right c).all (CosetSolutionColumn.check depthFiveADMHKUndo 20) = true)
    (c : Fin 40320) :
    (chooseADMHKRepairs cut left right c).all (CosetSolutionColumn.check depthFiveADMHKUndo 20) = true := by
  unfold chooseADMHKRepairs
  split
  · exact hl c
  · exact hr c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
