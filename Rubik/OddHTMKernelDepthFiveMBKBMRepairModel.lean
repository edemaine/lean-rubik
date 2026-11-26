module

public import Rubik.OddHTMFastRoutedWord
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMBase : List (Fin 18) := [12, 1, 10, 1, 12]

def depthFiveMBKBMUndo : List (Fin 18) := [14, 1, 10, 1, 14]

theorem depthFiveMBKBMUndo_correct :
    eval action (depthFiveMBKBMUndo.map turnAt) = (eval action (depthFiveMBKBMBase.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def chooseMBKBMRepairs (cut : Nat) (left right : Fin 40320 → List CosetSolutionColumn)
    (c : Fin 40320) : List CosetSolutionColumn :=
  if c.val < cut then left c else right c

theorem chooseMBKBMRepairs_checked {cut : Nat} {left right : Fin 40320 → List CosetSolutionColumn}
    (hl : ∀ c, (left c).all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true)
    (hr : ∀ c, (right c).all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true)
    (c : Fin 40320) :
    (chooseMBKBMRepairs cut left right c).all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  unfold chooseMBKBMRepairs
  split
  · exact hl c
  · exact hr c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
