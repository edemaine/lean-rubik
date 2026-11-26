module

public import Rubik.OddHTMFastRoutedWord
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMPDILBase : List (Fin 18) := [12, 15, 3, 8, 11]

def depthFiveMPDILUndo : List (Fin 18) := [9, 6, 5, 17, 14]

theorem depthFiveMPDILUndo_correct :
    eval action (depthFiveMPDILUndo.map turnAt) = (eval action (depthFiveMPDILBase.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def chooseMPDILRepairs (cut : Nat) (left right : Fin 40320 → List CosetSolutionColumn)
    (c : Fin 40320) : List CosetSolutionColumn :=
  if c.val < cut then left c else right c

theorem chooseMPDILRepairs_checked {cut : Nat} {left right : Fin 40320 → List CosetSolutionColumn}
    (hl : ∀ c, (left c).all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true)
    (hr : ∀ c, (right c).all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true)
    (c : Fin 40320) :
    (chooseMPDILRepairs cut left right c).all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  unfold chooseMPDILRepairs
  split
  · exact hl c
  · exact hr c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
