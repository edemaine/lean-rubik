module

public import Rubik.OddHTMFastRoutedWord
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHNGNBase : List (Fin 18) := [12, 7, 13, 6, 13]

def depthFiveMHNGNUndo : List (Fin 18) := [13, 8, 13, 7, 14]

theorem depthFiveMHNGNUndo_correct :
    eval action (depthFiveMHNGNUndo.map turnAt) = (eval action (depthFiveMHNGNBase.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def chooseMHNGNRepairs (cut : Nat) (left right : Fin 40320 → List CosetSolutionColumn)
    (c : Fin 40320) : List CosetSolutionColumn :=
  if c.val < cut then left c else right c

theorem chooseMHNGNRepairs_checked {cut : Nat} {left right : Fin 40320 → List CosetSolutionColumn}
    (hl : ∀ c, (left c).all (CosetSolutionColumn.check depthFiveMHNGNUndo 20) = true)
    (hr : ∀ c, (right c).all (CosetSolutionColumn.check depthFiveMHNGNUndo 20) = true)
    (c : Fin 40320) :
    (chooseMHNGNRepairs cut left right c).all (CosetSolutionColumn.check depthFiveMHNGNUndo 20) = true := by
  unfold chooseMHNGNRepairs
  split
  · exact hl c
  · exact hr c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
