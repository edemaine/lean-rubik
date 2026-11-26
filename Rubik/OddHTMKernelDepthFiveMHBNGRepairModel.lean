module

public import Rubik.OddHTMFastRoutedWord
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHBNGBase : List (Fin 18) := [12, 7, 1, 13, 6]

def depthFiveMHBNGUndo : List (Fin 18) := [8, 13, 1, 7, 14]

theorem depthFiveMHBNGUndo_correct :
    eval action (depthFiveMHBNGUndo.map turnAt) = (eval action (depthFiveMHBNGBase.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def chooseMHBNGRepairs (cut : Nat) (left right : Fin 40320 → List CosetSolutionColumn)
    (c : Fin 40320) : List CosetSolutionColumn :=
  if c.val < cut then left c else right c

theorem chooseMHBNGRepairs_checked {cut : Nat} {left right : Fin 40320 → List CosetSolutionColumn}
    (hl : ∀ c, (left c).all (CosetSolutionColumn.check depthFiveMHBNGUndo 20) = true)
    (hr : ∀ c, (right c).all (CosetSolutionColumn.check depthFiveMHBNGUndo 20) = true)
    (c : Fin 40320) :
    (chooseMHBNGRepairs cut left right c).all (CosetSolutionColumn.check depthFiveMHBNGUndo 20) = true := by
  unfold chooseMHBNGRepairs
  split
  · exact hl c
  · exact hr c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
