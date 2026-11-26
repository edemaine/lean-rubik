module

public import Rubik.OddHTMFastRoutedWord
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHNGQBase : List (Fin 18) := [12, 7, 13, 6, 16]

def depthFiveMHNGQUndo : List (Fin 18) := [16, 8, 13, 7, 14]

theorem depthFiveMHNGQUndo_correct :
    eval action (depthFiveMHNGQUndo.map turnAt) = (eval action (depthFiveMHNGQBase.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def chooseMHNGQRepairs (cut : Nat) (left right : Fin 40320 → List CosetSolutionColumn)
    (c : Fin 40320) : List CosetSolutionColumn :=
  if c.val < cut then left c else right c

theorem chooseMHNGQRepairs_checked {cut : Nat} {left right : Fin 40320 → List CosetSolutionColumn}
    (hl : ∀ c, (left c).all (CosetSolutionColumn.check depthFiveMHNGQUndo 20) = true)
    (hr : ∀ c, (right c).all (CosetSolutionColumn.check depthFiveMHNGQUndo 20) = true)
    (c : Fin 40320) :
    (chooseMHNGQRepairs cut left right c).all (CosetSolutionColumn.check depthFiveMHNGQUndo 20) = true := by
  unfold chooseMHNGQRepairs
  split
  · exact hl c
  · exact hr c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
