module

public import Rubik.OddHTMFastRoutedWord
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHNGMBase : List (Fin 18) := [12, 7, 13, 6, 12]

def depthFiveMHNGMUndo : List (Fin 18) := [14, 8, 13, 7, 14]

theorem depthFiveMHNGMUndo_correct :
    eval action (depthFiveMHNGMUndo.map turnAt) = (eval action (depthFiveMHNGMBase.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def chooseMHNGMRepairs (cut : Nat) (left right : Fin 40320 → List CosetSolutionColumn)
    (c : Fin 40320) : List CosetSolutionColumn :=
  if c.val < cut then left c else right c

theorem chooseMHNGMRepairs_checked {cut : Nat} {left right : Fin 40320 → List CosetSolutionColumn}
    (hl : ∀ c, (left c).all (CosetSolutionColumn.check depthFiveMHNGMUndo 20) = true)
    (hr : ∀ c, (right c).all (CosetSolutionColumn.check depthFiveMHNGMUndo 20) = true)
    (c : Fin 40320) :
    (chooseMHNGMRepairs cut left right c).all (CosetSolutionColumn.check depthFiveMHNGMUndo 20) = true := by
  unfold chooseMHNGMRepairs
  split
  · exact hl c
  · exact hr c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
