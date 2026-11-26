module

public import Rubik.OddHTMFastRoutedWord
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveADPBQBase : List (Fin 18) := [0, 3, 15, 1, 16]

def depthFiveADPBQUndo : List (Fin 18) := [16, 1, 17, 5, 2]

theorem depthFiveADPBQUndo_correct :
    eval action (depthFiveADPBQUndo.map turnAt) = (eval action (depthFiveADPBQBase.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def chooseADPBQRepairs (cut : Nat) (left right : Fin 40320 → List CosetSolutionColumn)
    (c : Fin 40320) : List CosetSolutionColumn :=
  if c.val < cut then left c else right c

theorem chooseADPBQRepairs_checked {cut : Nat} {left right : Fin 40320 → List CosetSolutionColumn}
    (hl : ∀ c, (left c).all (CosetSolutionColumn.check depthFiveADPBQUndo 20) = true)
    (hr : ∀ c, (right c).all (CosetSolutionColumn.check depthFiveADPBQUndo 20) = true)
    (c : Fin 40320) :
    (chooseADPBQRepairs cut left right c).all (CosetSolutionColumn.check depthFiveADPBQUndo 20) = true := by
  unfold chooseADPBQRepairs
  split
  · exact hl c
  · exact hr c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
