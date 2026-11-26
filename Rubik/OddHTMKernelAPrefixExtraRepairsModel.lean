module

public import Rubik.OddHTMKernelAPrefixMask
public import Rubik.OddHTMKernelCosetLaneCoverage

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem aPrefixExtraUndo_correct :
    eval action (([2] : List (Fin 18)).map turnAt) = (eval action (aPrefix.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def chooseAPrefixExtraWords (cut : Nat) (left right : Fin 40320 → List CosetSolutionWord)
    (c : Fin 40320) : List CosetSolutionWord :=
  if c.val < cut then left c else right c

theorem chooseAPrefixExtraWords_checked {cut : Nat} {left right : Fin 40320 → List CosetSolutionWord}
    (hl : ∀ c, (left c).all (CosetSolutionWord.check [2] 17) = true)
    (hr : ∀ c, (right c).all (CosetSolutionWord.check [2] 17) = true)
    (c : Fin 40320) : (chooseAPrefixExtraWords cut left right c).all (CosetSolutionWord.check [2] 17) = true := by
  unfold chooseAPrefixExtraWords
  split
  · exact hl c
  · exact hr c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
