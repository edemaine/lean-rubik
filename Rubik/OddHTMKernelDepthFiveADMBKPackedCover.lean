module

public import Rubik.OddHTMKernelPackedCosetColumns
public import Rubik.OddHTMKernelDepthFiveADMBKColumnCover
import Mathlib.Tactic

/-! Check the ADMBK corner routes with the certified table. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def checkADMBKColumnBlockPacked (prior : Fin 40320 → Nat) (b : Fin 630) (block : ADMBKColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    checkCosetColumnsPacked depthFiveADMBKCornerImage depthFiveADMBKColumnShift prior
      (admbkBlockCorner b j) [] block[j.val]

theorem checkADMBKColumnBlock_of_packed {prior : Fin 40320 → Nat} {b : Fin 630} {block : ADMBKColumnBlock}
    (checked : checkADMBKColumnBlockPacked prior b block = true) : checkADMBKColumnBlock prior b block = true := by
  simpa only [checkADMBKColumnBlockPacked, checkADMBKColumnBlock, checkCosetColumnsPacked_eq] using checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
