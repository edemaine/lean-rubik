module

public import Rubik.OddHTMKernelPackedCosetColumns
public import Rubik.OddHTMKernelDepthFiveADMHKColumnCover
import Mathlib.Tactic

/-! Check the ADMHK corner routes with the certified table. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def checkADMHKColumnBlockPacked (prior : CosetColumnRows 56) (b : Fin 630) (block : ADMHKColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    let c := admhkBlockCorner b j
    checkCosetColumnsAtPacked depthFiveADMHKCornerImage depthFiveADMHKColumnShift prior
      c (depthFiveADMHKHoles c) block[j.val]

theorem checkADMHKColumnBlock_of_packed {prior : CosetColumnRows 56} {b : Fin 630} {block : ADMHKColumnBlock}
    (checked : checkADMHKColumnBlockPacked prior b block = true) : checkADMHKColumnBlock prior b block = true := by
  simpa only [checkADMHKColumnBlockPacked, checkADMHKColumnBlock, checkCosetColumnsAtPacked_eq] using checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
