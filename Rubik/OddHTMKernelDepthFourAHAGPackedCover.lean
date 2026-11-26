module

public import Rubik.OddHTMKernelPackedCosetColumns
public import Rubik.OddHTMKernelDepthFourAHAGColumnCover

/-! Use the saved permutation images throughout the AHAG column certificates. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def checkAHAGColumnBlockPacked (prior : Fin 40320 → Nat) (b : Fin 630) (block : AHAGColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    let c := depthFourAHAGCorner b j
    checkCosetColumnsPacked depthFourAHAGEntryImages depthFourAHAGColumnShift prior c
      (depthFourAHAGColumnHoles c) block[j.val]

theorem checkAHAGColumnBlock_of_packed {prior : Fin 40320 → Nat} {b : Fin 630} {block : AHAGColumnBlock}
    (checked : checkAHAGColumnBlockPacked prior b block = true) : checkAHAGColumnBlock prior b block = true := by
  simpa only [checkAHAGColumnBlockPacked, checkAHAGColumnBlock, checkCosetColumnsPacked_eq] using checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
