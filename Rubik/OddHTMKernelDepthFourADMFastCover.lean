module

public import Rubik.OddHTMKernelCosetFastColumns
public import Rubik.OddHTMKernelDepthFourADMColumnCover

/-! Replay the shared ADM cover using the already checked ADMA corner images. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def checkADMColumnBlockFast (holes : Fin 40320 → List (Fin 40320)) (prior : Fin 40320 → Nat)
    (b : Fin 630) (block : ADMColumnBlock) : Bool :=
  (List.finRange 64).all fun i =>
    let c := depthFourADMACorner b i
    checkFastCosetColumns depthFourADMAEntryImages depthFourADMColumnShift prior c (holes c) block[i.val]

theorem checkADMColumnBlock_of_fast {holes : Fin 40320 → List (Fin 40320)} {prior : Fin 40320 → Nat}
    {b : Fin 630} {block : ADMColumnBlock} (checked : checkADMColumnBlockFast holes prior b block = true) :
    checkADMColumnBlock holes prior b block = true := by
  exact List.all_eq_true.mpr fun i used =>
    checkCosetColumns_of_fast depthFourADMColumnShift_valid depthFourADMAEntryImages_correct
      (List.all_eq_true.mp checked i used)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
