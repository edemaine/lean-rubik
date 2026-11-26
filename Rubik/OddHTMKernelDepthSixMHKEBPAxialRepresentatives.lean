module

public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch0
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch1
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch2
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch3
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch4
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch5
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch6
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch7
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch8
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch9
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch10
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch11
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch12
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch13
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch14
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch15
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch16
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch17
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch18
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch19
public import Rubik.OddHTMKernelDepthSixMHKEBPAxialCheckBatch20
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixMHKEBPAxialBatch_checked (batch : Fin 21) :
    depthSixMHKEBPAxialBatchCheck batch = true := by
  fin_cases batch
  · exact depthSixMHKEBPAxialBatch0_checked
  · exact depthSixMHKEBPAxialBatch1_checked
  · exact depthSixMHKEBPAxialBatch2_checked
  · exact depthSixMHKEBPAxialBatch3_checked
  · exact depthSixMHKEBPAxialBatch4_checked
  · exact depthSixMHKEBPAxialBatch5_checked
  · exact depthSixMHKEBPAxialBatch6_checked
  · exact depthSixMHKEBPAxialBatch7_checked
  · exact depthSixMHKEBPAxialBatch8_checked
  · exact depthSixMHKEBPAxialBatch9_checked
  · exact depthSixMHKEBPAxialBatch10_checked
  · exact depthSixMHKEBPAxialBatch11_checked
  · exact depthSixMHKEBPAxialBatch12_checked
  · exact depthSixMHKEBPAxialBatch13_checked
  · exact depthSixMHKEBPAxialBatch14_checked
  · exact depthSixMHKEBPAxialBatch15_checked
  · exact depthSixMHKEBPAxialBatch16_checked
  · exact depthSixMHKEBPAxialBatch17_checked
  · exact depthSixMHKEBPAxialBatch18_checked
  · exact depthSixMHKEBPAxialBatch19_checked
  · exact depthSixMHKEBPAxialBatch20_checked

theorem depthSixMHKEBPAxialPage_checked (page : Fin 630) : depthSixMHKEBPAxialPageCheck page = true := by
  let batch : Fin 21 := ⟨page.val / 30, by have := page.isLt; omega⟩
  let slot : Fin 30 := ⟨page.val % 30, Nat.mod_lt _ (by decide)⟩
  have eq : depthSixMHKEBPAxialBatchPage batch slot = page := Fin.ext (Nat.div_add_mod _ _)
  have checked := List.all_eq_true.mp (depthSixMHKEBPAxialBatch_checked batch) slot (List.mem_finRange slot)
  rw [eq] at checked
  exact checked

theorem depthSixMHKEBP_full_of_representative_rows {budget : Nat}
    (rows : ∀ j : Fin 5376,
      CosetRowSound depthSixMHKEBPPosition budget (depthSixMHKEBPRepresentativeRank j) physicalBits)
    (corner : Fin 40320) : CosetRowSound depthSixMHKEBPPosition budget corner physicalBits := by
  let b : Fin 630 := ⟨corner.val / 64, by have := corner.isLt; omega⟩
  let slot : Fin 64 := ⟨corner.val % 64, Nat.mod_lt _ (by decide)⟩
  let code := depthSixMHKEBPAxialCode b slot
  let a := Fin.ofNat 8 code
  let j := Fin.ofNat 5376 (code / 8)
  have eq : packedCornerPageRank b slot = corner := Fin.ext (Nat.div_add_mod _ _)
  have checked := List.all_eq_true.mp (depthSixMHKEBPAxialPage_checked b) slot (List.mem_finRange slot)
  change checkCosetAxialCorner (depthSixMHKEBPAxialSlot a) (depthSixMHKEBPAxialImages a) (packedCornerPageRank b slot)
    (depthSixMHKEBPRepresentativeRank j) = true at checked
  rw [eq] at checked
  have pull := checkCosetAxialCorner_sound (depthSixMHKEBPAxialImages_correct a) checked
  apply CosetRowSound.full_coset_axial (depthSixMHKEBPAxialSlot a) (depthSixMHKEBPAxialAdjustment a) (depthSixMHKEBPAxialAdjustment_correct a)
  rw [pull]
  exact rows j

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
