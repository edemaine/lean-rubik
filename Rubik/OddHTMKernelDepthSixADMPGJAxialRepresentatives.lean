module

public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch0
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch1
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch2
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch3
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch4
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch5
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch6
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch7
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch8
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch9
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch10
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch11
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch12
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch13
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch14
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch15
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch16
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch17
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch18
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch19
public import Rubik.OddHTMKernelDepthSixADMPGJAxialCheckBatch20
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixADMPGJAxialBatch_checked (batch : Fin 21) :
    depthSixADMPGJAxialBatchCheck batch = true := by
  fin_cases batch
  · exact depthSixADMPGJAxialBatch0_checked
  · exact depthSixADMPGJAxialBatch1_checked
  · exact depthSixADMPGJAxialBatch2_checked
  · exact depthSixADMPGJAxialBatch3_checked
  · exact depthSixADMPGJAxialBatch4_checked
  · exact depthSixADMPGJAxialBatch5_checked
  · exact depthSixADMPGJAxialBatch6_checked
  · exact depthSixADMPGJAxialBatch7_checked
  · exact depthSixADMPGJAxialBatch8_checked
  · exact depthSixADMPGJAxialBatch9_checked
  · exact depthSixADMPGJAxialBatch10_checked
  · exact depthSixADMPGJAxialBatch11_checked
  · exact depthSixADMPGJAxialBatch12_checked
  · exact depthSixADMPGJAxialBatch13_checked
  · exact depthSixADMPGJAxialBatch14_checked
  · exact depthSixADMPGJAxialBatch15_checked
  · exact depthSixADMPGJAxialBatch16_checked
  · exact depthSixADMPGJAxialBatch17_checked
  · exact depthSixADMPGJAxialBatch18_checked
  · exact depthSixADMPGJAxialBatch19_checked
  · exact depthSixADMPGJAxialBatch20_checked

theorem depthSixADMPGJAxialPage_checked (page : Fin 630) : depthSixADMPGJAxialPageCheck page = true := by
  let batch : Fin 21 := ⟨page.val / 30, by have := page.isLt; omega⟩
  let slot : Fin 30 := ⟨page.val % 30, Nat.mod_lt _ (by decide)⟩
  have eq : depthSixADMPGJAxialBatchPage batch slot = page := Fin.ext (Nat.div_add_mod _ _)
  have checked := List.all_eq_true.mp (depthSixADMPGJAxialBatch_checked batch) slot (List.mem_finRange slot)
  rw [eq] at checked
  exact checked

theorem depthSixADMPGJ_full_of_representative_rows {budget : Nat}
    (rows : ∀ j : Fin 5376,
      CosetRowSound depthSixADMPGJPosition budget (depthSixADMPGJRepresentativeRank j) physicalBits)
    (corner : Fin 40320) : CosetRowSound depthSixADMPGJPosition budget corner physicalBits := by
  let b : Fin 630 := ⟨corner.val / 64, by have := corner.isLt; omega⟩
  let slot : Fin 64 := ⟨corner.val % 64, Nat.mod_lt _ (by decide)⟩
  let code := depthSixADMPGJAxialCode b slot
  let a := Fin.ofNat 8 code
  let j := Fin.ofNat 5376 (code / 8)
  have eq : packedCornerPageRank b slot = corner := Fin.ext (Nat.div_add_mod _ _)
  have checked := List.all_eq_true.mp (depthSixADMPGJAxialPage_checked b) slot (List.mem_finRange slot)
  change checkCosetAxialCorner (depthSixADMPGJAxialSlot a) (depthSixADMPGJAxialImages a) (packedCornerPageRank b slot)
    (depthSixADMPGJRepresentativeRank j) = true at checked
  rw [eq] at checked
  have pull := checkCosetAxialCorner_sound (depthSixADMPGJAxialImages_correct a) checked
  apply CosetRowSound.full_coset_axial (depthSixADMPGJAxialSlot a) (depthSixADMPGJAxialAdjustment a) (depthSixADMPGJAxialAdjustment_correct a)
  rw [pull]
  exact rows j

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
