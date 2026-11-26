module

public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch0
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch1
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch2
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch3
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch4
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch5
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch6
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch7
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch8
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch9
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch10
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch11
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch12
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch13
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch14
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch15
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch16
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch17
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch18
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch19
public import Rubik.OddHTMKernelDepthSixADMBHOAxialCheckBatch20
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixADMBHOAxialBatch_checked (batch : Fin 21) :
    depthSixADMBHOAxialBatchCheck batch = true := by
  fin_cases batch
  · exact depthSixADMBHOAxialBatch0_checked
  · exact depthSixADMBHOAxialBatch1_checked
  · exact depthSixADMBHOAxialBatch2_checked
  · exact depthSixADMBHOAxialBatch3_checked
  · exact depthSixADMBHOAxialBatch4_checked
  · exact depthSixADMBHOAxialBatch5_checked
  · exact depthSixADMBHOAxialBatch6_checked
  · exact depthSixADMBHOAxialBatch7_checked
  · exact depthSixADMBHOAxialBatch8_checked
  · exact depthSixADMBHOAxialBatch9_checked
  · exact depthSixADMBHOAxialBatch10_checked
  · exact depthSixADMBHOAxialBatch11_checked
  · exact depthSixADMBHOAxialBatch12_checked
  · exact depthSixADMBHOAxialBatch13_checked
  · exact depthSixADMBHOAxialBatch14_checked
  · exact depthSixADMBHOAxialBatch15_checked
  · exact depthSixADMBHOAxialBatch16_checked
  · exact depthSixADMBHOAxialBatch17_checked
  · exact depthSixADMBHOAxialBatch18_checked
  · exact depthSixADMBHOAxialBatch19_checked
  · exact depthSixADMBHOAxialBatch20_checked

theorem depthSixADMBHOAxialPage_checked (page : Fin 630) : depthSixADMBHOAxialPageCheck page = true := by
  let batch : Fin 21 := ⟨page.val / 30, by have := page.isLt; omega⟩
  let slot : Fin 30 := ⟨page.val % 30, Nat.mod_lt _ (by decide)⟩
  have eq : depthSixADMBHOAxialBatchPage batch slot = page := Fin.ext (Nat.div_add_mod _ _)
  have checked := List.all_eq_true.mp (depthSixADMBHOAxialBatch_checked batch) slot (List.mem_finRange slot)
  rw [eq] at checked
  exact checked

theorem depthSixADMBHO_full_of_representative_rows {budget : Nat}
    (rows : ∀ j : Fin 20352,
      CosetRowSound depthSixADMBHOPosition budget (depthSixADMBHORepresentativeRank j) physicalBits)
    (corner : Fin 40320) : CosetRowSound depthSixADMBHOPosition budget corner physicalBits := by
  let b : Fin 630 := ⟨corner.val / 64, by have := corner.isLt; omega⟩
  let slot : Fin 64 := ⟨corner.val % 64, Nat.mod_lt _ (by decide)⟩
  let code := depthSixADMBHOAxialCode b slot
  let a := Fin.ofNat 2 code
  let j := Fin.ofNat 20352 (code / 2)
  have eq : packedCornerPageRank b slot = corner := Fin.ext (Nat.div_add_mod _ _)
  have checked := List.all_eq_true.mp (depthSixADMBHOAxialPage_checked b) slot (List.mem_finRange slot)
  change checkCosetAxialCorner (depthSixADMBHOAxialSlot a) (depthSixADMBHOAxialImages a) (packedCornerPageRank b slot)
    (depthSixADMBHORepresentativeRank j) = true at checked
  rw [eq] at checked
  have pull := checkCosetAxialCorner_sound (depthSixADMBHOAxialImages_correct a) checked
  apply CosetRowSound.full_coset_axial (depthSixADMBHOAxialSlot a) (depthSixADMBHOAxialAdjustment a) (depthSixADMBHOAxialAdjustment_correct a)
  rw [pull]
  exact rows j

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
