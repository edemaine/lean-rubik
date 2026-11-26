module

public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch0
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch1
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch2
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch3
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch4
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch5
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch6
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch7
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch8
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch9
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch10
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch11
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch12
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch13
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch14
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch15
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch16
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch17
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch18
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch19
public import Rubik.OddHTMKernelDepthSixADMPADAxialCheckBatch20
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixADMPADAxialBatch_checked (batch : Fin 21) :
    depthSixADMPADAxialBatchCheck batch = true := by
  fin_cases batch
  · exact depthSixADMPADAxialBatch0_checked
  · exact depthSixADMPADAxialBatch1_checked
  · exact depthSixADMPADAxialBatch2_checked
  · exact depthSixADMPADAxialBatch3_checked
  · exact depthSixADMPADAxialBatch4_checked
  · exact depthSixADMPADAxialBatch5_checked
  · exact depthSixADMPADAxialBatch6_checked
  · exact depthSixADMPADAxialBatch7_checked
  · exact depthSixADMPADAxialBatch8_checked
  · exact depthSixADMPADAxialBatch9_checked
  · exact depthSixADMPADAxialBatch10_checked
  · exact depthSixADMPADAxialBatch11_checked
  · exact depthSixADMPADAxialBatch12_checked
  · exact depthSixADMPADAxialBatch13_checked
  · exact depthSixADMPADAxialBatch14_checked
  · exact depthSixADMPADAxialBatch15_checked
  · exact depthSixADMPADAxialBatch16_checked
  · exact depthSixADMPADAxialBatch17_checked
  · exact depthSixADMPADAxialBatch18_checked
  · exact depthSixADMPADAxialBatch19_checked
  · exact depthSixADMPADAxialBatch20_checked

theorem depthSixADMPADAxialPage_checked (page : Fin 630) : depthSixADMPADAxialPageCheck page = true := by
  let batch : Fin 21 := ⟨page.val / 30, by have := page.isLt; omega⟩
  let slot : Fin 30 := ⟨page.val % 30, Nat.mod_lt _ (by decide)⟩
  have eq : depthSixADMPADAxialBatchPage batch slot = page := Fin.ext (Nat.div_add_mod _ _)
  have checked := List.all_eq_true.mp (depthSixADMPADAxialBatch_checked batch) slot (List.mem_finRange slot)
  rw [eq] at checked
  exact checked

theorem depthSixADMPAD_full_of_representative_rows {budget : Nat}
    (rows : ∀ j : Fin 2768,
      CosetRowSound depthSixADMPADPosition budget (depthSixADMPADRepresentativeRank j) physicalBits)
    (corner : Fin 40320) : CosetRowSound depthSixADMPADPosition budget corner physicalBits := by
  let b : Fin 630 := ⟨corner.val / 64, by have := corner.isLt; omega⟩
  let slot : Fin 64 := ⟨corner.val % 64, Nat.mod_lt _ (by decide)⟩
  let code := depthSixADMPADAxialCode b slot
  let a := Fin.ofNat 16 code
  let j := Fin.ofNat 2768 (code / 16)
  have eq : packedCornerPageRank b slot = corner := Fin.ext (Nat.div_add_mod _ _)
  have checked := List.all_eq_true.mp (depthSixADMPADAxialPage_checked b) slot (List.mem_finRange slot)
  change checkCosetAxialCorner a (depthSixADMPADAxialImages a) (packedCornerPageRank b slot)
    (depthSixADMPADRepresentativeRank j) = true at checked
  rw [eq] at checked
  have pull := checkCosetAxialCorner_sound (depthSixADMPADAxialImages_correct a) checked
  apply CosetRowSound.full_coset_axial a (depthSixADMPADAxialAdjustment a) (depthSixADMPADAxialAdjustment_correct a)
  rw [pull]
  exact rows j

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
