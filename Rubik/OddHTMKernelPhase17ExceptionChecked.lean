module

public import Rubik.OddHTMKernelPhase17ExceptionPartA
public import Rubik.OddHTMKernelPhase17ExceptionPartB
public import Rubik.OddHTMKernelPhase17ExceptionPartC
public import Rubik.OddHTMKernelPhase17ExceptionPartD
public import Rubik.OddHTMKernelPhase17ExceptionPartE
public import Rubik.OddHTMKernelPhase17ExceptionPartF
public import Rubik.OddHTMKernelPhase17ExceptionPartG
public import Rubik.OddHTMKernelPhase17ExceptionPartH
public import Rubik.OddHTMKernelPhase17ExceptionPartI
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover

private theorem exceptionImageBlock_checked (b : Fin 43) : checkExceptionImageBlock (32 * b.val) = true := by
  fin_cases b
  · exact exceptionImageBlock0_checked
  · exact exceptionImageBlock1_checked
  · exact exceptionImageBlock2_checked
  · exact exceptionImageBlock3_checked
  · exact exceptionImageBlock4_checked
  · exact exceptionImageBlock5_checked
  · exact exceptionImageBlock6_checked
  · exact exceptionImageBlock7_checked
  · exact exceptionImageBlock8_checked
  · exact exceptionImageBlock9_checked
  · exact exceptionImageBlock10_checked
  · exact exceptionImageBlock11_checked
  · exact exceptionImageBlock12_checked
  · exact exceptionImageBlock13_checked
  · exact exceptionImageBlock14_checked
  · exact exceptionImageBlock15_checked
  · exact exceptionImageBlock16_checked
  · exact exceptionImageBlock17_checked
  · exact exceptionImageBlock18_checked
  · exact exceptionImageBlock19_checked
  · exact exceptionImageBlock20_checked
  · exact exceptionImageBlock21_checked
  · exact exceptionImageBlock22_checked
  · exact exceptionImageBlock23_checked
  · exact exceptionImageBlock24_checked
  · exact exceptionImageBlock25_checked
  · exact exceptionImageBlock26_checked
  · exact exceptionImageBlock27_checked
  · exact exceptionImageBlock28_checked
  · exact exceptionImageBlock29_checked
  · exact exceptionImageBlock30_checked
  · exact exceptionImageBlock31_checked
  · exact exceptionImageBlock32_checked
  · exact exceptionImageBlock33_checked
  · exact exceptionImageBlock34_checked
  · exact exceptionImageBlock35_checked
  · exact exceptionImageBlock36_checked
  · exact exceptionImageBlock37_checked
  · exact exceptionImageBlock38_checked
  · exact exceptionImageBlock39_checked
  · exact exceptionImageBlock40_checked
  · exact exceptionImageBlock41_checked
  · exact exceptionImageBlock42_checked

set_option maxRecDepth 8192 in
theorem exceptionImages_checked (i : Fin 1352) : checkExceptionImageAt i = true := by
  let b : Fin 43 := ⟨i.val / 32, by have := i.isLt; omega⟩
  have block := exceptionImageBlock_checked b
  unfold checkExceptionImageBlock at block
  have h := List.all_eq_true.mp block (i.val % 32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 32 * b.val + i.val % 32 = i.val := Nat.div_add_mod i.val 32
  simpa only [eq, dite_eq_left i.isLt] using h

private theorem exceptionImages_valid (e : ExceptionImage) (h : e ∈ (List.finRange 1352).map exceptionImageAt) :
    e.check = true := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (exceptionImages_checked i)).1).1

private theorem exceptionImages_coords :
    (((List.finRange 1352).map exceptionImageAt).map ExceptionImage.coord) = radius17Exceptions := by
  simpa only [List.map_map, Function.comp_def] using exceptionImage_coords

theorem phase17Exceptions_closed_inv : PreservesExceptions Inv.inv := by
  refine exceptionInv_of_images exceptionImages_coords exceptionImages_valid ?_
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact ⟨exceptionImageAt (exceptionStepAt i 0), List.mem_map_of_mem (List.mem_finRange _),
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (exceptionImages_checked i)).1).2⟩

theorem phase17Exceptions_closed_axial (s : AxialSymmetry) : PreservesExceptions (axialConjugate s) := by
  apply axialConjugate_preservesExceptions_of_generators _ s
  intro j
  refine exceptionAxial_of_images exceptionImages_coords exceptionImages_valid (generatorImageCode_spec j) ?_
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact ⟨exceptionImageAt (exceptionStepAt i (j.val + 1)), List.mem_map_of_mem (List.mem_finRange _),
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp (exceptionImages_checked i)).2 j (List.mem_finRange j)⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
