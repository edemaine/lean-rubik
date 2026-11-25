module

public import Rubik.OddHTMKernelShortRosterPartA
public import Rubik.OddHTMKernelShortRosterPartB
public import Rubik.OddHTMKernelShortRosterPartC
public import Rubik.OddHTMKernelShortRosterPartD
public import Rubik.OddHTMKernelShortRosterPartE
public import Rubik.OddHTMKernelShortRosterPartF
public import Rubik.OddHTMKernelShortRosterShifts
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM

private theorem shortCosetJobBlock_checked (b : Fin 21) : checkShortCosetBlock (32 * b.val) = true := by
  fin_cases b
  · exact shortCosetJobBlock0_checked
  · exact shortCosetJobBlock1_checked
  · exact shortCosetJobBlock2_checked
  · exact shortCosetJobBlock3_checked
  · exact shortCosetJobBlock4_checked
  · exact shortCosetJobBlock5_checked
  · exact shortCosetJobBlock6_checked
  · exact shortCosetJobBlock7_checked
  · exact shortCosetJobBlock8_checked
  · exact shortCosetJobBlock9_checked
  · exact shortCosetJobBlock10_checked
  · exact shortCosetJobBlock11_checked
  · exact shortCosetJobBlock12_checked
  · exact shortCosetJobBlock13_checked
  · exact shortCosetJobBlock14_checked
  · exact shortCosetJobBlock15_checked
  · exact shortCosetJobBlock16_checked
  · exact shortCosetJobBlock17_checked
  · exact shortCosetJobBlock18_checked
  · exact shortCosetJobBlock19_checked
  · exact shortCosetJobBlock20_checked

set_option maxRecDepth 8192 in
theorem shortCosetJobs_checked (job : ShortCosetCertificate 16) (mem : job ∈ shortCosetJobs) :
    job.check shortCosetShift = true := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
  have bound : i < 647 := shortCosetJobs_size ▸ hi
  let b : Fin 21 := ⟨i / 32, by omega⟩
  have hit : i % 32 ∈ List.range 32 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have block := shortCosetJobBlock_checked b
  unfold checkShortCosetBlock at block
  have checked := List.all_eq_true.mp block (i % 32) hit
  have eq : 32 * b.val + i % 32 = i := Nat.div_add_mod i 32
  simpa only [eq, Array.getElem?_eq_getElem hi] using checked

end Rubik.Cube.Odd.HTM
