module

public import Rubik.OddHTMKernelDepthFourDirectPartA
public import Rubik.OddHTMKernelDepthFourDirectPartB
public import Rubik.OddHTMKernelDepthFourDirectPartC
public import Rubik.OddHTMKernelDepthFourDirectPartD
public import Rubik.OddHTMKernelDepthFourDirectPartE
public import Rubik.OddHTMKernelDepthFourDirectPartF
public import Rubik.OddHTMKernelDepthFourDirectPartG
public import Rubik.OddHTMKernelDepthFourRoutePartA
public import Rubik.OddHTMKernelDepthFourRoutePartB
public import Rubik.OddHTMKernelDepthFourRoutePartC
public import Rubik.OddHTMKernelDepthFourRoutePartD
public import Rubik.OddHTMKernelDepthFourRoutePartE
public import Rubik.OddHTMKernelDepthFourRoutePartF
public import Rubik.OddHTMKernelDepthFourRoutePartG
public import Rubik.OddHTMKernelDepthFourRoutePartH
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

private theorem depthFourDirectBlocks_checked (b : Fin 84) : checkDepthFourDirectBlock b = true := by
  fin_cases b
  · exact depthFourDirectBlock0_checked
  · exact depthFourDirectBlock1_checked
  · exact depthFourDirectBlock2_checked
  · exact depthFourDirectBlock3_checked
  · exact depthFourDirectBlock4_checked
  · exact depthFourDirectBlock5_checked
  · exact depthFourDirectBlock6_checked
  · exact depthFourDirectBlock7_checked
  · exact depthFourDirectBlock8_checked
  · exact depthFourDirectBlock9_checked
  · exact depthFourDirectBlock10_checked
  · exact depthFourDirectBlock11_checked
  · exact depthFourDirectBlock12_checked
  · exact depthFourDirectBlock13_checked
  · exact depthFourDirectBlock14_checked
  · exact depthFourDirectBlock15_checked
  · exact depthFourDirectBlock16_checked
  · exact depthFourDirectBlock17_checked
  · exact depthFourDirectBlock18_checked
  · exact depthFourDirectBlock19_checked
  · exact depthFourDirectBlock20_checked
  · exact depthFourDirectBlock21_checked
  · exact depthFourDirectBlock22_checked
  · exact depthFourDirectBlock23_checked
  · exact depthFourDirectBlock24_checked
  · exact depthFourDirectBlock25_checked
  · exact depthFourDirectBlock26_checked
  · exact depthFourDirectBlock27_checked
  · exact depthFourDirectBlock28_checked
  · exact depthFourDirectBlock29_checked
  · exact depthFourDirectBlock30_checked
  · exact depthFourDirectBlock31_checked
  · exact depthFourDirectBlock32_checked
  · exact depthFourDirectBlock33_checked
  · exact depthFourDirectBlock34_checked
  · exact depthFourDirectBlock35_checked
  · exact depthFourDirectBlock36_checked
  · exact depthFourDirectBlock37_checked
  · exact depthFourDirectBlock38_checked
  · exact depthFourDirectBlock39_checked
  · exact depthFourDirectBlock40_checked
  · exact depthFourDirectBlock41_checked
  · exact depthFourDirectBlock42_checked
  · exact depthFourDirectBlock43_checked
  · exact depthFourDirectBlock44_checked
  · exact depthFourDirectBlock45_checked
  · exact depthFourDirectBlock46_checked
  · exact depthFourDirectBlock47_checked
  · exact depthFourDirectBlock48_checked
  · exact depthFourDirectBlock49_checked
  · exact depthFourDirectBlock50_checked
  · exact depthFourDirectBlock51_checked
  · exact depthFourDirectBlock52_checked
  · exact depthFourDirectBlock53_checked
  · exact depthFourDirectBlock54_checked
  · exact depthFourDirectBlock55_checked
  · exact depthFourDirectBlock56_checked
  · exact depthFourDirectBlock57_checked
  · exact depthFourDirectBlock58_checked
  · exact depthFourDirectBlock59_checked
  · exact depthFourDirectBlock60_checked
  · exact depthFourDirectBlock61_checked
  · exact depthFourDirectBlock62_checked
  · exact depthFourDirectBlock63_checked
  · exact depthFourDirectBlock64_checked
  · exact depthFourDirectBlock65_checked
  · exact depthFourDirectBlock66_checked
  · exact depthFourDirectBlock67_checked
  · exact depthFourDirectBlock68_checked
  · exact depthFourDirectBlock69_checked
  · exact depthFourDirectBlock70_checked
  · exact depthFourDirectBlock71_checked
  · exact depthFourDirectBlock72_checked
  · exact depthFourDirectBlock73_checked
  · exact depthFourDirectBlock74_checked
  · exact depthFourDirectBlock75_checked
  · exact depthFourDirectBlock76_checked
  · exact depthFourDirectBlock77_checked
  · exact depthFourDirectBlock78_checked
  · exact depthFourDirectBlock79_checked
  · exact depthFourDirectBlock80_checked
  · exact depthFourDirectBlock81_checked
  · exact depthFourDirectBlock82_checked
  · exact depthFourDirectBlock83_checked

theorem depthFourDirectRows_checked (i : Fin 5376) :
    checkDepthFourRow depthFourEntry depthFourSeed depthFourPartialCorner (depthFourDirectRow i) = true := by
  let block : Fin 84 := ⟨i.val / 64, by have := i.isLt; omega⟩
  let index : Fin 64 := ⟨i.val % 64, Nat.mod_lt _ (by decide)⟩
  have eq : depthFourRowIndex block index = i := Fin.ext (Nat.div_add_mod i.val 64)
  rw [← eq]
  exact List.all_eq_true.mp (depthFourDirectBlocks_checked block) index (List.mem_finRange index)

set_option maxRecDepth 8192 in
theorem depthFourRouteBlocks_checked (b : Fin 80) :
    ∃ data, checkDepthFourRoute depthFourAxis depthFourAdjustment depthFourDirectRow b data = true := by
  obtain ⟨i, hi⟩ := b
  interval_cases i
  · exact ⟨_, depthFourRouteBlock0_checked⟩
  · exact ⟨_, depthFourRouteBlock1_checked⟩
  · exact ⟨_, depthFourRouteBlock2_checked⟩
  · exact ⟨_, depthFourRouteBlock3_checked⟩
  · exact ⟨_, depthFourRouteBlock4_checked⟩
  · exact ⟨_, depthFourRouteBlock5_checked⟩
  · exact ⟨_, depthFourRouteBlock6_checked⟩
  · exact ⟨_, depthFourRouteBlock7_checked⟩
  · exact ⟨_, depthFourRouteBlock8_checked⟩
  · exact ⟨_, depthFourRouteBlock9_checked⟩
  · exact ⟨_, depthFourRouteBlock10_checked⟩
  · exact ⟨_, depthFourRouteBlock11_checked⟩
  · exact ⟨_, depthFourRouteBlock12_checked⟩
  · exact ⟨_, depthFourRouteBlock13_checked⟩
  · exact ⟨_, depthFourRouteBlock14_checked⟩
  · exact ⟨_, depthFourRouteBlock15_checked⟩
  · exact ⟨_, depthFourRouteBlock16_checked⟩
  · exact ⟨_, depthFourRouteBlock17_checked⟩
  · exact ⟨_, depthFourRouteBlock18_checked⟩
  · exact ⟨_, depthFourRouteBlock19_checked⟩
  · exact ⟨_, depthFourRouteBlock20_checked⟩
  · exact ⟨_, depthFourRouteBlock21_checked⟩
  · exact ⟨_, depthFourRouteBlock22_checked⟩
  · exact ⟨_, depthFourRouteBlock23_checked⟩
  · exact ⟨_, depthFourRouteBlock24_checked⟩
  · exact ⟨_, depthFourRouteBlock25_checked⟩
  · exact ⟨_, depthFourRouteBlock26_checked⟩
  · exact ⟨_, depthFourRouteBlock27_checked⟩
  · exact ⟨_, depthFourRouteBlock28_checked⟩
  · exact ⟨_, depthFourRouteBlock29_checked⟩
  · exact ⟨_, depthFourRouteBlock30_checked⟩
  · exact ⟨_, depthFourRouteBlock31_checked⟩
  · exact ⟨_, depthFourRouteBlock32_checked⟩
  · exact ⟨_, depthFourRouteBlock33_checked⟩
  · exact ⟨_, depthFourRouteBlock34_checked⟩
  · exact ⟨_, depthFourRouteBlock35_checked⟩
  · exact ⟨_, depthFourRouteBlock36_checked⟩
  · exact ⟨_, depthFourRouteBlock37_checked⟩
  · exact ⟨_, depthFourRouteBlock38_checked⟩
  · exact ⟨_, depthFourRouteBlock39_checked⟩
  · exact ⟨_, depthFourRouteBlock40_checked⟩
  · exact ⟨_, depthFourRouteBlock41_checked⟩
  · exact ⟨_, depthFourRouteBlock42_checked⟩
  · exact ⟨_, depthFourRouteBlock43_checked⟩
  · exact ⟨_, depthFourRouteBlock44_checked⟩
  · exact ⟨_, depthFourRouteBlock45_checked⟩
  · exact ⟨_, depthFourRouteBlock46_checked⟩
  · exact ⟨_, depthFourRouteBlock47_checked⟩
  · exact ⟨_, depthFourRouteBlock48_checked⟩
  · exact ⟨_, depthFourRouteBlock49_checked⟩
  · exact ⟨_, depthFourRouteBlock50_checked⟩
  · exact ⟨_, depthFourRouteBlock51_checked⟩
  · exact ⟨_, depthFourRouteBlock52_checked⟩
  · exact ⟨_, depthFourRouteBlock53_checked⟩
  · exact ⟨_, depthFourRouteBlock54_checked⟩
  · exact ⟨_, depthFourRouteBlock55_checked⟩
  · exact ⟨_, depthFourRouteBlock56_checked⟩
  · exact ⟨_, depthFourRouteBlock57_checked⟩
  · exact ⟨_, depthFourRouteBlock58_checked⟩
  · exact ⟨_, depthFourRouteBlock59_checked⟩
  · exact ⟨_, depthFourRouteBlock60_checked⟩
  · exact ⟨_, depthFourRouteBlock61_checked⟩
  · exact ⟨_, depthFourRouteBlock62_checked⟩
  · exact ⟨_, depthFourRouteBlock63_checked⟩
  · exact ⟨_, depthFourRouteBlock64_checked⟩
  · exact ⟨_, depthFourRouteBlock65_checked⟩
  · exact ⟨_, depthFourRouteBlock66_checked⟩
  · exact ⟨_, depthFourRouteBlock67_checked⟩
  · exact ⟨_, depthFourRouteBlock68_checked⟩
  · exact ⟨_, depthFourRouteBlock69_checked⟩
  · exact ⟨_, depthFourRouteBlock70_checked⟩
  · exact ⟨_, depthFourRouteBlock71_checked⟩
  · exact ⟨_, depthFourRouteBlock72_checked⟩
  · exact ⟨_, depthFourRouteBlock73_checked⟩
  · exact ⟨_, depthFourRouteBlock74_checked⟩
  · exact ⟨_, depthFourRouteBlock75_checked⟩
  · exact ⟨_, depthFourRouteBlock76_checked⟩
  · exact ⟨_, depthFourRouteBlock77_checked⟩
  · exact ⟨_, depthFourRouteBlock78_checked⟩
  · exact ⟨_, depthFourRouteBlock79_checked⟩

/-- Every state in this coset is solved by the verified full and partial rows. -/
theorem depthFourCoset_solved
    (seeds : ∀ i, RowSound (depthFourSeed i).1 (depthFourSeed i).2 physicalBits)
    (partialRows : ∀ i, CosetRowSound (depthFourPosition depthFourBase) 20 (depthFourPartialCorner i) physicalBits)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFourBase)) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFourBase _ reachable phase
  apply checkDepthFourRoute_sound depthFourAdjustment_correct _ depthFourRouteBlocks_checked
  intro i
  exact checkDepthFourRow_sound depthFourEntries_checked seeds partialRows (depthFourDirectRows_checked i)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
