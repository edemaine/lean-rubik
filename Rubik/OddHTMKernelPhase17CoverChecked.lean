module

public import Rubik.OddHTMKernelPhase17CoverPartA
public import Rubik.OddHTMKernelPhase17CoverPartB
public import Rubik.OddHTMKernelPhase17CoverPartC
public import Rubik.OddHTMKernelPhase17CoverPartD
public import Rubik.OddHTMKernelPhase17CoverPartE
public import Rubik.OddHTMKernelPhase17CoverPartF
public import Rubik.OddHTMKernelPhase17CoverPartG
public import Rubik.OddHTMKernelPhase17CoverPartH
public import Rubik.OddHTMKernelPhase17ExceptionChecked
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

private theorem phase17PathBlock_checked (b : Fin 8) : checkPhase17PathBlock b = true := by
  fin_cases b
  · exact phase17PathBlock0_checked
  · exact phase17PathBlock1_checked
  · exact phase17PathBlock2_checked
  · exact phase17PathBlock3_checked
  · exact phase17PathBlock4_checked
  · exact phase17PathBlock5_checked
  · exact phase17PathBlock6_checked
  · exact phase17PathBlock7_checked

theorem phase17Paths_checked (i : Fin 1672) : checkPhase17Path phase17Seed phase17PathCodes i = true := by
  let b : Fin 8 := ⟨i.val / 209, by have := i.isLt; omega⟩
  let j : Fin 209 := ⟨i.val % 209, Nat.mod_lt _ (by decide)⟩
  have h : i = phase18PathAt b j := Fin.ext (by
    change i.val = 209 * (i.val / 209) + i.val % 209
    omega)
  rw [h]
  exact List.all_eq_true.mp (phase17PathBlock_checked b) j (List.mem_finRange j)

set_option maxRecDepth 8192 in
theorem phase17Blocks_checked (b : Fin 80) : ∃ data, checkPhase17Block phase17PathCodes b data = true := by
  obtain ⟨c, hc⟩ := b
  interval_cases c
  · exact ⟨_, phase17Block0_checked⟩
  · exact ⟨_, phase17Block1_checked⟩
  · exact ⟨_, phase17Block2_checked⟩
  · exact ⟨_, phase17Block3_checked⟩
  · exact ⟨_, phase17Block4_checked⟩
  · exact ⟨_, phase17Block5_checked⟩
  · exact ⟨_, phase17Block6_checked⟩
  · exact ⟨_, phase17Block7_checked⟩
  · exact ⟨_, phase17Block8_checked⟩
  · exact ⟨_, phase17Block9_checked⟩
  · exact ⟨_, phase17Block10_checked⟩
  · exact ⟨_, phase17Block11_checked⟩
  · exact ⟨_, phase17Block12_checked⟩
  · exact ⟨_, phase17Block13_checked⟩
  · exact ⟨_, phase17Block14_checked⟩
  · exact ⟨_, phase17Block15_checked⟩
  · exact ⟨_, phase17Block16_checked⟩
  · exact ⟨_, phase17Block17_checked⟩
  · exact ⟨_, phase17Block18_checked⟩
  · exact ⟨_, phase17Block19_checked⟩
  · exact ⟨_, phase17Block20_checked⟩
  · exact ⟨_, phase17Block21_checked⟩
  · exact ⟨_, phase17Block22_checked⟩
  · exact ⟨_, phase17Block23_checked⟩
  · exact ⟨_, phase17Block24_checked⟩
  · exact ⟨_, phase17Block25_checked⟩
  · exact ⟨_, phase17Block26_checked⟩
  · exact ⟨_, phase17Block27_checked⟩
  · exact ⟨_, phase17Block28_checked⟩
  · exact ⟨_, phase17Block29_checked⟩
  · exact ⟨_, phase17Block30_checked⟩
  · exact ⟨_, phase17Block31_checked⟩
  · exact ⟨_, phase17Block32_checked⟩
  · exact ⟨_, phase17Block33_checked⟩
  · exact ⟨_, phase17Block34_checked⟩
  · exact ⟨_, phase17Block35_checked⟩
  · exact ⟨_, phase17Block36_checked⟩
  · exact ⟨_, phase17Block37_checked⟩
  · exact ⟨_, phase17Block38_checked⟩
  · exact ⟨_, phase17Block39_checked⟩
  · exact ⟨_, phase17Block40_checked⟩
  · exact ⟨_, phase17Block41_checked⟩
  · exact ⟨_, phase17Block42_checked⟩
  · exact ⟨_, phase17Block43_checked⟩
  · exact ⟨_, phase17Block44_checked⟩
  · exact ⟨_, phase17Block45_checked⟩
  · exact ⟨_, phase17Block46_checked⟩
  · exact ⟨_, phase17Block47_checked⟩
  · exact ⟨_, phase17Block48_checked⟩
  · exact ⟨_, phase17Block49_checked⟩
  · exact ⟨_, phase17Block50_checked⟩
  · exact ⟨_, phase17Block51_checked⟩
  · exact ⟨_, phase17Block52_checked⟩
  · exact ⟨_, phase17Block53_checked⟩
  · exact ⟨_, phase17Block54_checked⟩
  · exact ⟨_, phase17Block55_checked⟩
  · exact ⟨_, phase17Block56_checked⟩
  · exact ⟨_, phase17Block57_checked⟩
  · exact ⟨_, phase17Block58_checked⟩
  · exact ⟨_, phase17Block59_checked⟩
  · exact ⟨_, phase17Block60_checked⟩
  · exact ⟨_, phase17Block61_checked⟩
  · exact ⟨_, phase17Block62_checked⟩
  · exact ⟨_, phase17Block63_checked⟩
  · exact ⟨_, phase17Block64_checked⟩
  · exact ⟨_, phase17Block65_checked⟩
  · exact ⟨_, phase17Block66_checked⟩
  · exact ⟨_, phase17Block67_checked⟩
  · exact ⟨_, phase17Block68_checked⟩
  · exact ⟨_, phase17Block69_checked⟩
  · exact ⟨_, phase17Block70_checked⟩
  · exact ⟨_, phase17Block71_checked⟩
  · exact ⟨_, phase17Block72_checked⟩
  · exact ⟨_, phase17Block73_checked⟩
  · exact ⟨_, phase17Block74_checked⟩
  · exact ⟨_, phase17Block75_checked⟩
  · exact ⟨_, phase17Block76_checked⟩
  · exact ⟨_, phase17Block77_checked⟩
  · exact ⟨_, phase17Block78_checked⟩
  · exact ⟨_, phase17Block79_checked⟩

theorem phase17Ball_of_checked_seeds (rows : ∀ i, Phase17SeedSound (phase17Seed i)) :
    Phase17BallSound :=
  phase17Ball_of_seed_cover rows phase17Paths_checked phase17Blocks_checked
    phase17Exceptions_closed_axial phase17Exceptions_closed_inv

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
