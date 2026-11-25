module

public import Rubik.OddHTMRoutedPhase18CoverPartA
public import Rubik.OddHTMRoutedPhase18CoverPartB
public import Rubik.OddHTMRoutedPhase18CoverPartC
public import Rubik.OddHTMRoutedPhase18CoverPartD
public import Rubik.OddHTMRoutedPhase18CoverPartE
public import Rubik.OddHTMRoutedPhase18CoverPartF
public import Rubik.OddHTMRoutedPhase18CoverPartG
public import Rubik.OddHTMRoutedPhase18CoverPartH
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

theorem phase18PathBlocks_checked (b : Fin 8) : checkPhase18PathBlock b = true := by
  fin_cases b
  · exact phase18PathBlockA_checked
  · exact phase18PathBlockB_checked
  · exact phase18PathBlockC_checked
  · exact phase18PathBlockD_checked
  · exact phase18PathBlockE_checked
  · exact phase18PathBlockF_checked
  · exact phase18PathBlockG_checked
  · exact phase18PathBlockH_checked

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem phase18Blocks_checked (b : Fin 80) :
    ∃ data, checkPhase18Block b data = true := by
  obtain ⟨c, hc⟩ := b
  interval_cases c
  · exact ⟨_, phase18Block0_checked⟩
  · exact ⟨_, phase18Block1_checked⟩
  · exact ⟨_, phase18Block2_checked⟩
  · exact ⟨_, phase18Block3_checked⟩
  · exact ⟨_, phase18Block4_checked⟩
  · exact ⟨_, phase18Block5_checked⟩
  · exact ⟨_, phase18Block6_checked⟩
  · exact ⟨_, phase18Block7_checked⟩
  · exact ⟨_, phase18Block8_checked⟩
  · exact ⟨_, phase18Block9_checked⟩
  · exact ⟨_, phase18Block10_checked⟩
  · exact ⟨_, phase18Block11_checked⟩
  · exact ⟨_, phase18Block12_checked⟩
  · exact ⟨_, phase18Block13_checked⟩
  · exact ⟨_, phase18Block14_checked⟩
  · exact ⟨_, phase18Block15_checked⟩
  · exact ⟨_, phase18Block16_checked⟩
  · exact ⟨_, phase18Block17_checked⟩
  · exact ⟨_, phase18Block18_checked⟩
  · exact ⟨_, phase18Block19_checked⟩
  · exact ⟨_, phase18Block20_checked⟩
  · exact ⟨_, phase18Block21_checked⟩
  · exact ⟨_, phase18Block22_checked⟩
  · exact ⟨_, phase18Block23_checked⟩
  · exact ⟨_, phase18Block24_checked⟩
  · exact ⟨_, phase18Block25_checked⟩
  · exact ⟨_, phase18Block26_checked⟩
  · exact ⟨_, phase18Block27_checked⟩
  · exact ⟨_, phase18Block28_checked⟩
  · exact ⟨_, phase18Block29_checked⟩
  · exact ⟨_, phase18Block30_checked⟩
  · exact ⟨_, phase18Block31_checked⟩
  · exact ⟨_, phase18Block32_checked⟩
  · exact ⟨_, phase18Block33_checked⟩
  · exact ⟨_, phase18Block34_checked⟩
  · exact ⟨_, phase18Block35_checked⟩
  · exact ⟨_, phase18Block36_checked⟩
  · exact ⟨_, phase18Block37_checked⟩
  · exact ⟨_, phase18Block38_checked⟩
  · exact ⟨_, phase18Block39_checked⟩
  · exact ⟨_, phase18Block40_checked⟩
  · exact ⟨_, phase18Block41_checked⟩
  · exact ⟨_, phase18Block42_checked⟩
  · exact ⟨_, phase18Block43_checked⟩
  · exact ⟨_, phase18Block44_checked⟩
  · exact ⟨_, phase18Block45_checked⟩
  · exact ⟨_, phase18Block46_checked⟩
  · exact ⟨_, phase18Block47_checked⟩
  · exact ⟨_, phase18Block48_checked⟩
  · exact ⟨_, phase18Block49_checked⟩
  · exact ⟨_, phase18Block50_checked⟩
  · exact ⟨_, phase18Block51_checked⟩
  · exact ⟨_, phase18Block52_checked⟩
  · exact ⟨_, phase18Block53_checked⟩
  · exact ⟨_, phase18Block54_checked⟩
  · exact ⟨_, phase18Block55_checked⟩
  · exact ⟨_, phase18Block56_checked⟩
  · exact ⟨_, phase18Block57_checked⟩
  · exact ⟨_, phase18Block58_checked⟩
  · exact ⟨_, phase18Block59_checked⟩
  · exact ⟨_, phase18Block60_checked⟩
  · exact ⟨_, phase18Block61_checked⟩
  · exact ⟨_, phase18Block62_checked⟩
  · exact ⟨_, phase18Block63_checked⟩
  · exact ⟨_, phase18Block64_checked⟩
  · exact ⟨_, phase18Block65_checked⟩
  · exact ⟨_, phase18Block66_checked⟩
  · exact ⟨_, phase18Block67_checked⟩
  · exact ⟨_, phase18Block68_checked⟩
  · exact ⟨_, phase18Block69_checked⟩
  · exact ⟨_, phase18Block70_checked⟩
  · exact ⟨_, phase18Block71_checked⟩
  · exact ⟨_, phase18Block72_checked⟩
  · exact ⟨_, phase18Block73_checked⟩
  · exact ⟨_, phase18Block74_checked⟩
  · exact ⟨_, phase18Block75_checked⟩
  · exact ⟨_, phase18Block76_checked⟩
  · exact ⟨_, phase18Block77_checked⟩
  · exact ⟨_, phase18Block78_checked⟩
  · exact ⟨_, phase18Block79_checked⟩

theorem phaseTwo_solvedBy_eighteen_of_seeds (seeds : Phase18SeedsSound)
    (g : preservedPhase) : SolvedBy 18 g.val :=
  phaseTwo_solvedBy_eighteen_of_seed_cover seeds (phase18Paths_of_blocks phase18PathBlocks_checked)
    phase18Blocks_checked g

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
