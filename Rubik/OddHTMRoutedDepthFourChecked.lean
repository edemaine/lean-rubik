module

public import Rubik.OddHTMRoutedDepthFourReplayPartA
public import Rubik.OddHTMRoutedDepthFourReplayPartB
public import Rubik.OddHTMRoutedDepthFourReplayPartC
public import Rubik.OddHTMRoutedDepthFourReplayPartD
public import Rubik.OddHTMRoutedDepthFourReplayPartE
public import Rubik.OddHTMRoutedDepthFourReplayPartF
public import Rubik.OddHTMRoutedDepthFourReplayPartG
public import Rubik.OddHTMRoutedDepthFourReplayPartH
public import Rubik.OddHTMRoutedDepthFourReplayPartI
public import Rubik.OddHTMRoutedDepthFourReplayPartJ
public import Rubik.OddHTMRoutedDepthFourReplayPartK
public import Rubik.OddHTMRoutedDepthFourReplayPartL
public import Rubik.OddHTMKernelDepthFourCanonical
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

private theorem depthFourSeedBlocks_checked (b : Fin 12) : checkDepthFourSeedBlock b = true := by
  fin_cases b
  · exact depthFourSeedBlock0_checked
  · exact depthFourSeedBlock1_checked
  · exact depthFourSeedBlock2_checked
  · exact depthFourSeedBlock3_checked
  · exact depthFourSeedBlock4_checked
  · exact depthFourSeedBlock5_checked
  · exact depthFourSeedBlock6_checked
  · exact depthFourSeedBlock7_checked
  · exact depthFourSeedBlock8_checked
  · exact depthFourSeedBlock9_checked
  · exact depthFourSeedBlock10_checked
  · exact depthFourSeedBlock11_checked

private theorem depthFourPartialBlocks_checked (b : Fin 12) : checkDepthFourPartialBlock b = true := by
  fin_cases b
  · exact depthFourPartialBlock0_checked
  · exact depthFourPartialBlock1_checked
  · exact depthFourPartialBlock2_checked
  · exact depthFourPartialBlock3_checked
  · exact depthFourPartialBlock4_checked
  · exact depthFourPartialBlock5_checked
  · exact depthFourPartialBlock6_checked
  · exact depthFourPartialBlock7_checked
  · exact depthFourPartialBlock8_checked
  · exact depthFourPartialBlock9_checked
  · exact depthFourPartialBlock10_checked
  · exact depthFourPartialBlock11_checked

theorem depthFourSeeds_sound (i : Fin 120) : RowSound (depthFourSeed i).1 (depthFourSeed i).2 physicalBits := by
  let b : Fin 12 := ⟨i.val / 10, by have := i.isLt; omega⟩
  let j : Fin 10 := ⟨i.val % 10, Nat.mod_lt _ (by decide)⟩
  have eq : depthFourSeedIndex b j = i := Fin.ext (Nat.div_add_mod i.val 10)
  apply checkDepthFourSeed_sound
  rw [← eq]
  exact List.all_eq_true.mp (depthFourSeedBlocks_checked b) j (List.mem_finRange j)

theorem depthFourPartialRows_sound (i : Fin 72) :
    CosetRowSound (depthFourPosition depthFourBase) 20 (depthFourPartialCorner i) physicalBits := by
  let b : Fin 12 := ⟨i.val / 6, by have := i.isLt; omega⟩
  let j : Fin 6 := ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩
  have eq : depthFourPartialIndexInBlock b j = i := Fin.ext (Nat.div_add_mod i.val 6)
  apply checkDepthFourPartial_sound
  rw [← eq]
  exact List.all_eq_true.mp (depthFourPartialBlocks_checked b) j (List.mem_finRange j)

/-- Every reachable state in the selected depth-four coset has a twenty-turn solution. -/
theorem depthFourCoset_solved_checked (g : PositionPerm) (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFourBase)) : SolvedBy 20 g :=
  depthFourCoset_solved depthFourSeeds_sound depthFourPartialRows_sound reachable phase

/-- This cover supplies a solved key in the canonical census. -/
theorem depthFourCanonical_solved :
    ∃ key ∈ canonicalJobs, ∀ w : List Turn, validWordKey w = key → SolvedBy 20 (eval action w) :=
  ⟨validWordKey (depthFourCanonicalWord.map turnAt), depthFourCanonicalWord_mem,
    depthFourCanonicalWord_solved depthFourCoset_solved_checked⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
