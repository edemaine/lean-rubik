module

public import Rubik.OddHTMRoutedPhase17SeedPartA
public import Rubik.OddHTMRoutedPhase17SeedPartB
public import Rubik.OddHTMRoutedPhase17SeedPartC
public import Rubik.OddHTMRoutedPhase17SeedPartD
public import Rubik.OddHTMRoutedPhase17SeedPartE
public import Rubik.OddHTMRoutedPhase17SeedPartF
public import Rubik.OddHTMKernelPhase17CoverChecked
public import Rubik.OddHTMKernelShortHintsChecked
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

private theorem phase17SeedBlocks_checked (block : Fin 11) : checkStoredPhase17SeedBlock block = true := by
  fin_cases block
  · exact phase17SeedBlock0_checked
  · exact phase17SeedBlock1_checked
  · exact phase17SeedBlock2_checked
  · exact phase17SeedBlock3_checked
  · exact phase17SeedBlock4_checked
  · exact phase17SeedBlock5_checked
  · exact phase17SeedBlock6_checked
  · exact phase17SeedBlock7_checked
  · exact phase17SeedBlock8_checked
  · exact phase17SeedBlock9_checked
  · exact phase17SeedBlock10_checked

theorem phase17Seeds_sound (i : Fin 121) : Phase17SeedSound (phase17Seed i) := by
  let b : Fin 11 := ⟨i.val / 11, by have := i.isLt; omega⟩
  let j : Fin 11 := ⟨i.val % 11, Nat.mod_lt _ (by decide)⟩
  have eq : phase17SeedIndex b j = i := Fin.ext (Nat.div_add_mod i.val 11)
  apply storedPhase17Seed_sound
  rw [← eq]
  exact List.all_eq_true.mp (phase17SeedBlocks_checked b) j (List.mem_finRange j)

/-- Every subgroup position outside the recorded exceptions is within seventeen turns. -/
theorem phase17Ball_sound : Phase17BallSound := phase17Ball_of_checked_seeds phase17Seeds_sound

theorem solvedBy_twenty_of_three_turn_entry_checked (w entry : List Turn)
    (length : entry.length ≤ 3) (enters : eval action entry * eval action w ∈ phaseStabilizer) :
    SolvedBy 20 (eval action w) := solvedBy_twenty_of_three_turn_entry phase17Ball_sound w entry length enters

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
