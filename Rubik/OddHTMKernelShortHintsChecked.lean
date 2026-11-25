module

public import Rubik.OddHTMKernelShortHintPartA
public import Rubik.OddHTMKernelShortHintPartB
public import Rubik.OddHTMKernelShortHintPartC
public import Rubik.OddHTMKernelShortHintPartD
public import Rubik.OddHTMKernelShortHintPartE
public import Rubik.OddHTMKernelShortHintPartF
public import Rubik.OddHTMKernelShortHintPartG
public import Rubik.OddHTMKernelShortHintPartH
public import Rubik.OddHTMKernelShortHintPartI
public import Rubik.OddHTMKernelShortHintPartJ
public import Rubik.OddHTMKernelShortHintPartK
public import Rubik.OddHTMKernelShortRosterChecked
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM

private theorem shortHints0_checked (b : Fin 1) :
    ∃ data, checkShortHintBlock 0 (128 * b.val) data = true := by
  fin_cases b
  · exact ⟨_, shortHint0Block0_checked⟩

private theorem shortHints1_checked (b : Fin 1) :
    ∃ data, checkShortHintBlock 1 (128 * b.val) data = true := by
  fin_cases b
  · exact ⟨_, shortHint1Block0_checked⟩

private theorem shortHints2_checked (b : Fin 3) :
    ∃ data, checkShortHintBlock 2 (128 * b.val) data = true := by
  fin_cases b
  · exact ⟨_, shortHint2Block0_checked⟩
  · exact ⟨_, shortHint2Block1_checked⟩
  · exact ⟨_, shortHint2Block2_checked⟩

private theorem shortHints3_checked (b : Fin 46) :
    ∃ data, checkShortHintBlock 3 (128 * b.val) data = true := by
  fin_cases b
  · exact ⟨_, shortHint3Block0_checked⟩
  · exact ⟨_, shortHint3Block1_checked⟩
  · exact ⟨_, shortHint3Block2_checked⟩
  · exact ⟨_, shortHint3Block3_checked⟩
  · exact ⟨_, shortHint3Block4_checked⟩
  · exact ⟨_, shortHint3Block5_checked⟩
  · exact ⟨_, shortHint3Block6_checked⟩
  · exact ⟨_, shortHint3Block7_checked⟩
  · exact ⟨_, shortHint3Block8_checked⟩
  · exact ⟨_, shortHint3Block9_checked⟩
  · exact ⟨_, shortHint3Block10_checked⟩
  · exact ⟨_, shortHint3Block11_checked⟩
  · exact ⟨_, shortHint3Block12_checked⟩
  · exact ⟨_, shortHint3Block13_checked⟩
  · exact ⟨_, shortHint3Block14_checked⟩
  · exact ⟨_, shortHint3Block15_checked⟩
  · exact ⟨_, shortHint3Block16_checked⟩
  · exact ⟨_, shortHint3Block17_checked⟩
  · exact ⟨_, shortHint3Block18_checked⟩
  · exact ⟨_, shortHint3Block19_checked⟩
  · exact ⟨_, shortHint3Block20_checked⟩
  · exact ⟨_, shortHint3Block21_checked⟩
  · exact ⟨_, shortHint3Block22_checked⟩
  · exact ⟨_, shortHint3Block23_checked⟩
  · exact ⟨_, shortHint3Block24_checked⟩
  · exact ⟨_, shortHint3Block25_checked⟩
  · exact ⟨_, shortHint3Block26_checked⟩
  · exact ⟨_, shortHint3Block27_checked⟩
  · exact ⟨_, shortHint3Block28_checked⟩
  · exact ⟨_, shortHint3Block29_checked⟩
  · exact ⟨_, shortHint3Block30_checked⟩
  · exact ⟨_, shortHint3Block31_checked⟩
  · exact ⟨_, shortHint3Block32_checked⟩
  · exact ⟨_, shortHint3Block33_checked⟩
  · exact ⟨_, shortHint3Block34_checked⟩
  · exact ⟨_, shortHint3Block35_checked⟩
  · exact ⟨_, shortHint3Block36_checked⟩
  · exact ⟨_, shortHint3Block37_checked⟩
  · exact ⟨_, shortHint3Block38_checked⟩
  · exact ⟨_, shortHint3Block39_checked⟩
  · exact ⟨_, shortHint3Block40_checked⟩
  · exact ⟨_, shortHint3Block41_checked⟩
  · exact ⟨_, shortHint3Block42_checked⟩
  · exact ⟨_, shortHint3Block43_checked⟩
  · exact ⟨_, shortHint3Block44_checked⟩
  · exact ⟨_, shortHint3Block45_checked⟩

private theorem shortHint_block (length : Fin 4) (code : Fin (18 ^ length.val)) :
    ∃ data, checkShortHintBlock length.val (128 * (code.val / 128)) data = true := by
  have bound := code.isLt
  fin_cases length
  · exact shortHints0_checked ⟨code.val / 128, by change code.val < 1 at bound; omega⟩
  · exact shortHints1_checked ⟨code.val / 128, by change code.val < 18 at bound; omega⟩
  · exact shortHints2_checked ⟨code.val / 128, by change code.val < 324 at bound; omega⟩
  · exact shortHints3_checked ⟨code.val / 128, by change code.val < 5832 at bound; omega⟩

theorem shortCosetHints_complete (length : Fin 4) (code : Fin (18 ^ length.val)) :
    ∃ i, checkShortRosterWord shortCosetJobs (shortWordAt length.val code.val) i = true := by
  obtain ⟨data, checked⟩ := shortHint_block length code
  have remainder : code.val % 128 < 128 := Nat.mod_lt _ (by decide)
  have eq : 128 * (code.val / 128) + code.val % 128 = code.val := Nat.div_add_mod code.val 128
  have addr : 128 * (code.val / 128) + code.val % 128 < 18 ^ length.val := eq.symm ▸ code.isLt
  exact ⟨_, eq ▸ checkShortHintBlock_sound checked remainder addr⟩

/-- Every coset with a phase-two entry of at most three turns satisfies the twenty-turn bound
when the seventeen-turn subgroup ball covers all positions outside the recorded exceptions. -/
theorem solvedBy_twenty_of_three_turn_entry (ball : Phase17BallSound) (w entry : List Turn)
    (length : entry.length ≤ 3) (enters : eval action entry * eval action w ∈ phaseStabilizer) :
    SolvedBy 20 (eval action w) :=
  solvedBy_of_short_roster (phaseTwo_eighteen_of_ball ball) ball shortCosetShifts_clear
    shortCosetJobs_checked shortCosetHints_complete w entry length enters

end Rubik.Cube.Odd.HTM
