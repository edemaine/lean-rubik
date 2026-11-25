module

public import Rubik.OddHTMKernelPhaseJobRecords
public import Rubik.OddHTMKernelCanonicalCheck
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def checkFiveTurnWord (entry : Nat × List (Fin 18)) : Bool :=
  let (rank, word) := entry
  let key := recordedWordKey word
  decide (word.length = 5) && checkCanonical key && (recordedJobAddress key == rank)

theorem checkFiveTurnWord_sound {r : Nat} {digits : List (Fin 18)}
    (checked : checkFiveTurnWord (r, digits) = true) :
    ∃ w : List Turn, w.length = 5 ∧ IsCanonical (jobKey w) ∧ (validWordKey w).rank.val = r := by
  simp only [checkFiveTurnWord, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, recordedWordKey_eq] at checked
  have bound : (digits.map turnAt).length = 5 := by simpa only [List.length_map] using checked.1.1
  have rank := checked.2
  rw [← validWordKey_unpack, recordedJobAddress_eq, ← ValidJobKey.rank_val] at rank
  exact ⟨digits.map turnAt, bound, (checkCanonical_word _).mp checked.1.2, rank⟩

end Rubik.Cube.Odd.HTM.KernelCover
