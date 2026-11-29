module

public import Rubik.Slotnet59Checked
import Mathlib.Tactic

/-! Row setup and switching act trivially when none of their row depths are
present. The check is on the full reference cube. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

private def checkIdle (t : OneTurnStage) : Bool :=
  (moved (batchWord (m := 2) [] [] t.baseline)).card == 0 &&
    (moved (batchWord (m := 2) [] [] t.switch)).card == 0

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem idle0 : batch0.all checkIdle = true := by decide +kernel
private theorem idle1 : batch1.all checkIdle = true := by decide +kernel
private theorem idle2 : batch2.all checkIdle = true := by decide +kernel
private theorem idle3 : batch3.all checkIdle = true := by decide +kernel
private theorem idle4 : batch4.all checkIdle = true := by decide +kernel
private theorem idle5 : batch5.all checkIdle = true := by decide +kernel
private theorem idle6 : batch6.all checkIdle = true := by decide +kernel
private theorem idle7 : batch7.all checkIdle = true := by decide +kernel

private theorem eval_eq_one_of_card_zero {m : ℕ} (word : List (Move m))
    (h : (moved word).card = 0) : eval permutation word = 1 := by
  apply Equiv.ext
  intro s
  by_contra hne
  have hm := (mem_moved _ s).mpr hne
  rw [Finset.card_eq_zero.mp h] at hm
  exact Finset.notMem_empty _ hm

theorem reference_idle (t : OneTurnStage) (ht : t ∈ stages) :
    eval permutation (batchWord (m := 2) [] [] t.baseline) = 1 ∧
    eval permutation (batchWord (m := 2) [] [] t.switch) = 1 := by
  have h : stages.all checkIdle = true := by
    simp only [stages, List.all_append, idle0, idle1, idle2, idle3, idle4, idle5, idle6, idle7,
      Bool.and_self]
  have hc := List.all_eq_true.mp h t ht
  simp only [checkIdle, Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨eval_eq_one_of_card_zero _ hc.1, eval_eq_one_of_card_zero _ hc.2⟩

end Rubik.Cube.Slotnet59
