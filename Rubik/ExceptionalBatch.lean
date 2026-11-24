module

public import Rubik.ExceptionalBound
public import Rubik.Physical61Data
public meta import Rubik.Physical61Data
public meta import Rubik.ExceptionalBound
import Mathlib.Tactic

/-! Certify and undo the effects of a center batch at shared depths. -/

@[expose] public section

namespace Rubik.Cube

theorem liftOne_injective {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0) :
    Function.Injective (liftOne d) := by
  intro s t h
  rcases s with ⟨⟨⟨sx, sy, sz⟩, sf⟩, hs⟩
  rcases t with ⟨⟨⟨tx, ty, tz⟩, tf⟩, ht⟩
  have eq := congrArg Subtype.val h
  simp only [liftOne, mapSticker, mapSlot, mapPosition, mapCoord, Prod.mk.injEq] at eq
  obtain ⟨⟨⟨hx, hxs⟩, ⟨hy, hys⟩, hz, hzs⟩, hf⟩ := eq
  apply Subtype.ext
  exact Prod.ext (Prod.ext (Prod.ext (untagDepth_injective hd hx) hxs)
    (Prod.ext (Prod.ext (untagDepth_injective hd hy) hys)
      (Prod.ext (untagDepth_injective hd hz) hzs))) hf

def activeDepth {m : ℕ} (d : Fin (m + 1)) (depths : List (Fin (m + 1))) : List (Fin 2) :=
  if d ∈ depths then [1] else []

theorem eval_projectBatch {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (w : List (Move 2)) :
    eval (projectMove d) (batchWord rows cols w) =
      eval permutation (batchWord (activeDepth d rows) (activeDepth d cols) w) := by
  have hactive (depths : List (Fin (m + 1))) (hz : 0 ∉ depths) (i : Fin 2) :
      i ∈ activeDepth d depths ↔ untagDepth d i ∈ depths := by
    by_cases h : d ∈ depths <;> fin_cases i <;> simp [activeDepth, untagDepth, h, hz]
  have hnodup (depths : List (Fin (m + 1))) : (activeDepth d depths).Nodup := by
    by_cases h : d ∈ depths <;> simp [activeDepth, h]
  apply Equiv.ext
  intro s
  apply liftOne_injective hd
  rw [liftOne_projectWord hd]
  exact (mapSticker_batchWord_of_mem _ rfl (untagDepth_injective hd) _ _ rows cols
    (hnodup _) (hnodup _) hr hc (hactive _ hr0) (hactive _ hc0) w s).symm

/-- If a depth is absent on either side of the batch, all stickers in its
four-by-four projection are fixed. -/
def checkQuiet (w : List (Move 2)) : Bool :=
  (moved (batchWord (m := 1) [] [] w)).card == 0 &&
  (moved (batchWord (m := 1) [1] [] w)).card == 0 &&
  (moved (batchWord (m := 1) [] [1] w)).card == 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem physical61_quiet_check : physical61Templates.all (fun t => checkQuiet t.word) = true := by
  decide +kernel

private theorem eval_eq_one_of_moved_card_zero {m : ℕ} (w : List (Move m))
    (hw : (moved w).card = 0) :
    eval permutation w = 1 := by
  apply Equiv.ext
  intro s
  rw [Equiv.Perm.one_apply]
  by_contra hne
  have hmem : s ∈ moved w := (mem_moved w s).mpr hne
  rw [Finset.card_eq_zero.mp hw] at hmem
  exact Finset.notMem_empty _ hmem

theorem eval_projectBatch_quiet {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (w : List (Move 2)) (hcheck : checkQuiet w = true)
    (h : ¬ (d ∈ rows ∧ d ∈ cols)) :
    eval (projectMove d) (batchWord rows cols w) = 1 := by
  rw [eval_projectBatch hd rows cols hr hc hr0 hc0]
  apply eval_eq_one_of_moved_card_zero
  simp only [checkQuiet, Bool.and_eq_true_iff, beq_iff_eq] at hcheck
  by_cases hr' : d ∈ rows
  · have hc' : d ∉ cols := fun hh => h ⟨hr', hh⟩
    simp only [activeDepth, hr', hc', ite_true, ite_false]
    exact hcheck.1.2
  · by_cases hc' : d ∈ cols
    · simp only [activeDepth, hr', hc', ite_true, ite_false]
      exact hcheck.2
    · simp only [activeDepth, hr', hc', ite_false]
      exact hcheck.1.1

theorem eval_projectBatch_shared {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (w : List (Move 2)) (hr' : d ∈ rows) (hc' : d ∈ cols) :
    eval (projectMove d) (batchWord rows cols w) =
      eval (projectMove d) (batchWord [d] [d] w) := by
  rw [eval_projectBatch hd rows cols hr hc hr0 hc0,
    eval_projectBatch hd [d] [d] (by simp) (by simp) (by simpa using hd.symm) (by simpa using hd.symm)]
  simp [activeDepth, hr', hc']


set_option maxRecDepth 8192 in
theorem physical61_word_lengths : physical61Templates.all (fun t => t.word.length ≤ 40) = true := by
  decide +kernel

end Rubik.Cube
