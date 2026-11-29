module

public import Rubik.Slotnet59Data
public import Rubik.OneTurnStrip
import Mathlib.Tactic

/-! The stripwise slotnet59 program and its move budget. The choice function
supplies the two-option routing decisions for the center grid. -/

@[expose] public section

namespace Rubik.Cube

def OneTurnStage.columnAt {m : ℕ} (stage : OneTurnStage) (d : Fin (m + 1)) : Move m :=
  (stage.column.1, (d, stage.column.2.1.2), stage.column.2.2)

/-- Run the baseline in all strip rows, then dispatch the column turns during the row walk. -/
def OneTurnStage.stripWord {m : ℕ} (stage : OneTurnStage) (rows cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) : List (Move m) :=
  OneTurnStrip.stripWord inverse (batchWord rows [] stage.baseline)
    (fun row => batchWord [row] [] stage.switch) stage.columnAt choice rows cols

namespace Slotnet59

open Filter

set_option maxRecDepth 8192 in
private theorem wordLengths : stages.all
    (fun stage => decide (stage.baseline.length ≤ 30 ∧ stage.switch.length ≤ 11)) = true := by
  decide +kernel

private theorem batch_no_columns_le {m : ℕ} (rows : List (Fin (m + 1))) (ref : List (Move 2))
    (k w : ℕ) (hk : ref.length ≤ k) (hw : rows.length ≤ w) :
    (batchWord rows [] ref).length ≤ k + k * w := by
  rw [batchWord_length]
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
  gcongr <;> exact (List.countP_le_length).trans hk

private theorem batch_single_row_le {m : ℕ} (row : Fin (m + 1)) (ref : List (Move 2)) :
    (batchWord [row] [] ref).length ≤ ref.length := by
  rw [batchWord_length]
  simp only [List.length_singleton, List.length_nil, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
  have h := List.length_eq_length_filter_add (l := ref) (fun t => t.2.1.1 == 0)
  simp only [← List.countP_eq_length_filter] at h
  rw [h]
  apply Nat.add_le_add_left
  apply List.countP_mono_left
  intro t _ ht
  have hdepth : t.2.1.1 = 1 := beq_iff_eq.mp ht
  simp [hdepth]

theorem strip_length_le {m w : ℕ} (stage : OneTurnStage) (hstage : stage ∈ stages)
    (rows cols : List (Fin (m + 1))) (hr : rows.length ≤ w) (hc : cols.length ≤ m + 1)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    (stage.stripWord rows cols choice).length ≤ (m + 1) + (82 + 60 * w) * 2 ^ w := by
  have h := of_decide_eq_true (List.all_eq_true.mp wordLengths _ hstage)
  exact OneTurnStrip.stripWord_budget inverse (batchWord rows [] stage.baseline)
    (fun row => batchWord [row] [] stage.switch) stage.columnAt choice rows cols
    w (m + 1) 30 30 11 hr hc (batch_no_columns_le rows _ 30 w h.1 hr)
    (fun row _ => (batch_single_row_le row _).trans h.2)

/-- Complete all stages on each strip before moving on to the next strip. -/
def plan {m : ℕ} (strips : List (List (Fin (m + 1)) × List (Fin (m + 1))))
    (choice : (List (Fin (m + 1)) × List (Fin (m + 1))) → OneTurnStage →
      Fin (m + 1) → Fin (m + 1) → Bool) : List (Move m) :=
  strips.flatMap fun strip =>
    stages.flatMap fun stage => stage.stripWord strip.1 strip.2 (choice strip stage)

private theorem length_flatMap_le {A B : Type*} (xs : List A) (emit : A → List B) (k : ℕ)
    (h : ∀ x ∈ xs, (emit x).length ≤ k) : (xs.flatMap emit).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x List.mem_cons_self
    have htail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem plan_length_le {m w : ℕ}
    (strips : List (List (Fin (m + 1)) × List (Fin (m + 1))))
    (choice : (List (Fin (m + 1)) × List (Fin (m + 1))) → OneTurnStage →
      Fin (m + 1) → Fin (m + 1) → Bool)
    (hn : strips.length ≤ (m + 1) / w + 1)
    (hsize : ∀ strip ∈ strips, strip.1.length ≤ w ∧ strip.2.length ≤ m + 1) :
    (plan strips choice).length ≤
      59 * (((m + 1) / w + 1) * ((m + 1) + (82 + 60 * w) * 2 ^ w)) := by
  let cost := (m + 1) + (82 + 60 * w) * 2 ^ w
  have hstrip (strip : List (Fin (m + 1)) × List (Fin (m + 1))) (hs : strip ∈ strips) :
      (stages.flatMap fun stage => stage.stripWord strip.1 strip.2 (choice strip stage)).length
        ≤ 59 * cost := by
    rw [← stages_length]
    exact length_flatMap_le _ _ _ (fun stage hstage =>
      strip_length_le stage hstage _ _ (hsize strip hs).1 (hsize strip hs).2 _)
  refine (length_flatMap_le strips _ (59 * cost) hstrip).trans ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)

/-- The program generated from any such strip choices has the 59/4 leading
move coefficient. Correct routing of the choices is a separate obligation. -/
theorem plan_budget_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let w := stripWidth ((m + 1 : ℕ) : ℝ)
      ∀ (strips : List (List (Fin (m + 1)) × List (Fin (m + 1))))
        (choice : (List (Fin (m + 1)) × List (Fin (m + 1))) → OneTurnStage →
          Fin (m + 1) → Fin (m + 1) → Bool),
        strips.length ≤ (m + 1) / w + 1 →
        (∀ strip ∈ strips, strip.1.length ≤ w ∧ strip.2.length ≤ m + 1) →
        ((plan strips choice).length : ℝ) ≤
          (59 / 4 + ε) * (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (OneTurnStrip.stageBudget_eventually 59 30 30 11 ε hε)
  refine eventually_atTop.mpr ⟨N, fun m hm strips choice hcount hsize => ?_⟩
  have h := plan_length_le strips choice hcount hsize
  have hb := (hN (m + 1) (by omega)).2
  exact (Nat.cast_le.mpr h).trans (by simpa using hb)

end Slotnet59

end Rubik.Cube
