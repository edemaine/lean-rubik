module

public import Rubik.Grid
public import Rubik.StripWidths
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

/-! Arbitrary positive strip widths, omitting the empty row mask
and counting each selected row exactly once per mask. -/

@[expose] public section

namespace Rubik.RectangleStage

open Finset
open scoped BigOperators

def stripSize (m base w : ℕ) : ℕ := min w (m - base)

def stripEmbedding (m base w : ℕ) : Fin (stripSize m base w) ↪ Fin m where
  toFun i := ⟨base + i.val, by
    have h := i.isLt.trans_le (min_le_right w (m - base))
    omega⟩
  inj' i j h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def rowInterval (m base w : ℕ) : Finset (Fin m) := univ.map (stripEmbedding m base w)

theorem rowInterval_card (m base w : ℕ) :
    (rowInterval m base w).card ≤ w := by
  rw [rowInterval, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  simp [stripSize]

theorem mem_rowInterval {m base w : ℕ} (i : Fin m) :
    i ∈ rowInterval m base w ↔ base ≤ i.val ∧ i.val < base + w := by
  constructor
  · intro h
    obtain ⟨r, _, hr⟩ := mem_map.mp h
    have he : base + r.val = i.val := congrArg Fin.val hr
    have hlt := r.isLt.trans_le (min_le_left w (m - base))
    omega
  · rintro ⟨hbase, hwidth⟩
    have hi := i.isLt
    refine mem_map.mpr ⟨⟨i.val - base, lt_min (by omega) (by omega)⟩, mem_univ _, Fin.ext ?_⟩
    change base + (i.val - base) = i.val
    omega

def rowIntervals (m : ℕ) : ℕ → List ℕ → List (Finset (Fin m))
  | _, [] => []
  | base, w :: ws => rowInterval m base w :: rowIntervals m (base + w) ws

theorem mem_rowIntervals {m base : ℕ} {ws : List ℕ} (i : Fin m) :
    (∃ s ∈ rowIntervals m base ws, i ∈ s) ↔ base ≤ i.val ∧ i.val < base + ws.sum := by
  induction ws generalizing base with
  | nil => simp [rowIntervals]
  | cons w ws ih =>
    simp only [rowIntervals, List.mem_cons, exists_eq_or_imp, mem_rowInterval, ih, List.sum_cons]
    omega

/-- Indices remain distinct even if an interval were empty. -/
def indexedInterval {m base : ℕ} {ws : List ℕ}
    (i : Fin (rowIntervals m base ws).length) : Finset (Fin m) :=
  (rowIntervals m base ws)[i.val]

theorem unique_interval_index {m base : ℕ} {ws : List ℕ} (i : Fin m)
    (a b : Fin (rowIntervals m base ws).length)
    (ha : i ∈ indexedInterval a) (hb : i ∈ indexedInterval b) : a = b := by
  induction ws generalizing base with
  | nil => exact a.elim0
  | cons w ws ih =>
    have hind (a : Fin (rowIntervals m base (w :: ws)).length) :
        i ∈ indexedInterval a → a.val = 0 ∨ ∃ a' : Fin (rowIntervals m (base + w) ws).length,
          a.val = a'.val + 1 ∧ i ∈ indexedInterval a' := by
      intro h
      cases hval : a.val with
      | zero => exact Or.inl rfl
      | succ r =>
        have hr := a.isLt
        rw [hval] at hr
        exact Or.inr ⟨⟨r, Nat.lt_of_succ_lt_succ hr⟩, rfl, by
          simpa only [indexedInterval, rowIntervals, List.getElem_cons_succ, hval] using h⟩
    have hzero (a : Fin (rowIntervals m base (w :: ws)).length) (hz : a.val = 0)
        (ha : i ∈ indexedInterval a) : i.val < base + w := by
      have h : i ∈ rowInterval m base w := by
        simpa only [indexedInterval, rowIntervals, hz, List.getElem_cons_zero] using ha
      exact (mem_rowInterval i).mp h |>.2
    have hsucc (a : Fin (rowIntervals m (base + w) ws).length) (ha : i ∈ indexedInterval a) :
        base + w ≤ i.val :=
      ((mem_rowIntervals i).mp ⟨_, List.getElem_mem a.isLt, ha⟩).1
    apply Fin.ext
    rcases hind a ha with hza | ⟨a', hra, ha'⟩ <;> rcases hind b hb with hzb | ⟨b', hrb, hb'⟩
    · omega
    · have := hzero a hza ha
      have := hsucc b' hb'
      omega
    · have := hzero b hzb hb
      have := hsucc a' ha'
      omega
    · rw [hra, hrb, ih a' b' ha' hb']

theorem sum_powerset_cards {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ a ∈ s.powerset, a.card) = s.card * 2 ^ (s.card - 1) := by
  have hf (i : α) (hi : i ∈ s) :
      (s.powerset.filter fun a => i ∈ a).card = 2 ^ (s.card - 1) := by
    have he : (s.powerset.filter fun a => i ∈ a) =
        (s.erase i).powerset.image (insert i) := by
      ext a
      simp only [mem_filter, mem_powerset, mem_image]
      constructor
      · rintro ⟨hs, ha⟩
        exact ⟨a.erase i, fun x hx => mem_erase.mpr
          ⟨(mem_erase.mp hx).1, hs (mem_of_mem_erase hx)⟩, insert_erase ha⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨insert_subset hi (fun x hx => mem_of_mem_erase (hu hx)), mem_insert_self _ _⟩
    rw [he, card_image_of_injOn, card_powerset, card_erase_of_mem hi]
    intro a ha b hb h
    have hna : i ∉ a := fun hm => notMem_erase i s ((mem_powerset.mp ha) hm)
    have hnb : i ∉ b := fun hm => notMem_erase i s ((mem_powerset.mp hb) hm)
    simpa only [erase_insert hna, erase_insert hnb] using congrArg (fun t : Finset α => t.erase i) h
  have he (a : Finset α) (ha : a ∈ s.powerset) :
      a.card = ∑ i ∈ s, if i ∈ a then 1 else 0 := by
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
    have h : s.filter (· ∈ a) = a := by
      ext x
      exact mem_filter.trans ⟨And.right, fun hx => ⟨mem_powerset.mp ha hx, hx⟩⟩
    rw [h]
  calc
    ∑ a ∈ s.powerset, a.card = ∑ a ∈ s.powerset, ∑ i ∈ s, if i ∈ a then 1 else 0 :=
      sum_congr rfl he
    _ = ∑ i ∈ s, (s.powerset.filter fun a => i ∈ a).card := by
      rw [sum_comm]
      simp only [← sum_filter, sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
    _ = _ := by
      rw [sum_congr rfl hf]
      simp


/-- Every nonempty row pattern contributes at most one rectangle. -/
noncomputable def rectangles {m : ℕ} (hit : Fin m → Fin m → Bool) (rows : Finset (Fin m)) :
    List (Finset (Fin m) × Finset (Fin m)) :=
  (rows.powerset.erase ∅).toList.map (fun r => (r, columns hit rows univ r))

theorem rectangles_length {m : ℕ} (hit : Fin m → Fin m → Bool) (rows : Finset (Fin m)) :
    (rectangles hit rows).length = 2 ^ rows.card - 1 := by
  simp [rectangles, card_erase_of_mem (mem_powerset.mpr (empty_subset rows)), card_powerset]

theorem rectangles_row_total {m : ℕ} (hit : Fin m → Fin m → Bool) (rows : Finset (Fin m)) :
    ((rectangles hit rows).map (fun r => r.1.card)).sum = rows.card * 2 ^ (rows.card - 1) := by
  simp only [rectangles, List.map_map, Function.comp_def, sum_map_toList]
  have he := sum_erase_add rows.powerset (fun r : Finset (Fin m) => r.card)
    (mem_powerset.mpr (empty_subset rows))
  simpa only [card_empty, Nat.add_zero, sum_powerset_cards] using he

theorem rectangles_column_total {m : ℕ} (hit : Fin m → Fin m → Bool) (rows : Finset (Fin m)) :
    ((rectangles hit rows).map (fun r => r.2.card)).sum ≤ m := by
  simp only [rectangles, List.map_map, Function.comp_def, sum_map_toList]
  refine (sum_le_sum_of_subset (erase_subset _ _) :
    (∑ x ∈ rows.powerset.erase ∅, (columns hit rows univ x).card) ≤
      ∑ x ∈ rows.powerset, (columns hit rows univ x).card).trans ?_
  rw [sum_column_cards, card_univ, Fintype.card_fin]

variable {M Q C : Type*} {m : ℕ} {g : Grid M Q C (Fin m) (Fin m)}

theorem execute_rectangles (t : RectangleStage g) (hit : Fin m → Fin m → Bool)
    (rows : Finset (Fin m)) (q : Q) (i j : Fin m) :
    g.cell (g.execute ((rectangles hit rows).flatMap (fun r => t.word r.1 r.2)) q) i j =
      if i ∈ rows ∧ hit i j = true then t.action (g.cell q i j) else g.cell q i j := by
  let ps := (rows.powerset.erase ∅).toList
  let active (rs : Finset (Fin m)) := decide (i ∈ rs ∧ j ∈ columns hit rows univ rs)
  change g.cell (g.execute ((ps.map _).flatMap _) q) i j = _
  rw [List.flatMap_map, execute_unique ps _ active t.action i j
    (fun r _ q' => by simpa only [active, decide_eq_true_eq] using t.effect r _ q' i j) (nodup_toList _)]
  · have he : ps.any active = true ↔ i ∈ rows ∧ hit i j = true := by
      rw [List.any_eq_true]
      simp only [active, decide_eq_true_eq]
      constructor
      · rintro ⟨r, _, hi, hj⟩
        have h := (mem_filter.mp hj).2
        exact mem_filter.mp (h ▸ hi)
      · intro h
        have hmem : i ∈ pattern hit rows j := mem_filter.mpr h
        refine ⟨pattern hit rows j, ?_, hmem, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
        exact mem_toList.mpr (mem_erase.mpr ⟨ne_empty_of_mem hmem, pattern_mem_powerset _ _ _⟩)
    cases h : ps.any active with
    | false =>
      have hno : ¬(i ∈ rows ∧ hit i j = true) := by
        intro hh
        have hh' := he.mpr hh
        rw [h] at hh'
        contradiction
      simp [hno]
    | true => simp [he.mp h]
  · intro a _ b _ ha hb
    exact ((mem_filter.mp ((of_decide_eq_true ha).2)).2).symm.trans
      (mem_filter.mp ((of_decide_eq_true hb).2)).2

noncomputable def rectanglesFor {m : ℕ} (hit : Fin m → Fin m → Bool) (widths : List ℕ) :
    List (Finset (Fin m) × Finset (Fin m)) :=
  (rowIntervals m 0 widths).flatMap (rectangles hit)

theorem execute_rectanglesFor (t : RectangleStage g) (hit : Fin m → Fin m → Bool)
    (ws : List ℕ) (hs : ws.sum = m) (q : Q) (i j : Fin m) :
    g.cell (g.execute ((rectanglesFor hit ws).flatMap (fun r => t.word r.1 r.2)) q) i j =
      if hit i j then t.action (g.cell q i j) else g.cell q i j := by
  let rows := rowIntervals m 0 ws
  let block := fun r => (rectangles hit r).flatMap (fun p => t.word p.1 p.2)
  let active (k : Fin rows.length) := decide (i ∈ indexedInterval k ∧ hit i j = true)
  have he : rows = (List.finRange rows.length).map (fun k => indexedInterval k) := by
    apply List.ext_getElem
    · simp
    · intro k h₁ h₂
      simp [indexedInterval, rows]
  have han : (List.finRange rows.length).any active = hit i j := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    simp only [active, decide_eq_true_eq]
    constructor
    · rintro ⟨k, _, _, h⟩
      exact h
    · intro h
      obtain ⟨r, hr, hi⟩ := (mem_rowIntervals (base := 0) (ws := ws) i).mpr (by simp [hs, i.isLt])
      change r ∈ rows at hr
      rw [he] at hr
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact ⟨l, hl, hi, h⟩
  have hu (a b : Fin rows.length) (ha : active a = true) (hb : active b = true) : a = b :=
    unique_interval_index i a b (of_decide_eq_true ha).1 (of_decide_eq_true hb).1
  have h := execute_unique (grid := g) (List.finRange rows.length) (fun k => block (indexedInterval k))
    active t.action i j (fun k _ q' => by simpa only [active, decide_eq_true_eq] using execute_rectangles t hit (indexedInterval k) q' i j)
    (List.nodup_finRange _) (fun a _ b _ => hu a b) q
  rw [han] at h
  rw [rectanglesFor, List.flatMap_assoc]
  change g.cell (g.execute (rows.flatMap block) q) i j = _
  rw [he, List.flatMap_map]
  exact h


def stripCharge (m fixed row col w : ℕ) : ℕ :=
  fixed * (2 ^ w - 1) + row * (w * 2 ^ (w - 1)) + col * m

theorem stripCharge_mono (m fixed row col : ℕ) :
    Monotone (stripCharge m fixed row col) := by
  intro a b h
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hprev := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_right h 1)
  unfold stripCharge
  gcongr

private theorem rectangle_length_le (m fixed row col : ℕ)
    (hit : Fin m → Fin m → Bool) (rows : Finset (Fin m))
    (word : Finset (Fin m) × Finset (Fin m) → List M)
    (hw : ∀ r, (word r).length ≤ fixed + row * r.1.card + col * r.2.card) :
    ((rectangles hit rows).flatMap word).length ≤ stripCharge m fixed row col rows.card := by
  have h (xs : List (Finset (Fin m) × Finset (Fin m))) :
      (xs.flatMap word).length ≤ fixed * xs.length +
        row * (xs.map fun r => r.1.card).sum + col * (xs.map fun r => r.2.card).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons,
        Nat.mul_add, Nat.mul_one]
      have hx := hw x
      omega
  refine (h _).trans ?_
  rw [rectangles_length, rectangles_row_total]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (rectangles_column_total hit rows)) _

theorem rectanglesFor_length_le (m fixed row col : ℕ) (hit : Fin m → Fin m → Bool)
    (ws : List ℕ) (word : Finset (Fin m) × Finset (Fin m) → List M)
    (hw : ∀ r, (word r).length ≤ fixed + row * r.1.card + col * r.2.card) :
    ((rectanglesFor hit ws).flatMap word).length ≤ (ws.map (stripCharge m fixed row col)).sum := by
  have h (b : ℕ) : (((rowIntervals m b ws).flatMap (rectangles hit)).flatMap word).length ≤
      (ws.map (stripCharge m fixed row col)).sum := by
    induction ws generalizing b with
    | nil => simp [rowIntervals]
    | cons w ws ih =>
      simp only [rowIntervals, List.flatMap_cons, List.flatMap_append, List.length_append, List.map_cons,
        List.sum_cons]
      exact Nat.add_le_add ((rectangle_length_le m fixed row col _ _ _ hw).trans
        (stripCharge_mono m fixed row col (rowInterval_card m b w))) (ih _)
  exact h 0

end Rubik.RectangleStage
