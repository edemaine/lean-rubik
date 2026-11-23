module

public import Init.Data.List.MinMaxOn
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! Discrete strip-width optimization for a fixed number of strips (Appendix B). -/

@[expose] public section

namespace Rubik

/-- Split the rows into consecutive widths differing by at most one. -/
def balancedWidths (rows strips : ℕ) : List ℕ :=
  List.replicate (rows % strips) (rows / strips + 1) ++
    List.replicate (strips - rows % strips) (rows / strips)

theorem balancedWidths_length {rows strips : ℕ} (h : 0 < strips) :
    (balancedWidths rows strips).length = strips := by
  have := Nat.mod_lt rows h
  simp only [balancedWidths, List.length_append, List.length_replicate]
  omega

theorem balancedWidths_sum {rows strips : ℕ} (h : 0 < strips) :
    (balancedWidths rows strips).sum = rows := by
  let r := rows % strips
  let q := rows / strips
  have hr : r ≤ strips := (Nat.mod_lt rows h).le
  simp only [balancedWidths, List.sum_append, List.sum_replicate, nsmul_eq_mul]
  change r * (q + 1) + (strips - r) * q = rows
  have hqr : r + (strips - r) = strips := by omega
  calc
    _ = (r + (strips - r)) * q + r := by ring
    _ = rows := by rw [hqr]; exact Nat.div_add_mod rows strips

theorem balancedWidths_entry {rows strips w : ℕ} (hw : w ∈ balancedWidths rows strips) :
    w = rows / strips ∨ w = rows / strips + 1 := by
  rcases List.mem_append.mp hw with h | h
  · exact Or.inr (List.eq_of_mem_replicate h)
  · exact Or.inl (List.eq_of_mem_replicate h)

theorem balancedWidths_positive {rows strips w : ℕ} (h : 0 < strips) (hs : strips ≤ rows)
    (hw : w ∈ balancedWidths rows strips) : 0 < w := by
  have hq := Nat.div_pos hs h
  rcases balancedWidths_entry hw with rfl | rfl <;> omega

/-- The line through two adjacent samples of a discretely convex
sequence lies below all its integer samples. -/
private theorem support_line (f : ℕ → ℤ) (h : Monotone (fun i => f (i + 1) - f i))
    (q w : ℕ) : f q + ((w : ℤ) - q) * (f (q + 1) - f q) ≤ f w := by
  let d := f (q + 1) - f q
  by_cases hw : q ≤ w
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hw
    have hstep (n : ℕ) : f q + (n : ℤ) * d ≤ f (q + n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hn := h (show q ≤ q + n by omega)
        change d ≤ f (q + n + 1) - f (q + n) at hn
        push_cast
        rw [Nat.add_succ]
        linarith only [hn, ih]
    simpa [d] using hstep t
  · have hstep (n : ℕ) (hn : w + n ≤ q) : f (w + n) ≤ f w + (n : ℤ) * d := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hle : w + n ≤ q := by omega
        have hh := h hle
        change f (w + n + 1) - f (w + n) ≤ d at hh
        push_cast
        rw [Nat.add_succ]
        linarith only [hh, ih hle]
    have ht := hstep (q - w) (by omega)
    rw [show w + (q - w) = q by omega, Nat.cast_sub (by omega : w ≤ q)] at ht
    change f q + ((w : ℤ) - q) * d ≤ f w
    linarith only [ht]

private theorem sum_line (a b : ℤ) (widths : List ℕ) :
    (widths.map (fun w : ℕ => a + (w : ℤ) * b)).sum = (widths.length : ℤ) * a + (widths.sum : ℤ) * b := by
  induction widths with
  | nil => simp
  | cons w ws ih =>
    simp [ih, Nat.cast_add]
    ring

/-- For a fixed positive number of strips, a partition into widths
`rows / strips` and `rows / strips + 1` minimizes every discretely convex
separable cost. When `strips ≤ rows` all the optimal widths here are positive. -/
theorem balancedWidths_optimal (f : ℕ → ℤ) (hf : Monotone (fun w => f (w + 1) - f w))
    (widths : List ℕ) (hpos : 0 < widths.length) :
    ((balancedWidths widths.sum widths.length).map f).sum ≤ (widths.map f).sum := by
  let q := widths.sum / widths.length
  let d := f (q + 1) - f q
  let line (w : ℕ) := f q - (q : ℤ) * d + (w : ℤ) * d
  have hlo : (widths.map line).sum ≤ (widths.map f).sum := by
    apply List.sum_le_sum
    intro w _
    have h := support_line f hf q w
    change _ + (_ - _) * d ≤ _ at h
    unfold line
    linarith only [h]
  have heq : (balancedWidths widths.sum widths.length).map f =
      (balancedWidths widths.sum widths.length).map line := by
    apply List.map_congr_left
    intro w hw
    rcases balancedWidths_entry hw with h | h
    · change w = q at h
      subst w
      simp [line]
    · change w = q + 1 at h
      subst w
      simp only [line, d, Nat.cast_add, Nat.cast_one]
      ring
  rw [heq]
  unfold line at hlo ⊢
  rw [sum_line] at hlo
  rw [sum_line, balancedWidths_length hpos, balancedWidths_sum hpos]
  exact hlo

/-- The cost expression in Appendix B, measured in slice turns. -/
def appendixStripCost (halfInterior w : ℕ) : ℤ :=
  4 * (2 ^ w - 1) + 2 * (halfInterior : ℤ) + 2 ^ w * (w : ℤ)

theorem appendixStripCost_convex (halfInterior : ℕ) :
    Monotone (fun w => appendixStripCost halfInterior (w + 1) - appendixStripCost halfInterior w) := by
  apply monotone_nat_of_le_succ
  intro w
  simp only [appendixStripCost, pow_succ, Nat.cast_add, Nat.cast_one]
  have hpow : (0 : ℤ) ≤ 2 ^ w := by positivity
  have hmul : 0 ≤ (2 : ℤ) ^ w * (w : ℤ) := by positivity
  nlinarith only [hpow, hmul]

theorem appendixStripCost_balanced (widths : List ℕ) (hpos : 0 < widths.length) :
    ((balancedWidths widths.sum widths.length).map (appendixStripCost widths.sum)).sum ≤
      (widths.map (appendixStripCost widths.sum)).sum :=
  balancedWidths_optimal _ (appendixStripCost_convex _) widths hpos

/-- Evaluate a balanced partition without constructing its list of widths. -/
def balancedCost (f : ℕ → ℤ) (rows strips : ℕ) : ℤ :=
  (rows % strips : ℕ) * f (rows / strips + 1) +
    (strips - rows % strips : ℕ) * f (rows / strips)

theorem balancedCost_eq (f : ℕ → ℤ) (rows strips : ℕ) :
    balancedCost f rows strips = ((balancedWidths rows strips).map f).sum := by
  simp [balancedCost, balancedWidths, List.sum_replicate]

def candidateStripCounts (rows : ℕ) : List ℕ := (List.range rows).map Nat.succ

theorem mem_candidateStripCounts {k rows : ℕ} :
    k ∈ candidateStripCounts rows ↔ 0 < k ∧ k ≤ rows := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    omega
  · rintro ⟨hpos, hle⟩
    exact List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), by omega⟩

/-- Search only the possible strip counts. The score for each count uses the
two adjacent widths from its balanced partition. -/
def optimalStripCount (rows : ℕ) (h : 0 < rows) : ℕ :=
  (candidateStripCounts rows).minOn (balancedCost (appendixStripCost rows) rows)
    (List.ne_nil_of_mem (mem_candidateStripCounts.mpr (show 0 < 1 ∧ 1 ≤ rows by omega)))

def optimalStripWidths (rows : ℕ) : List ℕ :=
  if h : 0 < rows then balancedWidths rows (optimalStripCount rows h) else []

theorem optimalStripCount_bounds (rows : ℕ) (h : 0 < rows) :
    0 < optimalStripCount rows h ∧ optimalStripCount rows h ≤ rows :=
  mem_candidateStripCounts.mp List.minOn_mem

theorem optimalStripWidths_sum (rows : ℕ) : (optimalStripWidths rows).sum = rows := by
  by_cases h : 0 < rows
  · rw [optimalStripWidths, dite_eq_left h, balancedWidths_sum (optimalStripCount_bounds rows h).1]
  · have : rows = 0 := by omega
    subst rows
    rfl

theorem optimalStripWidths_positive {rows w : ℕ} (hw : w ∈ optimalStripWidths rows) :
    0 < w := by
  by_cases h : 0 < rows
  · rw [optimalStripWidths, dite_eq_left h] at hw
    obtain ⟨hp, hs⟩ := optimalStripCount_bounds rows h
    exact balancedWidths_positive hp hs hw
  · simp [optimalStripWidths, h] at hw

private theorem length_le_sum_of_positive (widths : List ℕ)
    (h : ∀ w ∈ widths, 0 < w) : widths.length ≤ widths.sum := by
  induction widths with
  | nil => simp
  | cons w ws ih =>
    have hw := h w (by simp)
    have hws := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The computed partition minimizes the Appendix B expression over all
partitions into positive integer widths. -/
theorem optimalStripWidths_optimal (widths : List ℕ) (h : ∀ w ∈ widths, 0 < w) :
    ((optimalStripWidths widths.sum).map (appendixStripCost widths.sum)).sum ≤
      (widths.map (appendixStripCost widths.sum)).sum := by
  cases widths with
  | nil => decide
  | cons w ws =>
    set widths := w :: ws
    have hn : 0 < widths.length := by simp [widths]
    have hs := length_le_sum_of_positive widths h
    have hrows : 0 < widths.sum := hn.trans_le hs
    have hm : widths.length ∈ candidateStripCounts widths.sum :=
      mem_candidateStripCounts.mpr ⟨hn, hs⟩
    have hmin := List.apply_minOn_le_of_mem
      (f := balancedCost (appendixStripCost widths.sum) widths.sum) hm
    change balancedCost _ _ (optimalStripCount widths.sum hrows) ≤ _ at hmin
    rw [balancedCost_eq, balancedCost_eq] at hmin
    rw [optimalStripWidths, dite_eq_left hrows]
    exact hmin.trans (appendixStripCost_balanced widths hn)

end Rubik
