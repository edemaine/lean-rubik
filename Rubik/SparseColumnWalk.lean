module

public import Rubik.OneTurnStrip
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-! Visit only the permitted row settings. Returning to the baseline between
settings adds at most two row switches per row and setting. -/

@[expose] public section

namespace Rubik.OneTurnStrip

variable {R C M G : Type*} [DecidableEq R]

def patternSetup (rows : List R) (switch : R → List M) (pattern : Finset R) : List M :=
  rows.flatMap fun row => if row ∈ pattern then switch row else []

def sparseColumnWord (inverse : M → M) (rows : List R) (switch : R → List M) (turn : C → M)
    (setting : C → Finset R) : List (Finset R) → List C → List M
  | [], _ => []
  | pattern :: rest, cols =>
    let setup := patternSetup rows switch pattern
    setup ++ (cols.filter fun col => setting col == pattern).map turn ++ undo inverse setup ++
      sparseColumnWord inverse rows switch turn setting rest
        (cols.filter fun col => !(setting col == pattern))

theorem sparseColumnWord_supported (inverse : M → M) (rows : List R)
    (switch : R → List M) (turn : C → M) (setting : C → Finset R)
    (patterns : List (Finset R)) (cols : List C) (P : M → Prop)
    (hinv : ∀ m, P m → P (inverse m)) (hr : ∀ r ∈ rows, ∀ m ∈ switch r, P m)
    (hc : ∀ c ∈ cols, P (turn c)) : ∀ m ∈ sparseColumnWord inverse rows switch turn setting patterns cols, P m := by
  have hsetup (pat : Finset R) : ∀ m ∈ patternSetup rows switch pat, P m := by
    intro m hm
    obtain ⟨r, hr', h⟩ := List.mem_flatMap.mp hm
    by_cases hp : r ∈ pat
    · exact hr r hr' m (by simpa only [ite_eq_left hp] using h)
    · simp [hp] at h
  induction patterns generalizing cols with
  | nil => simp [sparseColumnWord]
  | cons p ps ih =>
    intro m hm
    simp only [sparseColumnWord, List.mem_append] at hm
    rcases hm with (((hs | ht) | hu) | hrest)
    · exact hsetup p m hs
    · obtain ⟨c, h, rfl⟩ := List.mem_map.mp ht
      exact hc c (List.mem_of_mem_filter h)
    · obtain ⟨t, h, rfl⟩ := List.mem_map.mp hu
      exact hinv _ (hsetup p t (List.mem_reverse.mp h))
    · exact ih _ (fun c h => hc c (List.mem_of_mem_filter h)) m hrest

theorem patternSetup_length_le (rows : List R) (switch : R → List M) (pattern : Finset R)
    (K : ℕ) (hK : ∀ row ∈ rows, (switch row).length ≤ K) :
    (patternSetup rows switch pattern).length ≤ rows.length * K := by
  induction rows with
  | nil => simp [patternSetup]
  | cons row rows ih =>
    have hrow := hK row List.mem_cons_self
    have htail := ih (fun r hr => hK r (List.mem_cons_of_mem _ hr))
    simp only [patternSetup, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    split <;> simp_all [patternSetup] <;> omega

theorem sparseColumnWord_length_le (inverse : M → M) (rows : List R) (switch : R → List M)
    (turn : C → M) (setting : C → Finset R) (patterns : List (Finset R)) (cols : List C)
    (K : ℕ) (hK : ∀ row ∈ rows, (switch row).length ≤ K) :
    (sparseColumnWord inverse rows switch turn setting patterns cols).length ≤
      cols.length + patterns.length * (2 * (rows.length * K)) := by
  induction patterns generalizing cols with
  | nil => simp [sparseColumnWord]
  | cons pattern rest ih =>
    have hp := patternSetup_length_le rows switch pattern K hK
    have hs := List.length_eq_length_filter_add (l := cols) (fun c => setting c == pattern)
    specialize ih (cols.filter fun c => !(setting c == pattern))
    simp only [sparseColumnWord, List.length_append, List.length_map, undo_length,
      List.length_cons, Nat.succ_mul, Nat.zero_mul, Nat.zero_add]
    simp only [Nat.succ_mul, Nat.zero_mul, Nat.zero_add] at ih
    omega

/-- In a projection where only this column acts, the walk implements its
prescribed conjugated turn when its setting is among the visited patterns. -/
theorem eval_sparseColumnWord [Group G] [DecidableEq C] (move : M → G) (inverse : M → M)
    (hinv : ∀ m, move (inverse m) = (move m)⁻¹)
    (rows : List R) (switch : R → List M) (turn : C → M) (setting : C → Finset R)
    (patterns : List (Finset R)) (cols : List C) (col : C) (hn : cols.Nodup)
    (hother : ∀ c ∈ cols, c ≠ col → move (turn c) = 1) :
    eval move (sparseColumnWord inverse rows switch turn setting patterns cols) =
      if col ∈ cols ∧ setting col ∈ patterns then
        (eval move (patternSetup rows switch (setting col)))⁻¹ * move (turn col) *
          eval move (patternSetup rows switch (setting col))
      else 1 := by
  induction patterns generalizing cols with
  | nil => simp [sparseColumnWord]
  | cons pattern rest ih =>
    let matching := cols.filter fun c => setting c == pattern
    let remaining := cols.filter fun c => !(setting c == pattern)
    have hfirst : eval move (matching.map turn) = if col ∈ matching then move (turn col) else 1 := by
      simpa [columnWord, selectedSwitches] using eval_columnWord move inverse hinv
        (fun (_ : Unit) => []) turn (fun _ _ => false) col [] matching (hn.filter _)
        (fun c hc => hother c (List.mem_filter.mp hc).1)
    have hrest := ih remaining (hn.filter _)
      (fun c hc => hother c (List.mem_filter.mp hc).1)
    simp only [sparseColumnWord, eval_append, eval_undo _ _ hinv]
    change
      eval move (sparseColumnWord inverse rows switch turn setting rest remaining) *
        ((eval move (patternSetup rows switch pattern))⁻¹ *
          (eval move (matching.map turn) * eval move (patternSetup rows switch pattern))) = _
    rw [hfirst, hrest]
    by_cases hset : setting col = pattern
    · by_cases hcol : col ∈ cols
      · simp [matching, remaining, hset, hcol, mul_assoc]
      · simp [matching, remaining, hcol]
    · simp [matching, remaining, hset]

private theorem eval_patternSetup_idle [Group G] (move : M → G) (rows : List R)
    (switch : R → List M) (pattern : Finset R)
    (hidle : ∀ row ∈ rows, eval move (switch row) = 1) :
    eval move (patternSetup rows switch pattern) = 1 := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have hr := hidle r List.mem_cons_self
    have ht := ih (fun r' hr' => hidle r' (List.mem_cons_of_mem _ hr'))
    change eval move ((if r ∈ pattern then switch r else []) ++ patternSetup rows switch pattern) = 1
    rw [eval_append, ht, one_mul]
    by_cases hm : r ∈ pattern <;> simp [hm, hr]

/-- When projected row switches are idle, a complete sparse walk executes
the column turns in some order. -/
theorem eval_sparse_idleRows [Group G] (move : M → G) (inverse : M → M)
    (hinv : ∀ m, move (inverse m) = (move m)⁻¹)
    (rows : List R) (switch : R → List M) (turn : C → M) (setting : C → Finset R)
    (patterns : List (Finset R)) (cols : List C)
    (hcomplete : ∀ c ∈ cols, setting c ∈ patterns)
    (hidle : ∀ row ∈ rows, eval move (switch row) = 1) :
    ∃ order : List C, order.Perm cols ∧
      eval move (sparseColumnWord inverse rows switch turn setting patterns cols) =
        eval move (order.map turn) := by
  induction patterns generalizing cols with
  | nil =>
    cases cols with
    | nil => exact ⟨[], .refl _, rfl⟩
    | cons c cols => simpa using hcomplete c List.mem_cons_self
  | cons pattern rest ih =>
    let matching := cols.filter fun c => setting c == pattern
    let remaining := cols.filter fun c => !(setting c == pattern)
    have htail (c : C) (hc : c ∈ remaining) : setting c ∈ rest := by
      obtain ⟨hc, hno⟩ := List.mem_filter.mp hc
      rcases List.mem_cons.mp (hcomplete c hc) with he | he
      · simp [he] at hno
      · exact he
    obtain ⟨order, horder, hwalk⟩ := ih remaining htail
    refine ⟨matching ++ order, (List.Perm.append_left _ horder).trans ?_, ?_⟩
    · exact List.filter_append_perm (fun c => setting c == pattern) _
    · simp only [sparseColumnWord, List.map_append, eval_append, eval_undo _ _ hinv]
      change eval move (sparseColumnWord inverse rows switch turn setting rest remaining) *
        ((eval move (patternSetup rows switch pattern))⁻¹ *
          (eval move (matching.map turn) * eval move (patternSetup rows switch pattern))) = _
      rw [hwalk, eval_patternSetup_idle _ _ _ _ hidle, inv_one, one_mul, mul_one]

end Rubik.OneTurnStrip
