module

public import Rubik.FlatConjugated
public import Rubik.FlatOdd
public import Rubik.FlatCounting
import all Rubik.FlatOdd
import Mathlib.Tactic

/-! The conjugated-column solver preserves the central cross after the
last strip. The cross can therefore be solved in advance. -/

@[expose] public section

namespace Rubik.Flat.Odd

open Finset

private theorem conjugated_group_centralCol {m : Nat} (a b : Bool)
    (rows cols : Finset (Fin m)) (q : State m) (i : Coord m) :
    execute ((Conjugated.groupWord a b rows cols).map liftMove) q i none = q i none := by
  by_cases hr : ∃ r ∈ rows, i = some (r, a) <;>
    simp [Conjugated.groupWord, lift_rowWord, lift_colWord, hr]

private theorem conjugated_group_centralRow {m : Nat} (a b : Bool)
    (rows cols : Finset (Fin m)) (q : State m) (j : Coord m) :
    execute ((Conjugated.groupWord a b rows cols).map liftMove) q none j =
      if ∃ c ∈ cols, j = some (c, b) then !(q none j) else q none j := by
  simp [Conjugated.groupWord, lift_rowWord, lift_colWord]

private theorem conjugated_pass_centralCol {m : Nat} (a b : Bool)
    (hit : Fin m → Fin m → Bool) (rows : Finset (Fin m)) (q : State m) (i : Coord m) :
    execute ((Conjugated.pass a b hit rows univ).map liftMove) q i none = q i none := by
  simp only [Conjugated.pass, List.map_flatMap]
  apply run_grouped_fixes
  intro r _ state
  apply conjugated_group_centralCol

private theorem conjugated_pass_centralRow {m : Nat} (a b : Bool)
    (hit : Fin m → Fin m → Bool) (rows : Finset (Fin m)) (q : State m) (j : Coord m) :
    execute ((Conjugated.pass a b hit rows univ).map liftMove) q none j =
      if ∃ c : Fin m, j = some (c, b) then !(q none j) else q none j := by
  let G : Grid (Move m) (State m) Bool Unit (Coord m) :=
    ⟨execute, fun _ => rfl, execute_append, fun state _ c => state none c⟩
  let hits (r : Finset (Fin m)) := decide (∃ c ∈ columns hit rows univ r, j = some (c, b))
  have exists_hit : rows.powerset.toList.any hits = true ↔ ∃ c : Fin m, j = some (c, b) := by
    simp only [List.any_eq_true, mem_toList, hits, decide_eq_true_eq]
    constructor
    · rintro ⟨r, _, c, _, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨pattern hit rows c, pattern_mem_powerset _ _ _, c,
        mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  have hu (r : Finset (Fin m)) (_ : r ∈ rows.powerset.toList) (r' : Finset (Fin m))
      (_ : r' ∈ rows.powerset.toList) (hr : hits r = true) (hr' : hits r' = true) : r = r' := by
    obtain ⟨c, hc, he⟩ := of_decide_eq_true hr
    obtain ⟨c', hc', he'⟩ := of_decide_eq_true hr'
    have eq : c = c' := congrArg Prod.fst (Option.some.inj (he.symm.trans he'))
    subst c'
    exact (mem_filter.mp hc).2.symm.trans (mem_filter.mp hc').2
  have h := RectangleStage.execute_unique (grid := G) rows.powerset.toList
    (fun r => (Conjugated.groupWord a b r (columns hit rows univ r)).map liftMove)
    hits (! ·) () j (by
      intro r _ state
      simpa only [G, hits, decide_eq_true_eq] using
        conjugated_group_centralRow a b r (columns hit rows univ r) state j)
    rows.powerset.nodup_toList hu q
  simpa only [Conjugated.pass, List.map_flatMap, G, exists_hit] using h

private theorem conjugated_strip_centralCol {m : Nat} (base : Board (Fin m) (Fin m)) (w t : Nat)
    (q : State m) (i : Coord m) :
    execute ((Conjugated.stripWord base w t).map liftMove) q i none = q i none := by
  simp only [Conjugated.stripWord, List.map_append, execute_append, conjugated_pass_centralCol]

private theorem conjugated_strip_centralRow {m : Nat} (base : Board (Fin m) (Fin m)) (w t : Nat)
    (q : State m) (j : Coord m) :
    execute ((Conjugated.stripWord base w t).map liftMove) q none j =
      if ∃ c : Fin m, j = some (c, true) then !(q none j) else q none j := by
  simp only [Conjugated.stripWord, List.map_append, execute_append, conjugated_pass_centralRow]
  by_cases h : ∃ c : Fin m, j = some (c, false) <;> simp [h]

private theorem conjugated_cross {m : Nat} (base : Board (Fin m) (Fin m)) (w : Nat)
    (q : State m) (i j : Coord m) (hc : i = none ∨ j = none) :
    execute ((Conjugated.solution base w).map liftMove) q i j = q i j := by
  rcases hc with rfl | rfl
  · have h (t : Nat) :
        execute ((Conjugated.firstStrips base w t).map liftMove) q none j =
          if Conjugated.parity t && decide (∃ c : Fin m, j = some (c, true)) then !(q none j)
          else q none j := by
      induction t with
      | zero => simp [Conjugated.firstStrips, Conjugated.parity, execute]
      | succ t ih =>
        rw [Conjugated.prefix_succ, List.map_append, execute_append, conjugated_strip_centralRow, ih,
          Conjugated.parity_succ]
        by_cases hj : ∃ c : Fin m, j = some (c, true) <;>
          cases Conjugated.parity t <;> simp [hj]
    simpa [Conjugated.solution, Conjugated.parity, Conjugated.stripCount] using h (Conjugated.stripCount m w)
  · have h (t : Nat) :
        execute ((Conjugated.firstStrips base w t).map liftMove) q i none = q i none := by
      induction t with
      | zero => rfl
      | succ t ih => rw [Conjugated.prefix_succ, List.map_append, execute_append, conjugated_strip_centralCol, ih]
    exact h _

/-- At most 4m+1 extra turns suffice for the central cross of a board of
side 2m+1. -/
theorem flat_odd_conjugated_solve {m w : Nat} (hw : 0 < w) (scramble : List (Move m)) :
    ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
      word.length ≤ 4 * m + 1 + 3 * ((m / w + 2) * (m + w * 2 ^ w)) := by
  let q := execute scramble (fun _ _ => false)
  let pre := crossPrep q
  let p := execute pre q
  let body := Conjugated.solution (inner p) w
  have hvalid (i j : Fin m) : valid (inner p i j) = true := by
    rw [show p = execute (scramble ++ pre) (fun _ _ => false) from (execute_append _ _ _).symm,
      inner_execute]
    exact Flat.execute_valid _ _ (fun _ _ => rfl) i j
  refine ⟨pre ++ body.map liftMove, ?_, ?_⟩
  · change execute (pre ++ body.map liftMove) q = _
    rw [execute_append]
    funext i j
    by_cases hc : i = none ∨ j = none
    · rw [conjugated_cross _ _ _ _ _ hc]
      exact (crossPrep_spec q).2 i j hc
    · cases i with
      | none => exact (hc (Or.inl rfl)).elim
      | some i =>
        cases j with
        | none => exact (hc (Or.inr rfl)).elim
        | some j =>
          have he : inner (execute (body.map liftMove) p) = fun _ _ => solved := by
            rw [execute_lift]
            exact Conjugated.solution_spec _ _ hvalid
          have point := congrArg (fun o => color (o i.1 j.1) i.2 j.2) he
          rcases i with ⟨i, a⟩
          rcases j with ⟨j, b⟩
          cases a <;> cases b <;> exact point
  · simp only [List.length_append, List.length_map]
    exact Nat.add_le_add (crossPrep_spec q).1 (Conjugated.solution_length _ _ hw)

open Filter
open scoped Topology

/-- The conjugated-column algorithm also has leading coefficient 3/4
for reachable odd flat cubes. -/
theorem flat_odd_conjugated_asymptotic_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
        (word.length : ℝ) ≤ (3 / 4 + ε) * (2 * (m : ℝ) + 1) ^ 2 / lg (2 * (m : ℝ) + 1) := by
  let c : ℝ := 3 / 4 + ε / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let δ := (ε / 2) / c
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [Conjugated.budget_eventually (ε / 4) (by positivity),
    cross_negligible (ε / 4) (by positivity), shift_side δ hδ] with m hm hcross hshift
  intro scramble
  obtain ⟨word, hsolve, hlength⟩ := flat_odd_conjugated_solve hm.1 scramble
  refine ⟨word, hsolve, ?_⟩
  let n := 2 * (m : ℝ)
  let w := stripWidth (m : ℝ)
  let budget : ℕ := 3 * ((m / w + 2) * (m + w * 2 ^ w))
  have hlength' : (word.length : ℝ) ≤ (4 * (m : ℝ) + 1) + (budget : ℝ) := by
    exact_mod_cast hlength
  have hbudget : (budget : ℝ) ≤ (3 / 4 + ε / 4) * n ^ 2 / lg n := hm.2
  have hfactor : c * (1 + δ) = 3 / 4 + ε := by dsimp [δ, c] at *; field_simp; ring
  calc
    _ ≤ (4 * (m : ℝ) + 1) + (budget : ℝ) := hlength'
    _ ≤ (ε / 4) * n ^ 2 / lg n + (3 / 4 + ε / 4) * n ^ 2 / lg n := add_le_add hcross hbudget
    _ = c * (n ^ 2 / lg n) := by dsimp [c]; ring
    _ ≤ c * ((1 + δ) * (n + 1) ^ 2 / lg (n + 1)) := mul_le_mul_of_nonneg_left hshift hc.le
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hfactor]

end Rubik.Flat.Odd

namespace Rubik.Flat.Conjugated

/-- The ratio of the new upper-bound coefficient to the counting lower
bound is less than 1.161. -/
theorem coefficient_ratio_lt : (3 / 4 : ℝ) / flatCountingConstant < 1161 / 1000 := by
  have h := flat_coefficient_ratio_lt
  rw [show (3 / 2 : ℝ) = 2 * (3 / 4) by norm_num, mul_div_assoc] at h
  linarith

end Rubik.Flat.Conjugated
