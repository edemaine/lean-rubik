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
    (hit : Fin m → Fin m → Bool) (rows : Finset (Fin m)) (patterns : List (Finset (Fin m)))
    (q : State m) (i : Coord m) :
    execute ((Conjugated.passUsing a b hit rows univ patterns).map liftMove) q i none = q i none := by
  simp only [Conjugated.passUsing, List.map_flatMap]
  apply run_grouped_fixes
  intro r _ state
  apply conjugated_group_centralCol

theorem conjugated_pass_centralRow_of_covers {m : Nat} (a b : Bool)
    (hit : Fin m → Fin m → Bool) (rows : Finset (Fin m)) (patterns : List (Finset (Fin m)))
    (hn : patterns.Nodup) (hcovers : ∀ c : Fin m, pattern hit rows c ∈ patterns)
    (q : State m) (j : Coord m) :
    execute ((Conjugated.passUsing a b hit rows univ patterns).map liftMove) q none j =
      if ∃ c : Fin m, j = some (c, b) then !(q none j) else q none j := by
  let G : Grid (Move m) (State m) Bool Unit (Coord m) :=
    ⟨execute, fun _ => rfl, execute_append, fun state _ c => state none c⟩
  let hits (r : Finset (Fin m)) := decide (∃ c ∈ columns hit rows univ r, j = some (c, b))
  have exists_hit : patterns.any hits = true ↔ ∃ c : Fin m, j = some (c, b) := by
    simp only [List.any_eq_true, hits, decide_eq_true_eq]
    constructor
    · rintro ⟨r, _, c, _, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨pattern hit rows c, hcovers c, c,
        mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  have hu (r : Finset (Fin m)) (_ : r ∈ patterns) (r' : Finset (Fin m))
      (_ : r' ∈ patterns) (hr : hits r = true) (hr' : hits r' = true) : r = r' := by
    obtain ⟨c, hc, he⟩ := of_decide_eq_true hr
    obtain ⟨c', hc', he'⟩ := of_decide_eq_true hr'
    have eq : c = c' := congrArg Prod.fst (Option.some.inj (he.symm.trans he'))
    subst c'
    exact (mem_filter.mp hc).2.symm.trans (mem_filter.mp hc').2
  have h := RectangleStage.execute_unique (grid := G) patterns
    (fun r => (Conjugated.groupWord a b r (columns hit rows univ r)).map liftMove)
    hits (! ·) () j (by
      intro r _ state
      simpa only [G, hits, decide_eq_true_eq] using
        conjugated_group_centralRow a b r (columns hit rows univ r) state j)
    hn hu q
  simpa only [Conjugated.passUsing, List.map_flatMap, G, exists_hit] using h

private theorem conjugated_pass_centralRow {m : Nat} (a b : Bool)
    (hit : Fin m → Fin m → Bool) (rows : Finset (Fin m)) (patterns : List (Finset (Fin m)))
    (hp : patterns.Perm rows.powerset.toList) (q : State m) (j : Coord m) :
    execute ((Conjugated.passUsing a b hit rows univ patterns).map liftMove) q none j =
      if ∃ c : Fin m, j = some (c, b) then !(q none j) else q none j :=
  conjugated_pass_centralRow_of_covers a b hit rows patterns
    (hp.nodup_iff.mpr rows.powerset.nodup_toList)
    (fun j => hp.mem_iff.mpr (mem_toList.mpr (pattern_mem_powerset _ _ j))) q j

theorem conjugated_pass_lift_perm {m : Nat} (a b : Bool) (hit : Fin m → Fin m → Bool)
    (rows : Finset (Fin m)) (patterns : List (Finset (Fin m)))
    (hp : patterns.Perm rows.powerset.toList) (q : State m) :
    execute ((Conjugated.passUsing a b hit rows univ patterns).map liftMove) q =
      execute ((Conjugated.pass a b hit rows univ).map liftMove) q := by
  have pivot := conjugated_pass_centralRow a b hit rows _ (.refl _) q
  have hi : inner (execute ((Conjugated.passUsing a b hit rows univ patterns).map liftMove) q) =
      inner (execute ((Conjugated.pass a b hit rows univ).map liftMove) q) := by
    rw [execute_lift, execute_lift]
    funext i j
    exact (Conjugated.execute_passUsing a b hit rows univ patterns hp (inner q) i j).trans
      (Conjugated.execute_pass a b hit rows univ (inner q) i j).symm
  funext i j
  cases i with
  | none => exact (conjugated_pass_centralRow a b hit rows patterns hp q j).trans (pivot j).symm
  | some i =>
    cases j with
    | none =>
      exact (conjugated_pass_centralCol a b hit rows patterns q (some i)).trans
        (conjugated_pass_centralCol a b hit rows _ q (some i)).symm
    | some j =>
      have point := congrArg (fun o => color (o i.1 j.1) i.2 j.2) hi
      rcases i with ⟨i, s⟩
      rcases j with ⟨j, t⟩
      cases s <;> cases t <;> exact point

private theorem conjugated_strip_centralCol {m : Nat} (base : Board (Fin m) (Fin m)) (w t : Nat)
    (q : State m) (i : Coord m) :
    execute ((Conjugated.stripWord base w t).map liftMove) q i none = q i none := by
  simp only [Conjugated.stripWord, Conjugated.stripWordUsing, Conjugated.pass,
    List.map_append, execute_append, conjugated_pass_centralCol]

private theorem conjugated_strip_centralRow {m : Nat} (base : Board (Fin m) (Fin m)) (w t : Nat)
    (q : State m) (j : Coord m) :
    execute ((Conjugated.stripWord base w t).map liftMove) q none j =
      if ∃ c : Fin m, j = some (c, true) then !(q none j) else q none j := by
  rw [Conjugated.stripWord, Conjugated.stripWordUsing]
  simp only [List.map_append, execute_append, Conjugated.pass]
  repeat rw [conjugated_pass_centralRow _ _ _ _ _ (.refl _)]
  by_cases h : ∃ c : Fin m, j = some (c, false) <;> simp [h]

theorem conjugated_cross {m : Nat} (base : Board (Fin m) (Fin m)) (w : Nat)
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
        rw [Conjugated.firstStrips_succ, List.map_append, execute_append, conjugated_strip_centralRow, ih,
          Conjugated.parity_succ]
        by_cases hj : ∃ c : Fin m, j = some (c, true) <;>
          cases Conjugated.parity t <;> simp [hj]
    simpa [Conjugated.solution, Conjugated.parity, Conjugated.stripCount] using h (Conjugated.stripCount m w)
  · have h (t : Nat) :
        execute ((Conjugated.firstStrips base w t).map liftMove) q i none = q i none := by
      induction t with
      | zero => rfl
      | succ t ih => rw [Conjugated.firstStrips_succ, List.map_append, execute_append, conjugated_strip_centralCol, ih]
    exact h _

/-- A conjugated-column implementation with the same action on lifted
words can use the same linear-time cleanup of the central cross. -/
theorem solve_conjugated_using {m : Nat} (w : Nat) (scramble : List (Move m))
    (build : Board (Fin m) (Fin m) → List (Flat.Move (Fin m) (Fin m))) (cost : Nat)
    (hcost : ∀ q, (build q).length ≤ cost)
    (hplay : ∀ base q, execute ((build base).map liftMove) q =
      execute ((Conjugated.solution base w).map liftMove) q) :
    ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
      word.length ≤ 4 * m + 1 + cost := by
  let q := execute scramble (fun _ _ => false)
  let pre := crossPrep q
  let p := execute pre q
  let body := Conjugated.solution (inner p) w
  have hvalid (i j : Fin m) : valid (inner p i j) = true := by
    rw [show p = execute (scramble ++ pre) (fun _ _ => false) from (execute_append _ _ _).symm,
      inner_execute]
    exact Flat.execute_valid _ _ (fun _ _ => rfl) i j
  refine ⟨pre ++ (build (inner p)).map liftMove, ?_, ?_⟩
  · change execute (pre ++ (build (inner p)).map liftMove) q = _
    rw [execute_append, hplay]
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
    exact Nat.add_le_add (crossPrep_spec q).1 (hcost _)

/-- At most 4m+1 extra turns suffice for the central cross of a board of
side 2m+1. -/
theorem flat_odd_conjugated_solve {m w : Nat} (hw : 0 < w) (scramble : List (Move m)) :
    ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
      word.length ≤ 4 * m + 1 + 3 * ((m / w + 2) * (m + w * 2 ^ w)) :=
  solve_conjugated_using w scramble (Conjugated.solution · w) _
    (fun q => Conjugated.solution_length q w hw) (fun _ _ => rfl)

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

/-- Projecting any odd-board solution to its paired rows and columns gives
an even-board solution of at most the same length. -/
theorem flat_odd_asymptotic_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ L : ℕ,
      (∀ scramble : List (Move m), ∃ w : List (Move m), w.length ≤ L ∧
        execute w (execute scramble (fun _ _ => false)) = (fun _ _ => false)) →
      flatCountingConstant - ε ≤ (L : ℝ) * lg (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 := by
  have hc : 0 < flatCountingConstant := by
    unfold flatCountingConstant lg
    exact div_pos (Real.logb_pos (by norm_num) (by norm_num)) (by norm_num)
  let δ := ε / (2 * flatCountingConstant)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have large : ∀ᶠ m : ℕ in atTop, 3 / δ ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [Flat.flat_asymptotic_lower (ε / 2) (by positivity), large,
    eventually_ge_atTop (1 : ℕ)] with m hl hm hm₁
  intro L hsolve
  have evenSolved (scramble : List (Flat.Move (Fin m) (Fin m))) :
      ∃ w : List (Flat.Move (Fin m) (Fin m)), w.length ≤ L ∧
        Flat.execute w (Flat.execute scramble (fun _ _ => solved)) = (fun _ _ => solved) := by
    obtain ⟨word, hlength, hsolution⟩ := hsolve (scramble.map liftMove)
    refine ⟨word.flatMap projectMove, ?_, ?_⟩
    · rw [List.length_flatMap]
      have h := List.sum_le_length_nsmul (word.map fun t => (projectMove t).length) 1 (by
        intro k hk
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hk
        rcases t with ⟨_ | ⟨i, s⟩⟩ | ⟨_ | ⟨i, s⟩⟩ | _ <;> simp [projectMove])
      exact (by simpa [nsmul_eq_mul] using h : _ ≤ word.length).trans hlength
    · have h := congrArg inner hsolution
      rw [inner_execute, execute_lift] at h
      exact h
  let n := 2 * (m : ℝ)
  have hn : 2 ≤ n := by
    have h : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
    dsimp [n]
    linarith
  have logpos : 0 ≤ lg (n + 1) := (Real.logb_pos (by norm_num) (by linarith)).le
  by_cases hpositive : 0 ≤ flatCountingConstant - ε
  · have hnormalized : (flatCountingConstant - ε / 2) * n ^ 2 ≤ (L : ℝ) * lg n :=
      (le_div_iff₀ (by positivity)).mp (hl L evenSolved)
    have hδn : 3 ≤ δ * n := by
      have ht := (div_le_iff₀ hd).mp hm
      dsimp [n]
      nlinarith
    have hsquare : (n + 1) ^ 2 ≤ (1 + δ) * n ^ 2 := by
      have ht := mul_le_mul_of_nonneg_right hδn (show 0 ≤ n by linarith)
      nlinarith
    have hf : (flatCountingConstant - ε) * (1 + δ) ≤ flatCountingConstant - ε / 2 := by
      have he : δ * flatCountingConstant = ε / 2 := by dsimp [δ]; field_simp
      nlinarith only [he, mul_nonneg hd.le hε.le]
    apply (le_div_iff₀ (show 0 < (n + 1) ^ 2 by positivity)).mpr
    calc
      _ ≤ (flatCountingConstant - ε) * ((1 + δ) * n ^ 2) :=
        mul_le_mul_of_nonneg_left hsquare hpositive
      _ ≤ (flatCountingConstant - ε / 2) * n ^ 2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hf (sq_nonneg _)
      _ ≤ (L : ℝ) * lg n := hnormalized
      _ ≤ (L : ℝ) * lg (n + 1) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  · exact (le_of_lt (lt_of_not_ge hpositive)).trans (by positivity)

end Rubik.Flat.Odd

namespace Rubik.Flat.Conjugated

/-- The ratio of the new upper-bound coefficient to the counting lower
bound is less than 1.161. -/
theorem coefficient_ratio_lt : (3 / 4 : ℝ) / flatCountingConstant < 1161 / 1000 := by
  have h := flat_coefficient_ratio_lt
  rw [show (3 / 2 : ℝ) = 2 * (3 / 4) by norm_num, mul_div_assoc] at h
  linarith

end Rubik.Flat.Conjugated
