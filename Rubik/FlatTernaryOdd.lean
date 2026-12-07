module

public import Rubik.FlatTernaryAsymptotics
public import Rubik.FlatSparseOdd
import all Rubik.FlatSparseOdd
import all Rubik.FlatConjugatedOdd
import all Rubik.FlatOdd
import Mathlib.Tactic

/-! The middle cross sees the net turns of the three passes and the
intermediate row word. Compensate for these before solving the interior. -/

@[expose] public section

namespace Rubik.Flat.Odd

open Finset RectangleStage

private theorem ternary_group_centralCol {m : ℕ} {rows : Finset (Fin m)}
    (pat : Ternary.Pattern rows) (cols : Finset (Fin m)) (q : State m) (i : Coord m) :
    execute ((Ternary.groupWord pat cols).map liftMove) q i none = q i none := by
  by_cases h : ∃ r ∈ Ternary.rowsOf pat 1, i = some (r, false) <;>
    simp [Ternary.groupWord, lift_rowWord, conjugated_group_centralCol, h]

private theorem ternary_group_centralRow {m : ℕ} {rows : Finset (Fin m)}
    (pat : Ternary.Pattern rows) (cols : Finset (Fin m)) (q : State m) (j : Coord m) :
    execute ((Ternary.groupWord pat cols).map liftMove) q none j =
      if ∃ c ∈ cols, j = some (c, false) then !(q none j) else q none j := by
  simp [Ternary.groupWord, lift_rowWord, conjugated_group_centralRow]

private theorem ternary_pass_centralRow {m : ℕ} (hit : Fin m → Fin m → Fin 3)
    (rows : Finset (Fin m)) (q : State m) (j : Coord m) :
    execute ((Ternary.presentPass hit rows).map liftMove) q none j =
      if ∃ c : Fin m, j = some (c, false) then !(q none j) else q none j := by
  let G : Grid (Move m) (State m) Bool Unit (Coord m) :=
    ⟨execute, fun _ => rfl, execute_append, fun state _ c => state none c⟩
  let keys := (univ.image (Ternary.columnPattern hit rows)).toList
  let hits (r : Ternary.Pattern rows) :=
    decide (∃ c ∈ Ternary.colsOf hit r, j = some (c, false))
  have he : keys.any hits = true ↔ ∃ c : Fin m, j = some (c, false) := by
    simp only [List.any_eq_true, hits, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, c, _, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, mem_toList.mpr (mem_image_of_mem _ (mem_univ _)), c,
        mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  have hu (r : Ternary.Pattern rows) (_ : r ∈ keys) (r' : Ternary.Pattern rows)
      (_ : r' ∈ keys) (hr : hits r = true) (hr' : hits r' = true) : r = r' := by
    obtain ⟨c, hc, hc'⟩ := of_decide_eq_true hr
    obtain ⟨d, hd, hd'⟩ := of_decide_eq_true hr'
    have h : c = d := congrArg Prod.fst (Option.some.inj (hc'.symm.trans hd'))
    subst d
    exact (mem_filter.mp hc).2.symm.trans (mem_filter.mp hd).2
  have hh := execute_unique (grid := G) keys
    (fun r => (Ternary.groupWord r (Ternary.colsOf hit r)).map liftMove) hits (! ·) () j
    (by
      intro r _ state
      simpa only [G, hits, decide_eq_true_eq] using ternary_group_centralRow r (Ternary.colsOf hit r) state j)
    (nodup_toList _) hu q
  simpa only [Ternary.presentPass, List.map_flatMap, G, he, keys] using hh

private theorem ternary_phase_centralCol {m : ℕ} (hit : Fin m → Fin m → Fin 3) (w : ℕ)
    (q : State m) (i : Coord m) :
    execute ((Ternary.phase hit w).map liftMove) q i none = q i none := by
  simp only [Ternary.phase, Ternary.passPrefix, Ternary.presentPass, List.map_flatMap]
  apply run_grouped_fixes
  intro _ _ _
  apply run_grouped_fixes
  intro _ _ _
  apply ternary_group_centralCol

private theorem ternary_phase_centralRow {m : ℕ} (hit : Fin m → Fin m → Fin 3) (w : ℕ)
    (q : State m) (j : Coord m) :
    execute ((Ternary.phase hit w).map liftMove) q none j =
      if ∃ c : Fin m, j = some (c, false) then !(q none j) else q none j := by
  let E : Prop := ∃ c : Fin m, j = some (c, false)
  have h (n : ℕ) : execute ((Ternary.passPrefix hit w n).map liftMove) q none j =
      if Conjugated.parity n = true ∧ E then !(q none j) else q none j := by
    induction n with
    | zero => simp [Ternary.passPrefix, Conjugated.parity, execute]
    | succ n ih =>
      rw [Ternary.passPrefix_succ, List.map_append, execute_append, ternary_pass_centralRow,
        ih, Conjugated.parity_succ]
      by_cases h : E
      · have h' : ∃ c : Fin m, j = some (c, false) := h
        cases Conjugated.parity n <;> simp [h, h']
      · have h' : ¬ ∃ c : Fin m, j = some (c, false) := h
        cases Conjugated.parity n <;> simp [h, h']
  simpa only [Ternary.phase, Sparse.parity_oddStripCount, true_and] using h (Sparse.oddStripCount m w)

noncomputable def ternaryShift {m : ℕ} (u : ℕ) : Sparse.Word m :=
  rowWord false (Ternary.oddRows m u) ++ colWord true univ

private theorem ternary_cross {m : ℕ} (u : ℕ) (first : Fin m → Fin m → Fin 3)
    (tail : ℕ → Fin m → Fin m → Bool)
    (pick : Fin m → Fin 12) (q : State m) (i j : Coord m) (h : i = none ∨ j = none) :
    execute ((Sparse.prepare pick ++ (Ternary.phase first (Ternary.wide u) ++
      Sparse.phase false (tail 0) (Ternary.dense u) ++ rowWord false (Ternary.oddRows m u) ++
      Sparse.phase true (tail 1) (Ternary.dense u))).map liftMove)
      (execute ((ternaryShift u).map liftMove) q) i j = q i j := by
  rcases h with rfl | rfl
  · have hprep (q' : State m) : execute ((Sparse.prepare pick).map liftMove) q' none j = q' none j :=
      prepared_cross pick q' none j (Or.inl rfl)
    simp only [List.map_append, execute_append, phase_centralRow,
      ternary_phase_centralRow, lift_rowWord, hprep]
    simp only [ternaryShift, List.map_append, execute_append, lift_colWord, lift_rowWord, reflect_none,
      mem_univ, true_and]
    by_cases h₀ : ∃ c : Fin m, j = some (c, false) <;>
      by_cases h₁ : ∃ c : Fin m, j = some (c, true) <;> simp [h₀, h₁]
  · have hprep (q' : State m) : execute ((Sparse.prepare pick).map liftMove) q' i none = q' i none :=
      prepared_cross pick q' i none (Or.inr rfl)
    by_cases hi : ∃ r ∈ Ternary.oddRows m u, i = some (r, false) <;>
      simp [ternaryShift, ternary_phase_centralCol, phase_centralCol,
        hprep, lift_rowWord, lift_colWord, hi]

/-- Interior input after fixing the central cross and compensating for the passes. -/
noncomputable def ternaryInput {m : ℕ} (q : State m) (u : ℕ) : Board (Fin m) (Fin m) :=
  inner (execute ((ternaryShift u).map liftMove) (execute (crossPrep q) q))

theorem ternaryInput_valid {m : ℕ} (scramble : List (Move m)) (u : ℕ) :
    ∀ i j, valid (ternaryInput (execute scramble (fun _ _ => false)) u i j) = true := by
  let q := execute scramble (fun _ _ => false)
  let pre := scramble ++ crossPrep q ++ (ternaryShift u).map liftMove
  intro i j
  have h : ternaryInput q u = inner (execute pre (fun _ _ => false)) := by
    simp [ternaryInput, pre, q]
  rw [show execute scramble (fun _ _ => false) = q from rfl, h, inner_execute]
  exact Flat.execute_valid _ (fun _ _ => solved) (fun _ _ => rfl) i j

/-- Add the central-cross prefix and lift an even-board move word to the odd board. -/
noncomputable def ternaryLift {m : ℕ} (q : State m) (u : ℕ) (body : Sparse.Word m) : List (Move m) :=
  crossPrep q ++ (ternaryShift u).map liftMove ++ body.map liftMove

theorem ternaryLift_length_le {m : ℕ} (q : State m) (u : ℕ) (body : Sparse.Word m) :
    (ternaryLift q u body).length ≤ 6 * m + 1 + body.length := by
  have hpr := (crossPrep_spec q).1
  have hr := Ternary.mid_length_le m u
  have hcols : (colWord (I := Fin m) true (univ : Finset (Fin m))).length = m := by
    simp [colWord]
  simp only [ternaryLift, ternaryShift, List.length_append, List.length_map, hcols]
  omega

theorem execute_ternaryLift {m : ℕ} (q : State m) (u : ℕ) (pick : Fin m → Fin 12)
    (first : Fin m → Fin m → Fin 3) (tail : ℕ → Fin m → Fin m → Bool) :
    let body := Sparse.prepare pick ++ (Ternary.phase first (Ternary.wide u) ++
      Sparse.phase false (tail 0) (Ternary.dense u) ++ rowWord false (Ternary.oddRows m u) ++
      Sparse.phase true (tail 1) (Ternary.dense u))
    Flat.execute body (ternaryInput q u) = (fun _ _ => solved) →
      execute (ternaryLift q u body) q = (fun _ _ => false) := by
  intro body hs
  rw [ternaryLift, execute_append, execute_append]
  funext i j
  by_cases h : i = none ∨ j = none
  · exact (ternary_cross u first tail pick (execute (crossPrep q) q) i j h).trans
      ((crossPrep_spec q).2 i j h)
  · cases i with
    | none => exact (h (Or.inl rfl)).elim
    | some i =>
      cases j with
      | none => exact (h (Or.inr rfl)).elim
      | some j =>
        have he : inner (execute (body.map liftMove)
            (execute ((ternaryShift u).map liftMove) (execute (crossPrep q) q))) =
            fun _ _ => solved := by
          rw [execute_lift]
          exact hs
        have point := congrArg (fun o => color (o i.1 j.1) i.2 j.2) he
        rcases i with ⟨i, a⟩
        rcases j with ⟨j, b⟩
        cases a <;> cases b <;> exact point

open Filter
open scoped Topology

theorem flat_odd_ternary_solve {m u : ℕ} (hu : 6 ≤ u) (scramble : List (Move m)) :
    ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
      (word.length : ℝ) ≤ 6 * (m : ℝ) + 1 + Ternary.budget m u := by
  let q := execute scramble (fun _ _ => false)
  let input := ternaryInput q u
  obtain ⟨pick, hs, hc⟩ := Ternary.solve_with_preparation hu input (ternaryInput_valid scramble u)
  let base := Flat.execute (Sparse.prepare pick) input
  let body := Sparse.prepare pick ++ Ternary.route base u
  refine ⟨ternaryLift q u body,
    execute_ternaryLift q u pick (Ternary.firstHit base u) (Ternary.tailHit base u) hs, ?_⟩
  have hl : ((ternaryLift q u body).length : ℝ) ≤ 6 * (m : ℝ) + 1 + body.length := by
    exact_mod_cast ternaryLift_length_le q u body
  change (body.length : ℝ) ≤ Ternary.budget m u at hc
  linarith only [hl, hc]

/-- The ternary pass gives the same improved coefficient for odd flat cubes. -/
theorem flat_odd_ternary_asymptotic_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
        (word.length : ℝ) ≤ (Ternary.coefficient + ε) *
          (2 * (m : ℝ) + 1) ^ 2 / lg (2 * (m : ℝ) + 1) := by
  let c : ℝ := Ternary.coefficient + ε / 2
  have hc : 0 < c := by unfold c; unfold Ternary.coefficient; positivity
  let δ := (ε / 2) / c
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [Ternary.budget_eventually (ε / 2) (by positivity), shift_side δ hδ,
    eventually_ge_atTop (1 : ℕ)] with m hm hshift hm₁
  intro scramble
  obtain ⟨word, hs, hl⟩ := flat_odd_ternary_solve hm.1 scramble
  refine ⟨word, hs, ?_⟩
  let n := 2 * (m : ℝ)
  have hwidth : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hfactor : c * (1 + δ) = Ternary.coefficient + ε := by unfold δ; field_simp; unfold c; ring
  calc
    _ ≤ Ternary.budget m (Cube.Slotnet61.widthUnitFor 1000 m) + 7 * (m : ℝ) := by
      linarith only [hl, hwidth]
    _ ≤ c * n ^ 2 / lg n := hm.2
    _ ≤ c * ((1 + δ) * (n + 1) ^ 2 / lg (n + 1)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hshift hc.le
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hfactor]

end Rubik.Flat.Odd
