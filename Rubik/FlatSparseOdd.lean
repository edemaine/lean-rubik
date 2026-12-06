module

public import Rubik.FlatSparseAsymptotics
public import Rubik.FlatConjugatedOdd
import all Rubik.FlatOdd
import all Rubik.FlatConjugatedOdd
import Mathlib.Tactic

/-! Lift the wider-strip solver to odd boards by preparing the middle
cross for the net column turns of the three passes. -/

@[expose] public section

namespace Rubik.Flat.Odd

open Finset RectangleStage
open Sparse (presentPass passPrefix passPrefix_succ phase parity_oddStripCount)

private theorem prepared_cross {m : ℕ} (pick : Fin m → Fin 12) (q : State m)
    (i j : Coord m) (h : i = none ∨ j = none) :
    execute ((Sparse.prepare pick).map liftMove) q i j = q i j := by
  simp only [Sparse.prepare, Sparse.recipeWord, List.map_flatMap]
  apply run_grouped_fixes
  intro _ _ _
  apply run_grouped_fixes
  intro s _ q'
  exact rectangle_preserves_cross s _ _ q' _ _ h

private theorem phase_centralCol {m : ℕ} (b : Bool) (hit : Fin m → Fin m → Bool) (w : ℕ)
    (q : State m) (i : Coord m) :
    execute ((phase b hit w).map liftMove) q i none = q i none := by
  simp only [phase, passPrefix, List.map_flatMap]
  apply run_grouped_fixes
  intro _ _ _
  unfold presentPass
  apply conjugated_pass_centralCol

private theorem phase_centralRow {m : ℕ} (b : Bool) (hit : Fin m → Fin m → Bool) (w : ℕ)
    (q : State m) (j : Coord m) :
    execute ((phase b hit w).map liftMove) q none j =
      if ∃ c : Fin m, j = some (c, b) then !(q none j) else q none j := by
  let E : Prop := ∃ c : Fin m, j = some (c, b)
  have hpass (t : ℕ) (p : State m) :
      execute ((presentPass b hit (stripRows m w t)).map liftMove) p none j =
        if E then !(p none j) else p none j := by
    unfold presentPass
    exact conjugated_pass_centralRow_of_covers false b hit _ _
      (nodup_toList _) (fun c => mem_toList.mpr (mem_image_of_mem _ (mem_univ c))) p j
  have h (n : ℕ) : execute ((passPrefix b hit w n).map liftMove) q none j =
      if Conjugated.parity n = true ∧ E then !(q none j) else q none j := by
    induction n with
    | zero => simp [passPrefix, Conjugated.parity, execute]
    | succ n ih =>
      rw [passPrefix_succ, List.map_append, execute_append, hpass, ih, Conjugated.parity_succ]
      by_cases he : E <;> cases Conjugated.parity n <;> simp [he]
  simpa only [phase, parity_oddStripCount, true_and] using h (Sparse.oddStripCount m w)

private noncomputable def crossShift {m : ℕ} : Sparse.Word m := colWord true univ

private theorem phase_shift_cross {m : ℕ} (h₀ h₁ h₂ : Fin m → Fin m → Bool) (w d : ℕ)
    (q : State m) (i j : Coord m) (h : i = none ∨ j = none) :
    execute ((phase false h₀ w ++ phase false h₁ w ++ phase true h₂ d).map liftMove)
      (execute (crossShift.map liftMove) q) i j = q i j := by
  rcases h with rfl | rfl
  · simp only [List.map_append, execute_append, phase_centralRow]
    have he := lift_colWord true (univ : Finset (Fin m)) q none j
    simp only [crossShift, he, mem_univ, true_and, reflect_none]
    by_cases h₀ : ∃ c : Fin m, j = some (c, false) <;>
      by_cases h₁ : ∃ c : Fin m, j = some (c, true) <;> simp [h₀, h₁]
  · simp [phase_centralCol, crossShift, lift_colWord]

/-- A solver in three column phases lifts to the odd board by allowing
5m+1 extra turns for the middle cross. -/
theorem solve_prepared_phases {m : ℕ} (scramble : List (Move m)) (w d : ℕ) (cost : ℝ)
    (masks : Fin 3 → Board (Fin m) (Fin m) → Fin m → Fin m → Bool)
    (hsolve : ∀ q, (∀ i j, valid (q i j) = true) → ∃ a : Fin m → Fin 12,
      let base := Flat.execute (Sparse.prepare a) q
      let word := Sparse.prepare a ++
        (phase false (masks 0 base) w ++ phase false (masks 1 base) w ++ phase true (masks 2 base) d)
      Flat.execute word q = (fun _ _ => solved) ∧ (word.length : ℝ) ≤ cost) :
    ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
      (word.length : ℝ) ≤ 5 * (m : ℝ) + 1 + cost := by
  let q := execute scramble (fun _ _ => false)
  let pr := crossPrep q
  let shifted := execute (crossShift.map liftMove) (execute pr q)
  have hvalid (i j : Fin m) : valid (inner shifted i j) = true := by
    have h : shifted = execute (scramble ++ pr ++ crossShift.map liftMove) (fun _ _ => false) := by
      simp [q, shifted]
    rw [h, inner_execute]
    exact Flat.execute_valid _ (fun _ _ => solved) (fun _ _ => rfl) i j
  obtain ⟨pick, hs, hc⟩ := hsolve (inner shifted) hvalid
  let prep := Sparse.prepare pick
  let base := Flat.execute prep (inner shifted)
  let body := phase false (masks 0 base) w ++ phase false (masks 1 base) w ++ phase true (masks 2 base) d
  refine ⟨pr ++ crossShift.map liftMove ++ (prep ++ body).map liftMove, ?_, ?_⟩
  · change execute _ q = _
    rw [execute_append, execute_append]
    change execute ((prep ++ body).map liftMove) shifted = _
    funext i j
    by_cases h : i = none ∨ j = none
    · rw [List.map_append, execute_append]
      have hex := phase_shift_cross (masks 0 base) (masks 1 base) (masks 2 base) w d
        (execute pr q) i j h
      rw [← (crossPrep_spec q).2 i j h, ← hex]
      rcases h with rfl | rfl
      · have hprep : execute (prep.map liftMove) shifted none j = shifted none j :=
          prepared_cross pick shifted none j (Or.inl rfl)
        simp only [body, phase_centralRow, List.map_append, execute_append, hprep, shifted]
      · have hprep : execute (prep.map liftMove) shifted i none = shifted i none :=
          prepared_cross pick shifted i none (Or.inr rfl)
        simp only [body, phase_centralCol, List.map_append, execute_append, hprep, shifted]
    · cases i with
      | none => exact (h (Or.inl rfl)).elim
      | some i =>
        cases j with
        | none => exact (h (Or.inr rfl)).elim
        | some j =>
          have he : inner (execute ((prep ++ body).map liftMove) shifted) = fun _ _ => solved := by
            rw [execute_lift]
            exact hs
          have point := congrArg (fun o => color (o i.1 j.1) i.2 j.2) he
          rcases i with ⟨i, a⟩
          rcases j with ⟨j, b⟩
          cases a <;> cases b <;> exact point
  · have hpr : (pr.length : ℝ) ≤ 4 * (m : ℝ) + 1 := by exact_mod_cast (crossPrep_spec q).1
    have hshift : (crossShift (m := m)).length = m := by simp [crossShift, colWord]
    simp only [List.length_append, List.length_map, Nat.cast_add, hshift]
    change ((prep ++ body).length : ℝ) ≤ cost at hc
    simp only [List.length_append, Nat.cast_add] at hc
    linarith only [hpr, hc]

theorem flat_odd_sparse_solve {m u : ℕ} (hu : 0 < u) (scramble : List (Move m)) :
    ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
      (word.length : ℝ) ≤ 5 * (m : ℝ) + 1 + Sparse.budget m u :=
  solve_prepared_phases scramble (Sparse.wide u) (Sparse.dense u) (Sparse.budget m u)
    (fun s q => Sparse.hit q (Sparse.wide u) (Sparse.dense u) s)
    (Sparse.solve_with_preparation hu)

open Filter
open scoped Topology

/-- The wider-strip construction has the same leading coefficient on odd boards. -/
theorem flat_odd_sparse_asymptotic_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
        (word.length : ℝ) ≤ (Sparse.coefficient + ε) *
          (2 * (m : ℝ) + 1) ^ 2 / lg (2 * (m : ℝ) + 1) := by
  let c : ℝ := Sparse.coefficient + ε / 2
  have hc : 0 < c := by unfold c Sparse.coefficient Sparse.coefficientFor; positivity
  let δ := (ε / 2) / c
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [Sparse.budget_eventually (ε / 2) (by positivity), shift_side δ hδ,
    eventually_ge_atTop (1 : ℕ)] with m hm hshift hm₁
  intro scramble
  obtain ⟨word, hs, hl⟩ := flat_odd_sparse_solve hm.1 scramble
  refine ⟨word, hs, ?_⟩
  let n := 2 * (m : ℝ)
  have hwidth : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hfactor : c * (1 + δ) = Sparse.coefficient + ε := by unfold δ; field_simp; unfold c; ring
  calc
    _ ≤ Sparse.budget m (Cube.Slotnet61.widthUnitFor 1000 m) + 6 * (m : ℝ) := by
      linarith only [hl, hwidth]
    _ ≤ c * n ^ 2 / lg n := hm.2
    _ ≤ c * ((1 + δ) * (n + 1) ^ 2 / lg (n + 1)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hshift hc.le
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hfactor]

end Rubik.Flat.Odd
