module

public import Rubik.CorrectedBatch
public import Rubik.StickerCoverage
public import Rubik.Permnet61Bound
import Mathlib.Tactic

/-! The whole-cube upper bound for sufficiently large even side lengths. -/

@[expose] public section

namespace Rubik.Cube

open Network Filter RectangleStage
open scoped Topology

noncomputable def realizeCorrected61 (m : ℕ) (t : {t : StageTemplate // t ∈ physical61Templates}) :
    RectangleStage (centerGrid m faceIndex) :=
  correctedStage m faceIndex t.val.word (wirePermutation t.val.swaps)
    (templateFacts t.val t.property).2.2.2

noncomputable def corrected61Stages (m : ℕ) : List (RectangleStage (centerGrid m faceIndex)) :=
  physical61Templates.attach.map (realizeCorrected61 m)

private theorem corrected61Stages_length (m : ℕ) : (corrected61Stages m).length = 61 := by
  simp [corrected61Stages, physical61Templates_length]

private theorem corrected61Stages_cost (m : ℕ) (s : RectangleStage (centerGrid m faceIndex))
    (hs : s ∈ corrected61Stages m) :
    s.fixed ≤ 30 ∧ s.rowCost ≤ 48 ∧ s.columnCost ≤ 2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
  have h := templateFacts t.val t.property
  have hl : t.val.word.length ≤ 40 :=
    of_decide_eq_true (List.all_eq_true.mp physical61_word_lengths t.val t.property)
  exact ⟨h.1, Nat.add_le_add h.2.1 hl, h.2.2.1.le⟩

private theorem selectCorrected_eq {m : ℕ} (mask : ℕ → Bool) (q : Option (Fin 24 → Color)) :
    executeSelected (corrected61Stages m) mask q = executeSelected (physical61Stages m) mask q := by
  unfold corrected61Stages physical61Stages
  generalize physical61Templates.attach = templates
  induction templates generalizing mask q with
  | nil => rfl
  | cons t templates ih =>
    simp only [List.map_cons, executeSelected, ih]
    rfl

private theorem eval_flatMap_one {A M G : Type*} [Monoid G] (f : M → G)
    (words : A → List M) (indices : List A) (h : ∀ i ∈ indices, eval f (words i) = 1) :
    eval f (indices.flatMap words) = 1 := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    rw [List.flatMap_cons, eval_append, h i (by simp),
      ih (fun j hj => h j (by simp [hj])), one_mul]

private theorem plan_preserves {m : ℕ} (i : Fin m)
    (stages : List (RectangleStage (centerGrid m faceIndex))) (w : ℕ)
    (masks : ℕ → Fin m → Fin m → Bool)
    (h : ∀ s ∈ stages, ∀ rows cols, eval (projectMove i.succ) (s.word rows cols) = 1) :
    eval (projectMove i.succ) (plan w stages masks) = 1 := by
  induction stages generalizing masks with
  | nil => rfl
  | cons s tail ih =>
    rw [plan, eval_append, ih _ (fun t ht => h t (by simp [ht])), one_mul]
    apply eval_flatMap_one
    intro j _
    apply eval_flatMap_one
    intro rows _
    exact h s (by simp) _ _

private theorem correctedPlan_fixes {m : ℕ} (i : Fin m) (w : ℕ)
    (masks : ℕ → Fin m → Fin m → Bool) (p : Sticker m)
    (hp : OneDepth i.succ p) :
    eval permutation (plan w (corrected61Stages m) masks) p = p := by
  obtain ⟨r, rfl⟩ := liftOne_surjective_on i.succ p hp
  rw [← liftOne_projectWord (Fin.succ_ne_zero i), plan_preserves, Equiv.Perm.one_apply]
  intro stage hs rows cols
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
  exact eval_projectCorrectedBatch i rows cols t.val.word
    (List.all_eq_true.mp physical61_quiet_check t.val t.property)

private theorem linear_negligible (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, c * x ≤ ε * (2 * (x : ℝ)) ^ 2 / lg (2 * (x : ℝ)) := by
  have hscale : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num)).2 tendsto_id
  have hlog : Tendsto (fun x : ℝ => lg (2 * x) / (2 * x)) atTop (𝓝 0) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp hscale
  have hz : Tendsto (fun x : ℝ => (c / 2) * (lg (2 * x) / (2 * x))) atTop (𝓝 0) := by
    simpa using hlog.const_mul (c / 2)
  have huv := (tendsto_order.mp hz).2 ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually huv,
    eventually_ge_atTop (1 : ℕ)] with x hx hx'
  have hpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxge : 1 ≤ (x : ℝ) := by exact_mod_cast hx'
  have hl : 0 < lg (2 * (x : ℝ)) := Real.logb_pos (by norm_num) (by linarith)
  change (c / 2) * (lg (2 * (x : ℝ)) / (2 * (x : ℝ))) < ε at hx
  have he := (div_lt_iff₀ (show 0 < 2 * (x : ℝ) by positivity)).mp
    (show (c / 2 * lg (2 * (x : ℝ))) / (2 * (x : ℝ)) < ε by rw [mul_div_assoc]; exact hx)
  apply (le_div_iff₀ hl).2
  have hmul := mul_le_mul_of_nonneg_right he.le (show 0 ≤ 2 * (x : ℝ) by positivity)
  nlinarith only [hmul]


/-- Every reachable even cube of sufficiently large side length admits
a solution in at most `(30.5 + ε) * n^2 / lg n` slice turns. -/
theorem even_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (61 / 2 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (stageBudget_eventually 61 30 48 2 (ε / 2) (by linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (linear_negligible exceptionalConstant (ε / 2) (by linarith))
  refine eventually_atTop.mpr ⟨max 1 (max N K), ?_⟩
  intro m hm scramble
  have hm' : 0 < m := by omega
  let w := stripWidth ((m + 1 : ℕ) : ℝ)
  obtain ⟨hw, hbudget⟩ := hN (m + 1) (by omega)
  obtain ⟨pre, hpre, hpreSolve⟩ := exceptional_preprocess scramble
  let q := execute (scramble ++ pre) solved
  have hpreEq : q = execute pre (execute scramble solved) :=
    (centerGrid m faceIndex).execute_append scramble pre solved
  let target := (centerGrid m faceIndex).cell solved
  have hmask (i j : Fin m) : ∃ masks, executeSelected (corrected61Stages m) masks
      ((centerGrid m faceIndex).cell q i j) = target i j := by
    obtain ⟨mask, hs⟩ := stages_select m (scramble ++ pre) i j
    refine ⟨mask, ?_⟩
    rw [selectCorrected_eq]
    exact hs
  classical
  let masks := fun t i j => (hmask i j).choose t
  let main := plan w (corrected61Stages m) masks
  refine ⟨pre ++ main, ?_, ?_⟩
  · change execute (pre ++ main) (execute scramble solved) = solved
    have hcat : execute (pre ++ main) (execute scramble solved) =
        execute main (execute pre (execute scramble solved)) :=
      (centerGrid m faceIndex).execute_append pre main (execute scramble solved)
    rw [hcat, ← hpreEq]
    funext p
    rcases sticker_covered hm' p with ⟨i, hi⟩ | ⟨i, j, k, hij, rfl⟩
    · have hf : eval permutation main p = p := correctedPlan_fixes i w masks p hi
      have hb : (eval permutation main).symm p = p := (Equiv.symm_apply_eq _).mpr hf.symm
      change q ((eval permutation main).symm p) = solved p
      rw [hb, hpreEq]
      exact hpreSolve i p hi
    · have heq :
          (centerGrid m faceIndex).cell (execute main q) i j = target i j := by
        change (centerGrid m faceIndex).cell ((centerGrid m faceIndex).execute main q) i j = _
        rw [execute_plan]
        exact (hmask i j).choose_spec
      simp only [centerGrid, target, hij, ite_false, Option.some.injEq] at heq
      exact faceIndex_injective (congrFun heq k)
  · have hmain : main.length ≤ 61 * (((m + 1) / w + 1) *
        (2 * (m + 1) + (30 + 48 * w) * 2 ^ w)) := by
      refine (plan_length_le _ w hw masks 30 48 2 (corrected61Stages_cost m)).trans ?_
      rw [corrected61Stages_length]
      gcongr <;> omega
    have hbnd : (main.length : ℝ) ≤ (61 / 2 + ε / 2) *
        (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
      have hcast : (main.length : ℝ) ≤
          ((61 * (((m + 1) / w + 1) * (2 * (m + 1) + (30 + 48 * w) * 2 ^ w)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hmain
      refine hcast.trans ?_
      norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hbudget
      have he : w = stripWidth ((m : ℝ) + 1) := by simp [w]
      rw [he]
      exact hbudget
    have hpBound : (pre.length : ℝ) ≤ (ε / 2) *
        (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
      calc
        _ ≤ ((exceptionalConstant * (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hpre
        _ ≤ _ := by simpa using hK (m + 1) (by omega)
    rw [List.length_append, Nat.cast_add]
    refine (add_le_add hpBound hbnd).trans_eq ?_
    ring

end Rubik.Cube
