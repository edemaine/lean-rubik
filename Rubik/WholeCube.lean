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

/-- A selective schedule and certificates for its geometry, costs, and universality. -/
structure CertifiedSchedule where
  templates : List StageTemplate
  geometry : templates.all StageTemplate.check = true
  quiet : templates.all (fun t => checkQuiet t.word) = true
  lengths : templates.all (fun t => t.word.length ≤ 40) = true
  sorts : ∀ q, Reorders orbitTarget q →
    CanSolve (colorNetwork (templates.map StageTemplate.swaps)) orbitTarget q

def certified61 : CertifiedSchedule where
  templates := physical61Templates
  geometry := physical61Templates_check
  quiet := physical61_quiet_check
  lengths := physical61_word_lengths
  sorts q hq := by rw [physical61Swaps_eq]; exact physical61_sorts q hq

namespace CertifiedSchedule

def realize (net : CertifiedSchedule) (m : ℕ)
    (t : {t : StageTemplate // t ∈ net.templates}) : RectangleStage (centerGrid m faceIndex) :=
  correctedStage m faceIndex t.val.word (wirePermutation t.val.swaps)
    (t.val.facts (List.all_eq_true.mp net.geometry t.val t.property)).2.2.2

def stages (net : CertifiedSchedule) (m : ℕ) : List (RectangleStage (centerGrid m faceIndex)) :=
  net.templates.attach.map (net.realize m)

@[simp] theorem stages_length (net : CertifiedSchedule) (m : ℕ) :
    (net.stages m).length = net.templates.length := by simp [stages]

theorem stages_cost (net : CertifiedSchedule) (m : ℕ) (s : RectangleStage (centerGrid m faceIndex))
    (hs : s ∈ net.stages m) :
    s.fixed ≤ 30 ∧ s.rowCost ≤ 48 ∧ s.columnCost ≤ 2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
  have h := t.val.facts (List.all_eq_true.mp net.geometry t.val t.property)
  have hl : t.val.word.length ≤ 40 :=
    of_decide_eq_true (List.all_eq_true.mp net.lengths t.val t.property)
  exact ⟨h.1, Nat.add_le_add h.2.1 hl, h.2.2.1.le⟩

theorem realize_action (net : CertifiedSchedule) (m : ℕ)
    (t : {t : StageTemplate // t ∈ net.templates}) :
    (net.realize m t).action = Option.map (fun q => eval (colorSwap (C := Color)) t.val.swaps q) := by
  change Option.map (permute (wirePermutation t.val.swaps)) = _
  congr 1
  funext q
  exact (colorSwap_word t.val.swaps q).symm

theorem select (net : CertifiedSchedule) (m : ℕ) (scramble : List (Move m)) (i j : Fin m) :
    ∃ mask : ℕ → Bool, executeSelected (net.stages m) mask
      ((centerGrid m faceIndex).cell (execute scramble solved) i j) =
      (centerGrid m faceIndex).cell solved i j := by
  by_cases h : i = j
  · refine ⟨fun _ => false, ?_⟩
    simp only [centerGrid, h, ite_true]
    generalize net.stages m = l
    induction l with
    | nil => rfl
    | cons s l ih => simpa [executeSelected] using ih
  · obtain ⟨p, hp⟩ := orbitColor_reordered i.succ j.succ scramble
    let q := faceIndex ∘ orbitColor i.succ j.succ (execute scramble solved)
    have hq : Reorders orbitTarget q := by
      refine ⟨p, ?_⟩
      dsimp [q]
      rw [hp, ← labeled_solved_orbit i.succ j.succ]
      rfl
    have hroute := net.sorts q hq
    have hmap : colorNetwork (C := Color) (net.templates.map StageTemplate.swaps) =
        net.templates.attach.map (fun t => eval colorSwap t.val.swaps) := by
      simp [colorNetwork, List.map_map, Function.comp_def]
    rw [hmap] at hroute
    obtain ⟨sub, hsub, hresult⟩ := hroute
    obtain ⟨selected, hselected, rfl⟩ := List.sublist_map_iff.mp hsub
    obtain ⟨mask, hm⟩ := select_of_sublist (net.realize m) (fun t => eval colorSwap t.val.swaps)
      (net.realize_action m) hselected q
    refine ⟨mask, ?_⟩
    simp only [centerGrid, h, ite_false, labeled_solved_orbit]
    exact hm.trans (congrArg some hresult)

end CertifiedSchedule

private theorem eval_flatMap_one {A M G : Type*} [Monoid G] (f : M → G)
    (words : A → List M) (indices : List A) (h : ∀ i ∈ indices, eval f (words i) = 1) :
    eval f (indices.flatMap words) = 1 := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    rw [List.flatMap_cons, eval_append, h i (by simp),
      ih (fun j hj => h j (by simp [hj])), one_mul]

private theorem planUsing_preserves {m : ℕ} (i : Fin m)
    (patterns : Finset (Fin m) → List (Finset (Fin m)))
    (stages : List (RectangleStage (centerGrid m faceIndex))) (w : ℕ)
    (masks : ℕ → Fin m → Fin m → Bool)
    (h : ∀ s ∈ stages, ∀ rows cols, eval (projectMove i.succ) (s.word rows cols) = 1) :
    eval (projectMove i.succ) (planUsing w patterns stages masks) = 1 := by
  induction stages generalizing masks with
  | nil => rfl
  | cons s tail ih =>
    rw [planUsing, eval_append, ih _ (fun t ht => h t (by simp [ht])), one_mul]
    apply eval_flatMap_one
    intro j _
    apply eval_flatMap_one
    intro rows _
    exact h s (by simp) _ _

theorem correctedPlanUsing_fixes (net : CertifiedSchedule) {m : ℕ} (i : Fin m) (w : ℕ)
    (patterns : Finset (Fin m) → List (Finset (Fin m)))
    (masks : ℕ → Fin m → Fin m → Bool) (p : Sticker m)
    (hp : OneDepth i.succ p) :
    eval permutation (planUsing w patterns (net.stages m) masks) p = p := by
  obtain ⟨r, rfl⟩ := liftOne_surjective_on i.succ p hp
  rw [← liftOne_projectWord (Fin.succ_ne_zero i), planUsing_preserves, Equiv.Perm.one_apply]
  intro stage hs rows cols
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
  exact eval_projectCorrectedBatch i rows cols t.val.word
    (List.all_eq_true.mp net.quiet t.val t.property)

theorem correctedPlan_fixes (net : CertifiedSchedule) {m : ℕ} (i : Fin m) (w : ℕ)
    (masks : ℕ → Fin m → Fin m → Bool) (p : Sticker m) (hp : OneDepth i.succ p) :
    eval permutation (plan w (net.stages m) masks) p = p :=
  correctedPlanUsing_fixes net i w _ masks p hp

theorem linear_negligible (c ε : ℝ) (hε : 0 < ε) :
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
a solution using the given certified schedule and its corresponding leading constant. -/
theorem CertifiedSchedule.upper (net : CertifiedSchedule) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ ((net.templates.length : ℝ) / 2 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (stageBudget_eventually net.templates.length 30 48 2 (ε / 2) (by linarith))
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
  have hmask (i j : Fin m) : ∃ masks, executeSelected (net.stages m) masks
      ((centerGrid m faceIndex).cell q i j) = target i j := by
    exact net.select m (scramble ++ pre) i j
  classical
  let masks := fun t i j => (hmask i j).choose t
  let main := plan w (net.stages m) masks
  refine ⟨pre ++ main, ?_, ?_⟩
  · change execute (pre ++ main) (execute scramble solved) = solved
    have hcat : execute (pre ++ main) (execute scramble solved) =
        execute main (execute pre (execute scramble solved)) :=
      (centerGrid m faceIndex).execute_append pre main (execute scramble solved)
    rw [hcat, ← hpreEq]
    funext p
    rcases sticker_covered hm' p with ⟨i, hi⟩ | ⟨i, j, k, hij, rfl⟩
    · have hf : eval permutation main p = p := correctedPlan_fixes net i w masks p hi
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
  · have hmain : main.length ≤ net.templates.length * (((m + 1) / w + 1) *
        (2 * (m + 1) + (30 + 48 * w) * 2 ^ w)) := by
      refine (plan_length_le _ w hw masks 30 48 2 (net.stages_cost m)).trans ?_
      rw [net.stages_length]
      gcongr <;> omega
    have hbnd : (main.length : ℝ) ≤ ((net.templates.length : ℝ) / 2 + ε / 2) *
        (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
      have hcast : (main.length : ℝ) ≤
          ((net.templates.length * (((m + 1) / w + 1) * (2 * (m + 1) + (30 + 48 * w) * 2 ^ w)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hmain
      refine hcast.trans ?_
      norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hbudget
      have he : w = stripWidth ((m : ℝ) + 1) := by simp [w]
      rw [he]
      convert hbudget using 1
      ring
    have hpBound : (pre.length : ℝ) ≤ (ε / 2) *
        (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
      calc
        _ ≤ ((exceptionalConstant * (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hpre
        _ ≤ _ := by simpa using hK (m + 1) (by omega)
    rw [List.length_append, Nat.cast_add]
    refine (add_le_add hpBound hbnd).trans_eq ?_
    ring

/-- Every reachable even cube of sufficiently large side length admits a
solution in at most `(30.5 + ε) * n^2 / lg n` slice turns using permnet61. -/
theorem even_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (61 / 2 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  have h := certified61.upper ε hε
  simpa [certified61, physical61Templates_length] using h

end Rubik.Cube
