module

public import Rubik.Exceptional
public import Rubik.ShortenWord
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! A linear move bound for the corner, wing, and diagonal-center projection.
Each tracked depth sees a copy of the same finite four-by-four model. -/

@[expose] public section

namespace Rubik.Cube

instance stickerDecEq {m : ℕ} : DecidableEq (Sticker m) :=
  fun a b => decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm

abbrev LocalPermutation := Equiv.Perm (Sticker 1)

noncomputable opaque localPermutationFintype : Fintype LocalPermutation := inferInstance

attribute [instance 1200] localPermutationFintype

noncomputable def exceptionalConstant : ℕ := (Fintype.card LocalPermutation) ^ 2

private theorem eval_congr_letters {M G : Type*} [Monoid G] (f g : M → G) (w : List M)
    (h : ∀ x ∈ w, f x = g x) : eval f w = eval g w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [eval_cons, eval_cons, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem eval_filter_letters {M G : Type*} [Monoid G] (f : M → G) (test : M → Bool)
    (w : List M) (h : ∀ a ∈ w, test a = false → f a = 1) :
    eval f (w.filter test) = eval f w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases ha : test a
    · simp [ha, eval_cons, h a (by simp) ha, htail]
    · simp [ha, eval_cons, htail]

def relevantPart {m : ℕ} (d : Fin (m + 1)) (w : List (Move m)) : List (Move m) :=
  w.filter (fun t => decide (t.2.1.1 = 0 ∨ t.2.1.1 = d))

theorem eval_relevantPart {m : ℕ} (d : Fin (m + 1)) (w : List (Move m)) :
    eval (projectMove d) (relevantPart d w) = eval (projectMove d) w := by
  apply eval_filter_letters
  intro t _ ht
  have h : ¬ (t.2.1.1 = 0 ∨ t.2.1.1 = d) := of_decide_eq_false ht
  have h₀ : t.2.1.1 ≠ 0 := fun hh => h (Or.inl hh)
  have hd : t.2.1.1 ≠ d := fun hh => h (Or.inr hh)
  simp [projectMove, h₀, hd]

private theorem eval_outer_relevant {m : ℕ} (d : Fin (m + 1)) (w : List (Move m)) :
    eval (projectMove 0) (relevantPart d w) = eval (projectMove 0) w := by
  apply eval_filter_letters
  intro t _ ht
  have h : ¬ (t.2.1.1 = 0 ∨ t.2.1.1 = d) := of_decide_eq_false ht
  have h₀ : t.2.1.1 ≠ 0 := fun hh => h (Or.inl hh)
  simp [projectMove, h₀]

private theorem move_eq_outer {m : ℕ} (d : Fin (m + 1)) (t : Move m)
    (h : t.2.1.1 ≠ d ∨ t.2.1.1 = 0) : projectMove d t = projectMove 0 t := by
  rcases h with hd | h₀
  · by_cases h₀ : t.2.1.1 = 0 <;> simp [projectMove, hd, h₀]
  · simp [projectMove, h₀]

private theorem eval_pair {M G H : Type*} [Monoid G] [Monoid H]
    (f : M → G) (g : M → H) (w : List M) :
    eval (fun t => (f t, g t)) w = (eval f w, eval g w) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [eval_cons, eval_cons, eval_cons, ih]; rfl

def localCorrectionWord {m : ℕ} (d : Fin (m + 1)) (w : List (Move m)) : List (Move m) :=
  shortenWord (fun t => (projectMove 0 t, projectMove d t))
    (undo inverse (relevantPart 0 w) ++ relevantPart d w)

private theorem localCorrection {m : ℕ} (d : Fin (m + 1)) (w : List (Move m)) :
    let u := localCorrectionWord d w
    u.length ≤ exceptionalConstant ∧
      eval (projectMove d) u = eval (projectMove d) w * (eval (projectMove 0) w)⁻¹ ∧
      ∀ e : Fin (m + 1), e ≠ d → eval (projectMove e) u = 1 := by
  let outer := relevantPart 0 w
  let initial := undo inverse outer ++ relevantPart d w
  have hOuter (e : Fin (m + 1)) :
      eval (projectMove e) outer = eval (projectMove 0) w := by
    rw [← eval_relevantPart 0 w]
    apply eval_congr_letters
    intro t ht
    have h := (List.mem_filter.mp ht).2
    have h₀ : t.2.1.1 = 0 := by simpa using h
    exact move_eq_outer _ _ (Or.inr h₀)
  let u := localCorrectionWord d w
  obtain ⟨hu, hlen, hmem⟩ := shortenWord_spec (fun t => (projectMove 0 t, projectMove d t)) initial
  change eval (fun t => (projectMove 0 t, projectMove d t)) u = _ at hu
  rw [eval_pair, eval_pair, eval_append, eval_append, eval_undo _ _ (projectMove_inverse 0),
    eval_undo _ _ (projectMove_inverse d), hOuter 0, hOuter d,
    eval_outer_relevant, eval_relevantPart, mul_inv_cancel] at hu
  refine ⟨?_, congrArg Prod.snd hu, ?_⟩
  · change u.length < Fintype.card (LocalPermutation × LocalPermutation) at hlen
    rw [Fintype.card_prod] at hlen
    change u.length ≤ exceptionalConstant
    rw [exceptionalConstant, pow_two]
    exact hlen.le
  · intro e he
    have hzero : eval (projectMove 0) u = 1 := congrArg Prod.fst hu
    rw [← hzero]
    apply eval_congr_letters
    intro t ht
    have h : t.2.1.1 = 0 ∨ t.2.1.1 = d := by
      rcases List.mem_append.mp (hmem t ht) with h₁ | h₂
      · left
        simp only [undo, List.mem_map, List.mem_reverse] at h₁
        obtain ⟨v, hv, rfl⟩ := h₁
        have hv0 : v.2.1.1 = 0 := by simpa using (List.mem_filter.mp hv).2
        rcases v with ⟨ax, layer, angle⟩
        cases angle <;> exact hv0
      · exact of_decide_eq_true (List.mem_filter.mp h₂).2
    rcases h with h₀ | hd
    · exact move_eq_outer _ _ (Or.inr h₀)
    · exact move_eq_outer _ _ (Or.inl (hd ▸ Ne.symm he))


theorem eval_single_block {I M G : Type*} [DecidableEq I] [Monoid G]
    (f : M → G) (block : I → List M) (j : I) (indices : List I) (hd : indices.Nodup)
    (hfix : ∀ i, i ≠ j → eval f (block i) = 1) :
    eval f (indices.flatMap block) = if j ∈ indices then eval f (block j) else 1 := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
    rw [List.flatMap_cons, eval_append, ih (List.nodup_cons.mp hd).2]
    by_cases h : i = j
    · subst i
      simp [(List.nodup_cons.mp hd).1]
    · simp [Ne.symm h, hfix i h]

/-- Compress the action of a word on the exceptional stickers. -/
def exceptionalShorten {m : ℕ} (w : List (Move m)) : List (Move m) :=
  shortenWord (projectMove 0) (relevantPart 0 w) ++
    (List.finRange m).flatMap (fun i => localCorrectionWord i.succ w)

theorem exceptionalShorten_spec {m : ℕ} (w : List (Move m)) :
    let u := exceptionalShorten w
    u.length ≤ exceptionalConstant * (m + 1) ∧
      ∀ i : Fin m, eval (projectMove i.succ) u = eval (projectMove i.succ) w := by
  let outer := relevantPart 0 w
  let p := shortenWord (projectMove 0) outer
  obtain ⟨hproj, hp, hp'⟩ := shortenWord_spec (projectMove 0) outer
  have hpEval (i : Fin m) : eval (projectMove i.succ) p = eval (projectMove 0) w := by
    rw [← eval_relevantPart 0 w, ← hproj]
    apply eval_congr_letters
    intro t ht
    have h₀ : t.2.1.1 = 0 := by simpa using (List.mem_filter.mp (hp' t ht)).2
    exact move_eq_outer _ _ (Or.inr h₀)
  let block (i : Fin m) := localCorrectionWord i.succ w
  have hblock (i : Fin m) := localCorrection i.succ w
  let indices := List.finRange m
  change (p ++ indices.flatMap block).length ≤ _ ∧
    ∀ i : Fin m, eval (projectMove i.succ) (p ++ indices.flatMap block) = eval (projectMove i.succ) w
  refine ⟨?_, ?_⟩
  · have hpLen : p.length ≤ exceptionalConstant := by
      have hc : 1 ≤ Fintype.card LocalPermutation := Fintype.card_pos
      exact hp.le.trans (by
        simpa only [exceptionalConstant, pow_two, Nat.mul_one] using
          Nat.mul_le_mul_left (Fintype.card LocalPermutation) hc)
    have hbLen : (indices.flatMap block).length ≤ indices.length * exceptionalConstant := by
      rw [List.length_flatMap]
      induction indices with
      | nil => simp
      | cons i indices ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hi : (block i).length ≤ exceptionalConstant := (hblock i).1
        omega
    simp only [List.length_append]
    have hm : indices.length = m := List.length_finRange
    rw [hm] at hbLen
    rw [Nat.mul_succ, Nat.mul_comm exceptionalConstant m]
    omega
  · intro i
    have hfix (j : Fin m) (hj : j ≠ i) : eval (projectMove i.succ) (block j) = 1 :=
      (hblock j).2.2 _ (fun h => hj ((Fin.succ_injective m h).symm))
    rw [eval_append, eval_single_block _ _ _ _ (List.nodup_finRange m) hfix,
      ite_eq_left (List.mem_finRange i), (hblock i).2.1, hpEval]
    simp [mul_assoc]

/-- Every word has an equivalent action on the exceptional stickers using at
most a constant number of moves per depth, plus a constant for the outer turns. -/
theorem exceptional_short {m : ℕ} (w : List (Move m)) :
    ∃ u : List (Move m), u.length ≤ exceptionalConstant * (m + 1) ∧
      ∀ i : Fin m, eval (projectMove i.succ) u = eval (projectMove i.succ) w :=
  ⟨exceptionalShorten w, exceptionalShorten_spec w⟩

def exceptionalPrep {m : ℕ} (scramble : List (Move m)) : List (Move m) :=
  exceptionalShorten (undo inverse scramble)

theorem exceptionalPrep_spec {m : ℕ} (scramble : List (Move m)) :
    let u := exceptionalPrep scramble
    u.length ≤ exceptionalConstant * (m + 1) ∧
      ∀ (i : Fin m) (p : Sticker m), OneDepth i.succ p →
        execute u (execute scramble solved) p = solved p := by
  let u := exceptionalPrep scramble
  obtain ⟨hu, hp⟩ := exceptionalShorten_spec (undo inverse scramble)
  change ∀ i : Fin m, eval (projectMove i.succ) u =
    eval (projectMove i.succ) (undo inverse scramble) at hp
  refine ⟨hu, ?_⟩
  intro i p hp'
  obtain ⟨s, rfl⟩ := liftOne_surjective_on i.succ p hp'
  have hrev : eval (projectMove i.succ) (undo inverse u) = eval (projectMove i.succ) scramble := by
    rw [eval_undo _ _ (projectMove_inverse _), hp, eval_undo _ _ (projectMove_inverse _), inv_inv]
  have h := liftOne_projectWord (Fin.succ_ne_zero i) (undo inverse u) s
  rw [hrev, liftOne_projectWord (Fin.succ_ne_zero i), eval_undo _ _ inverse_perm] at h
  change solved ((eval permutation scramble).symm ((eval permutation u)⁻¹ (liftOne i.succ s))) = _
  rw [← h, Equiv.symm_apply_apply]

theorem exceptional_preprocess {m : ℕ} (scramble : List (Move m)) :
    ∃ u : List (Move m), u.length ≤ exceptionalConstant * (m + 1) ∧
      ∀ (i : Fin m) (p : Sticker m), OneDepth i.succ p →
        execute u (execute scramble solved) p = solved p :=
  ⟨exceptionalPrep scramble, exceptionalPrep_spec scramble⟩

end Rubik.Cube
