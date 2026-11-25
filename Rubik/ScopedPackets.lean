module

public import Rubik.ScopedShorten
import Mathlib.Tactic

/-! A bounded representative for a family of finite projections sharing common moves. -/

@[expose] public section

namespace Rubik

private theorem scoped_eval_congr {M G : Type*} [Monoid G] (f g : M → G) (w : List M)
    (h : ∀ x ∈ w, f x = g x) : eval f w = eval g w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [eval_cons, eval_cons, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem scoped_eval_filter {M G : Type*} [Monoid G] (f : M → G) (test : M → Bool)
    (w : List M) (h : ∀ a, test a = false → f a = 1) :
    eval f (w.filter test) = eval f w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases ha : test a
    · simp [ha, eval_cons, h a ha, ih]
    · simp [ha, eval_cons, ih]

private theorem scoped_eval_pair {M G H : Type*} [Monoid G] [Monoid H]
    (f : M → G) (g : M → H) (w : List M) :
    eval (fun t => (f t, g t)) w = (eval f w, eval g w) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [eval_cons, eval_cons, eval_cons, ih]; rfl

/-- Separate shared turns from bounded local packets. Each packet is
neutral on the shared action and leaves all other local actions fixed. -/
theorem scopedPackets {I M G : Type*} [Fintype I] [DecidableEq I] [Group G]
    [DecidableEq G] [Fintype G] (scope : M → Option I) (inv : M → M)
    (proj : Option I → M → G)
    (hscope : ∀ t, scope (inv t) = scope t)
    (hinv : ∀ i t, proj i (inv t) = (proj i t)⁻¹)
    (hcommon : ∀ i t, scope t = none → proj i t = proj none t)
    (hignore : ∀ i t, scope t ≠ none → scope t ≠ i → proj i t = 1)
    (w : List M) :
    ∃ (commonWord : List M) (packets : I → List M),
      commonWord.length ≤ Fintype.card G ^ 2 ∧ (∀ t ∈ commonWord, scope t = none) ∧
      ∀ i, (packets i).length ≤ Fintype.card G ^ 2 ∧
        (∀ t ∈ packets i, scope t = none ∨ scope t = some i) ∧
        eval (proj none) (packets i) = 1 ∧
        eval (proj (some i)) (commonWord ++ packets i) = eval (proj (some i)) w ∧
        ∀ j : I, j ≠ i → eval (proj (some j)) (packets i) = 1 := by
  classical
  let shared := scopedPart scope none w
  let initial (i : I) := undo inv shared ++ scopedPart scope (some i) w
  let sharedShort := shortenWord (proj none) shared
  let localWord (i : I) := shortenWord (fun t => (proj none t, proj (some i) t)) (initial i)
  have hpart (i : Option I) :
      eval (proj i) (scopedPart scope i w) = eval (proj i) w := by
    apply scoped_eval_filter
    intro t ht
    have h := not_or.mp (of_decide_eq_false ht)
    exact hignore i t h.1 h.2
  have hpartShared (i : Option I) :
      eval (proj none) (scopedPart scope i w) = eval (proj none) w := by
    apply scoped_eval_filter
    intro t ht
    have h := (not_or.mp (of_decide_eq_false ht)).1
    exact hignore none t h h
  have hshared_scope (t : M) (ht : t ∈ shared) : scope t = none :=
    (of_decide_eq_true (List.mem_filter.mp ht).2 :
      scope t = none ∨ scope t = none).elim id id
  have hshared (i : Option I) : eval (proj i) shared = eval (proj none) w := by
    rw [← hpart none]
    exact scoped_eval_congr _ _ _ fun t ht => hcommon i t (hshared_scope t ht)
  have hshort := shortenWord_spec (proj none) shared
  have hshortShared (i : Option I) : eval (proj i) sharedShort = eval (proj none) w := by
    rw [← hpart none, ← hshort.1]
    exact scoped_eval_congr _ _ _ fun t ht => hcommon i t (hshared_scope t (hshort.2.2 t ht))
  have hlocal (i : I) :
      (localWord i).length ≤ Fintype.card G ^ 2 ∧
      (∀ t ∈ localWord i, scope t = none ∨ scope t = some i) ∧
      eval (proj none) (localWord i) = 1 ∧
      eval (proj (some i)) (localWord i) = eval (proj (some i)) w * (eval (proj none) w)⁻¹ ∧
      ∀ j : I, j ≠ i → eval (proj (some j)) (localWord i) = 1 := by
    obtain ⟨he, hl, hmem⟩ := shortenWord_spec
      (fun t => (proj none t, proj (some i) t)) (initial i)
    change eval (fun t => (proj none t, proj (some i) t)) (localWord i) =
      eval (fun t => (proj none t, proj (some i) t)) (initial i) at he
    simp only [scoped_eval_pair, initial, eval_append, eval_undo _ _ (hinv _),
      hpartShared, hpart, hshared] at he
    have hz : eval (proj none) (localWord i) = 1 := by
      simpa using congrArg Prod.fst he
    have support (t : M) (ht : t ∈ localWord i) : scope t = none ∨ scope t = some i := by
      rcases List.mem_append.mp (hmem t ht) with ht | ht
      · simp only [undo, List.mem_map, List.mem_reverse] at ht
        obtain ⟨v, hv, rfl⟩ := ht
        exact Or.inl ((hscope v).trans (hshared_scope v hv))
      · exact of_decide_eq_true (List.mem_filter.mp ht).2
    refine ⟨?_, support, hz, congrArg Prod.snd he, ?_⟩
    · rw [Fintype.card_prod] at hl
      simpa only [pow_two] using hl.le
    · intro j hj
      rw [← hz]
      apply scoped_eval_congr
      intro t ht
      rcases support t ht with ht | ht
      · exact hcommon _ _ ht
      · rw [hignore, hignore]
        · simp [ht]
        · simp [ht]
        · simp [ht]
        · rw [ht]
          exact fun h => hj (Option.some.inj h).symm
  have hc : 1 ≤ Fintype.card G := Fintype.card_pos
  have hsl : sharedShort.length ≤ Fintype.card G ^ 2 :=
    hshort.2.1.le.trans (by simpa [pow_two] using Nat.mul_le_mul_left (Fintype.card G) hc)
  refine ⟨sharedShort, localWord, hsl, fun t ht => hshared_scope t (hshort.2.2 t ht), ?_⟩
  intro i
  obtain ⟨hlen, hs, hz, hi, hj⟩ := hlocal i
  refine ⟨hlen, hs, hz, ?_, hj⟩
  rw [eval_append, hi, hshortShared]
  simp [mul_assoc]

end Rubik
