module

public import Rubik.CenterGreedy
public import Rubik.ExceptionalBound
public import Rubik.StickerCoverage
import Mathlib.Tactic

/-! A quadratic move bound using single-orbit solves (§4.1). -/

@[expose] public section

namespace Rubik.Cube

open Finset

theorem speffz_eq_parameters {m : ℕ} {d e a b : Fin (m + 1)} {i j : Fin 24}
    (h : speffz d e i = speffz a b j) : d = a ∧ e = b := by
  have collapse (x y : Fin (m + 1)) (k : Fin 24) :
      mapSticker (fun _ => (0 : Fin 1)) rfl (speffz x y k) = speffz 0 0 k := by
    fin_cases k <;> rfl
  have hk : i = j := by
    apply speffz_injective (m := 0) 0 0
    simpa only [collapse] using congrArg (mapSticker (fun _ => (0 : Fin 1)) rfl) h
  subst j
  have hx := congrArg (fun s : Sticker m => s.val.1.1.1) h
  have hy := congrArg (fun s : Sticker m => s.val.1.2.1.1) h
  have hz := congrArg (fun s : Sticker m => s.val.1.2.2.1) h
  fin_cases i <;> exact ⟨by first | exact hx | exact hy | exact hz,
    by first | exact hx | exact hy | exact hz⟩

private theorem speffz_not_oneDepth {m : ℕ} {d e a : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hne : d ≠ e) (i : Fin 24) :
    ¬ OneDepth a (speffz d e i) := by
  intro h
  have hx := h .x
  have hy := h .y
  have hz := h .z
  have hd' : d = 0 ∨ d = a := by
    fin_cases i <;> first | exact hx | exact hy | exact hz
  have he' : e = 0 ∨ e = a := by
    fin_cases i <;> first | exact hx | exact hy | exact hz
  exact hne ((hd'.resolve_left hd).trans (he'.resolve_left he).symm)

theorem execute_of_fixed {m : ℕ} (word : List (Move m)) (q : State m) (p : Sticker m)
    (h : eval permutation word p = p) : execute word q p = q p :=
  congrArg q ((Equiv.symm_apply_eq _).mpr h.symm)

theorem eval_flatMap_on {m : ℕ} {A : Type*} [DecidableEq A]
    (words : A → List (Move m)) (indices : List A) (S : Sticker m → Prop) (i : A)
    (hn : indices.Nodup)
    (hclosed : ∀ s, S s → S (eval permutation (words i) s))
    (hfix : ∀ j ∈ indices, j ≠ i → ∀ s, S s → eval permutation (words j) s = s)
    (s : Sticker m) (hs : S s) :
    eval permutation (indices.flatMap words) s =
      if i ∈ indices then eval permutation (words i) s else s := by
  induction indices generalizing s with
  | nil => simp [eval_nil]
  | cons a as ih =>
    have hnext := ih (List.nodup_cons.mp hn).2
      (fun j hj => hfix j (List.mem_cons_of_mem _ hj))
    rw [List.flatMap_cons, eval_append, Equiv.Perm.mul_apply]
    by_cases hai : a = i
    · subst a
      have htail : i ∉ as := (List.nodup_cons.mp hn).1
      rw [hnext _ (hclosed s hs), ite_eq_right htail, ite_eq_left (by simp)]
    · rw [hfix a (by simp) hai s hs, hnext s hs]
      simp [Ne.symm hai]

/-- Solve the specified off-diagonal orbits individually while leaving all
other stickers fixed. Each repaired orbit costs at most 144 moves. -/
theorem finish_orbits_with {m : ℕ} (hm : 0 < m) (scramble pre : List (Move m))
    (allowed : Move m → Prop)
    (pairs : Finset (Fin m × Fin m))
    (hpairs : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hpre : ∀ (i : Fin m) (s : Sticker m), OneDepth i.succ s →
      execute pre (execute scramble solved) s = solved s)
    (hready : ∀ i j : Fin m, i ≠ j → (i, j) ∉ pairs →
      orbitColor i.succ j.succ (execute pre (execute scramble solved)) =
        orbitColor i.succ j.succ solved)
    (hlocal : ∀ p ∈ pairs, ∃ w : List (Move m), w.length ≤ 144 ∧
        orbitColor p.1.succ p.2.succ (execute w (execute (scramble ++ pre) solved)) =
          orbitColor p.1.succ p.2.succ solved ∧
        (∀ s : Sticker m, (∀ k : Fin 24, speffz p.1.succ p.2.succ k ≠ s) →
          eval permutation w s = s) ∧
        ∀ u ∈ w, allowed u) :
    ∃ repair : List (Move m), Solves (pre ++ repair) (execute scramble solved) ∧
      repair.length ≤ 144 * pairs.card ∧ ∀ u ∈ repair, allowed u := by
  classical
  let q := execute (scramble ++ pre) solved
  let words (p : Fin m × Fin m) : List (Move m) := if h : p ∈ pairs then (hlocal p h).choose else []
  have hword (p : Fin m × Fin m) (hp : p ∈ pairs) := (hlocal p hp).choose_spec
  have hwords (p : Fin m × Fin m) (hp : p ∈ pairs) : words p = (hlocal p hp).choose := by
    simp [words, hp]
  let main := pairs.toList.flatMap words
  refine ⟨main, ?_, ?_, ?_⟩
  · have hcat : execute (pre ++ main) (execute scramble solved) =
        execute main (execute pre (execute scramble solved)) :=
      (centerGrid m faceIndex).execute_append pre main (execute scramble solved)
    have hpreCat : q = execute pre (execute scramble solved) :=
      (centerGrid m faceIndex).execute_append scramble pre solved
    change execute (pre ++ main) (execute scramble solved) = solved
    rw [hcat, ← hpreCat]
    funext s
    rcases sticker_covered hm s with ⟨j, hj⟩ | ⟨i, j, k, hij, rfl⟩
    · have hf (p : Fin m × Fin m) (hp : p ∈ pairs.toList) : eval permutation (words p) s = s := by
        rw [mem_toList] at hp
        rw [hwords p hp]
        apply (hword p hp).2.2.1 s
        intro k hk
        exact speffz_not_oneDepth (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
          (fun h => (hpairs p hp) (Fin.succ_injective _ h)) k (hk ▸ hj)
      have hj' : (j, j) ∉ pairs := fun h => hpairs (j, j) h rfl
      have hfix : eval permutation main s = s := by
        have he := eval_flatMap_on words pairs.toList (· = s) (j, j) pairs.nodup_toList
          (by intro x hx; subst x; simp [words, hj'])
          (by intro p hp _ x hx; subst x; exact hf p hp) s rfl
        simpa [main, hj'] using he
      rw [execute_of_fixed _ _ _ hfix]
      exact (congrFun hpreCat s).trans (hpre j s hj)
    · let p := (i, j)
      let S (s : Sticker m) := ∃ l : Fin 24, speffz i.succ j.succ l = s
      have hclosed (s : Sticker m) (hs : S s) : S (eval permutation (words p) s) := by
        obtain ⟨l, rfl⟩ := hs
        obtain ⟨v, hv⟩ := word_preserves_orbit i.succ j.succ (words p) l
        exact ⟨v, hv.symm⟩
      have hfix (r : Fin m × Fin m) (hr : r ∈ pairs.toList) (hne : r ≠ p)
          (s : Sticker m) (hs : S s) : eval permutation (words r) s = s := by
        rw [mem_toList] at hr
        rw [hwords r hr]
        apply (hword r hr).2.2.1 s
        obtain ⟨l, rfl⟩ := hs
        intro v hv
        obtain ⟨h₁, h₂⟩ := speffz_eq_parameters hv
        exact hne (Prod.ext (Fin.succ_injective _ h₁) (Fin.succ_injective _ h₂))
      let s := speffz i.succ j.succ k
      let u := (eval permutation (words p)).symm s
      have hu : S u := by
        obtain ⟨l, hl⟩ := word_preserves_orbit i.succ j.succ (undo inverse (words p)) k
        rw [eval_undo _ _ inverse_perm] at hl
        exact ⟨l, hl.symm⟩
      have he := eval_flatMap_on words pairs.toList S p pairs.nodup_toList hclosed hfix u hu
      by_cases hp : p ∈ pairs
      · rw [ite_eq_left (mem_toList.mpr hp)] at he
        change eval permutation main u = _ at he
        have he' : (eval permutation main).symm s = u := (Equiv.symm_apply_eq _).mpr
          (he.trans ((eval permutation (words p)).apply_symm_apply s)).symm
        change q ((eval permutation main).symm s) = solved s
        rw [he']
        have hsolve := congrFun (hword p hp).2.1 k
        rw [← hwords p hp] at hsolve
        exact hsolve
      · rw [ite_eq_right (fun h => hp (mem_toList.mp h))] at he
        have hu' : u = s := by
          simp only [u, words, dite_eq_right hp, eval_nil]
          rfl
        rw [hu'] at he
        change execute main q s = solved s
        rw [execute_of_fixed _ _ _ he, hpreCat]
        exact congrFun (hready i j hij hp) k
  · have hlen : main.length ≤ pairs.toList.length * 144 := by
      have hs : ((pairs.toList.map fun p => (words p).length).sum) ≤
          (pairs.toList.map fun p => (words p).length).length • 144 := by
        apply List.sum_le_length_nsmul
        intro n hn
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
        have hpm := mem_toList.mp hp
        rw [hwords p hpm]
        exact (hword p hpm).1
      simpa [main, List.length_flatMap, nsmul_eq_mul] using hs
    rw [Finset.length_toList] at hlen
    omega
  · intro u hu
    obtain ⟨p, hp, hmove⟩ := List.mem_flatMap.mp hu
    have hm := mem_toList.mp hp
    rw [hwords p hm] at hmove
    exact (hword p hm).2.2.2 u hmove

theorem even_cube_finish_orbits {m : ℕ} (hm : 0 < m) (scramble pre : List (Move m))
    (pairs : Finset (Fin m × Fin m))
    (hpairs : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hpre : ∀ (i : Fin m) (s : Sticker m), OneDepth i.succ s →
      execute pre (execute scramble solved) s = solved s)
    (hready : ∀ i j : Fin m, i ≠ j → (i, j) ∉ pairs →
      orbitColor i.succ j.succ (execute pre (execute scramble solved)) =
        orbitColor i.succ j.succ solved) :
    ∃ word : List (Move m), Solves word (execute scramble solved) ∧
      word.length ≤ pre.length + 144 * pairs.card := by
  obtain ⟨w, hw, hl, _⟩ :=
    finish_orbits_with hm scramble pre (fun _ => True) pairs hpairs hpre hready (by
      intro p hp
      obtain ⟨w, hl, ha, hf⟩ := greedy_center_orbit (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
        (fun h => hpairs p hp (Fin.succ_injective _ h)) (scramble ++ pre)
      exact ⟨w, hl, ha, hf, fun _ _ => trivial⟩)
  exact ⟨pre ++ w, hw, by simpa using hl⟩

/-- Complete an exceptional-piece solve by solving all off-diagonal center
orbits separately, at a cost of at most 144 moves each. -/
theorem even_cube_quadratic_with {m : ℕ} (hm : 0 < m) (scramble pre : List (Move m))
    (hpre : ∀ (i : Fin m) (s : Sticker m), OneDepth i.succ s →
      execute pre (execute scramble solved) s = solved s) :
    ∃ word : List (Move m), Solves word (execute scramble solved) ∧
      word.length ≤ pre.length + 144 * (m * m - m) := by
  have h := even_cube_finish_orbits hm scramble pre (univ : Finset (Fin m)).offDiag
    (fun _ hp => (mem_offDiag.mp hp).2.2) hpre
    (fun i j hij hm => (hm (mem_offDiag.mpr ⟨mem_univ i, mem_univ j, hij⟩)).elim)
  simpa [offDiag_card] using h

/-- Solving centers separately gives a quadratic bound for all reachable even
cubes with at least one interior depth, using generic exceptional preprocessing. -/
theorem even_cube_quadratic {m : ℕ} (hm : 0 < m) (scramble : List (Move m)) :
    ∃ word : List (Move m), Solves word (execute scramble solved) ∧
      word.length ≤ exceptionalConstant * (m + 1) + 144 * (m * m - m) := by
  obtain ⟨pre, hprelen, hpre⟩ := exceptional_preprocess scramble
  obtain ⟨word, hs, hlen⟩ := even_cube_quadratic_with hm scramble pre hpre
  exact ⟨word, hs, hlen.trans (Nat.add_le_add_right hprelen _)⟩

end Rubik.Cube
