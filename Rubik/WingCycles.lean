module

public import Rubik.Greedy
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! Factor even wing permutations into a bounded number of 3-cycles (§4.12). -/

@[expose] public section

namespace Rubik

open Equiv Equiv.Perm Finset

variable {P : Type*} [DecidableEq P] [Fintype P]

private theorem threeCycle_cycle {a b c : P} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cycle a b c).IsThreeCycle := by
  unfold cycle
  exact isThreeCycle_swap_mul_swap_same hac hab hbc.symm

private theorem cancel_support (p h : Perm P) (placed : Finset P)
    (hsub : h.support ⊆ p.support) (hplaced : placed ⊆ p.support)
    (heq : ∀ x ∈ placed, h x = p x) :
    (h⁻¹ * p).support.card + placed.card ≤ p.support.card := by
  have hs : (h⁻¹ * p).support ⊆ p.support := by
    apply (support_mul_le _ _).trans
    rw [support_inv]
    exact union_subset hsub le_rfl
  have hd : Disjoint ((h⁻¹ * p).support) placed := by
    rw [Finset.disjoint_left]
    intro x hx hp
    exact (mem_support.mp hx) (by rw [Equiv.Perm.mul_apply, ← heq x hp]; simp)
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset hs hplaced)

omit [DecidableEq P] [Fintype P] in
private theorem moved_image {p : Perm P} {a : P} (ha : p a ≠ a) : p (p a) ≠ p a :=
  fun h => ha (p.injective h)

omit [Fintype P] in
private theorem pair_cycles {a b c d : P} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    swap a b * swap c d = cycle a c b * cycle a c d := by
  ext x
  by_cases hxa : x = a
  · subst x
    simp [cycle, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, Ne.symm, *]
  by_cases hxb : x = b
  · subst x
    simp [cycle, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, Ne.symm, *]
  by_cases hxc : x = c
  · subst x
    simp [cycle, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, Ne.symm, *]
  by_cases hxd : x = d
  · subst x
    simp [cycle, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, Ne.symm, *]
  simp [cycle, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, *]

/-- A permutation of sign one can be realized using at most half as many
three-cycles as it has moved positions. A long cycle can place two positions.
When only transpositions remain, place four positions using two 3-cycles. -/
theorem even_perm_threeCycles (p : Perm P) (hp : sign p = 1) :
    ∃ word : List (Perm P), (∀ h ∈ word, h.IsThreeCycle) ∧ eval id word = p ∧
      2 * word.length ≤ p.support.card := by
  let n := p.support.card
  have hbound : p.support.card ≤ n := le_rfl
  clear_value n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hpid : p = 1
    · exact ⟨[], by simp, hpid.symm, by simp⟩
    by_cases hlong : ∃ a : P, p a ≠ a ∧ p (p a) ≠ a
    · obtain ⟨a, hpa, hpp⟩ := hlong
      let b := p a
      let c := p b
      have hab : a ≠ b := hpa.symm
      have hac : a ≠ c := hpp.symm
      have hbc : b ≠ c := (moved_image hpa).symm
      let h := cycle a b c
      have h3 : h.IsThreeCycle := threeCycle_cycle hab hac hbc
      have ha : a ∈ p.support := mem_support.mpr hpa
      have hb : b ∈ p.support := mem_support.mpr (moved_image hpa)
      have hc : c ∈ p.support := mem_support.mpr (moved_image (moved_image hpa))
      have hsub : h.support ⊆ p.support := by
        intro x hxs
        by_contra hx
        have hxa : x ≠ a := fun e => hx (e ▸ ha)
        have hxb : x ≠ b := fun e => hx (e ▸ hb)
        have hxc : x ≠ c := fun e => hx (e ▸ hc)
        exact (mem_support.mp hxs) (by simp [h, cycle, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, *])
      have hdec := cancel_support p h {a, b} hsub (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩) (by
        intro x hx
        rcases (by simpa using hx : x = a ∨ x = b) with hxa | hxb
        · subst x
          change h a = b
          simp [h, cycle, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, hbc, hab.symm]
        · subst x
          change h b = c
          simp [h, cycle, Equiv.Perm.mul_apply])
      rw [card_pair hab] at hdec
      have hsign : sign (h⁻¹ * p) = 1 := by simp [hp, h3.sign]
      obtain ⟨word, hword, heval, hlen⟩ := ih _ (by omega) _ hsign le_rfl
      refine ⟨word ++ [h], ?_, ?_, by simp; omega⟩
      · intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hword g hg
        · have := List.mem_singleton.mp hg
          subst g
          exact h3
      · simp [eval_append, eval_cons, eval_nil, heval, ← mul_assoc]
    · push Not at hlong
      have hex : ∃ a : P, p a ≠ a := by
        by_contra! h
        exact hpid (Equiv.ext h)
      obtain ⟨a, hpa⟩ := hex
      let b := p a
      have hab : a ≠ b := hpa.symm
      have hpb : p b = a := hlong a hpa
      have hpair : ∃ c : P, p c ≠ c ∧ c ≠ a ∧ c ≠ b := by
        by_contra! h
        have he : p = swap a b := by
          ext x
          by_cases hxa : x = a
          · subst x; simp [b]
          by_cases hxb : x = b
          · subst x; simpa using hpb
          rw [swap_apply_of_ne_of_ne hxa hxb]
          by_contra hpx
          exact hxb (h x hpx hxa)
        rw [he, sign_swap hab] at hp
        exact (by decide : (-1 : ℤˣ) ≠ 1) hp
      obtain ⟨c, hpc, hca, hcb⟩ := hpair
      let d := p c
      have hcd : c ≠ d := hpc.symm
      have hpd : p d = c := hlong c hpc
      have hda : d ≠ a := fun e => hcb (by rw [← hpd, e])
      have hdb : d ≠ b := fun e => hca (by rw [← hpd, e, hpb])
      let h := swap a b * swap c d
      have hx : h = cycle a c b * cycle a c d := pair_cycles hab hca.symm hda.symm hcb.symm hdb.symm hcd
      have h3L : (cycle a c b).IsThreeCycle := threeCycle_cycle hca.symm hab hcb
      have h3R : (cycle a c d).IsThreeCycle := threeCycle_cycle hca.symm hda.symm hcd
      let placed : Finset P := {a, b, c, d}
      have hplaced : placed ⊆ p.support := by
        simp [placed, insert_subset_iff, mem_support, hpa, hpc, moved_image hpa, moved_image hpc, b, d]
      have hsub : h.support ⊆ p.support := by
        intro x hx
        by_contra hn
        have hne (y : P) (hy : y ∈ placed) : x ≠ y := fun e => hn (e ▸ hplaced hy)
        have hxa := hne a (by simp [placed])
        have hxb := hne b (by simp [placed])
        have hxc := hne c (by simp [placed])
        have hxd := hne d (by simp [placed])
        exact (mem_support.mp hx) (by simp [h, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, hxa, hxb, hxc, hxd])
      have heq (x : P) (hmem : x ∈ placed) : h x = p x := by
        simp only [placed, mem_insert, mem_singleton] at hmem
        rcases hmem with hxa | hxb | hxc | hxd
        · subst x
          change h a = b
          simp [h, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, hca.symm, hda.symm]
        · subst x
          rw [hpb]
          simp [h, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, hcb.symm, hdb.symm]
        · subst x
          change h c = d
          simp [h, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, hda, hdb]
        · subst x
          rw [hpd]
          simp [h, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, hca, hcb]
      have hcard : placed.card = 4 := by
        simp [placed, card_insert_of_notMem, hab, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd]
      have hdec := cancel_support p h placed hsub hplaced heq
      rw [hcard] at hdec
      have hsign : sign (h⁻¹ * p) = 1 := by simp [hx, hp, h3L.sign, h3R.sign]
      obtain ⟨word, hword, heval, hlen⟩ := ih _ (by omega) _ hsign le_rfl
      refine ⟨word ++ [cycle a c d, cycle a c b], ?_, ?_, by simp; omega⟩
      · intro g hg
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with hg | rfl | rfl
        · exact hword g hg
        · exact h3R
        · exact h3L
      · simp [eval_append, eval_cons, eval_nil, heval, ← hx, ← mul_assoc]

theorem wing_orbit_twelve (p : Perm (Fin 24)) (hp : sign p = 1) :
    ∃ word : List (Perm (Fin 24)), (∀ h ∈ word, h.IsThreeCycle) ∧ eval id word = p ∧
      word.length ≤ 12 := by
  obtain ⟨word, hword, heval, hlen⟩ := even_perm_threeCycles p hp
  have hcard := p.support.card_le_univ
  rw [Fintype.card_fin] at hcard
  exact ⟨word, hword, heval, by omega⟩

end Rubik
