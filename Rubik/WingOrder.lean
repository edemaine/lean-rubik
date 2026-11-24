module

public import Rubik.WingCycles
import Mathlib.Tactic

/-! Arrange a factorization into 3-cycles in order of their least moved point. -/

@[expose] public section

namespace Rubik

open Equiv Equiv.Perm

variable {n : ℕ}

private theorem cycle_apply {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin n) :
    cycle a b c i = if i = a then b else if i = b then c else if i = c then a else i := by
  by_cases hi : i = a
  · subst i
    simp [cycle, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, hbc, hab.symm]
  by_cases hj : i = b
  · subst i
    simp [cycle, Equiv.Perm.mul_apply, hab.symm]
  by_cases hk : i = c
  · subst i
    simp [cycle, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, hac.symm, hbc.symm]
  simp [cycle, Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, hi, hj, hk]

private theorem proper_cycle {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cycle a b c).IsThreeCycle :=
  isThreeCycle_swap_mul_swap_same hac hab hbc.symm

theorem based_cycle (p : Perm (Fin n)) (hp : p.IsThreeCycle) (a : Fin n) (ha : p a ≠ a) :
    ∃ b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ p = cycle a b c := by
  let b := p a
  let c := p b
  have hm := mem_support.mpr ha
  have hn := hp.nodup_iff_mem_support.mpr hm
  simp at hn
  have hab : a ≠ b := hn.1.1
  have hac : a ≠ c := hn.1.2
  have hbc : b ≠ c := fun h => ha (p.injective h).symm
  refine ⟨b, c, hab, hac, hbc, ?_⟩
  have he := hp.eq_swap_mul_swap_iff_mem_support.mpr hm
  change p = swap a b * swap b c at he
  rw [he]
  apply Equiv.ext
  intro i
  rw [cycle_apply hab hac hbc]
  by_cases hi : i = a
  · subst i; simp [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, hab, hac]
  by_cases hj : i = b
  · subst i; simp [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, hac.symm, hbc.symm, hab.symm]
  by_cases hk : i = c
  · subst i; simp [Equiv.Perm.mul_apply, hi, hj]
  simp [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne, hi, hj, hk]

private theorem conj_three (p q : Perm (Fin n)) (hp : p.IsThreeCycle) : (q * p * q⁻¹).IsThreeCycle := by
  rw [IsThreeCycle, cycleType_conj, hp.cycleType]

theorem cycle_fixes_iff {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin n) : cycle a b c x = x ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  rw [cycle_apply hab hac hbc]
  by_cases ha : x = a
  · subst x; simp [hab, hab.symm]
  by_cases hb : x = b
  · subst x; simp [hab.symm, hbc, hbc.symm]
  by_cases hc : x = c
  · subst x; simp [hac, hac.symm, hbc.symm]
  simp [ha, hb, hc]

set_option maxHeartbeats 800000 in
/-- Replace two cycles meeting at a point by at most two cycles, only one
of which moves that point. The replacement fixes all common fixed points. -/
private theorem absorb_at (a : Fin n) (p q : Perm (Fin n)) (hp : p.IsThreeCycle)
    (hq : q.IsThreeCycle) (hpa : p a ≠ a) (hqa : q a ≠ a) :
    ∃ u v : Perm (Fin n), (u = 1 ∨ u.IsThreeCycle ∧ u a ≠ a) ∧
      (v = 1 ∨ v.IsThreeCycle) ∧ v a = a ∧ p * q = u * v ∧
      ∀ x, p x = x → q x = x → u x = x ∧ v x = x := by
  by_cases hpd : p (q a) = q a
  · refine ⟨q, q⁻¹ * p * q, Or.inr ⟨hq, hqa⟩, Or.inr ?_, ?_, ?_, ?_⟩
    · simpa only [inv_inv] using conj_three p q⁻¹ hp
    · simp [Equiv.Perm.mul_apply, hpd]
    · group
    · intro x hpx hqx
      exact ⟨hqx, by
        simp only [Equiv.Perm.mul_apply, hqx, hpx]
        exact (Equiv.symm_apply_eq q).mpr hqx.symm⟩
  obtain ⟨b, c, hab, hac, hbc, rfl⟩ := based_cycle p hp a hpa
  obtain ⟨d, e, had, hae, hde, rfl⟩ := based_cycle q hq a hqa
  have hd : d = b ∨ d = c := by
    rw [cycle_apply had hae hde, ite_eq_left rfl] at hpd
    by_contra! hn
    exact hpd ((cycle_fixes_iff hab hac hbc _).mpr ⟨had.symm, hn.1, hn.2⟩)
  have out (x : Fin n) (hx : cycle a b c x = x) (hy : cycle a d e x = x) :
      x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e := by
    have hx' := (cycle_fixes_iff hab hac hbc _).mp hx
    have hy' := (cycle_fixes_iff had hae hde _).mp hy
    exact ⟨hx'.1, hx'.2.1, hx'.2.2, hy'.2.1, hy'.2.2⟩
  rcases hd with hd | hd
  · subst d
    by_cases he : e = c
    · subst e
      refine ⟨cycle a c b, 1, Or.inr ⟨proper_cycle hac hab hbc.symm, ?_⟩, Or.inl rfl,
        rfl, ?_, ?_⟩
      · rw [cycle_apply hac hab hbc.symm]; simp [hac.symm]
      · apply Equiv.ext
        intro x
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
        by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;>
          simp [cycle_apply, hab, hab.symm, hac, hac.symm, hbc, hbc.symm, hxa, hxb, hxc]
      · intro x hx hy
        obtain ⟨hxa, hxb, hxc, _, _⟩ := out x hx hy
        simp [cycle_apply, hac, hab, hbc.symm, hxa, hxb, hxc]
    · refine ⟨cycle a c b, cycle b e c, Or.inr ⟨proper_cycle hac hab hbc.symm, ?_⟩,
        Or.inr (proper_cycle hde hbc he), ?_, ?_, ?_⟩
      · rw [cycle_apply hac hab hbc.symm]; simp [hac.symm]
      · simp [cycle_apply, hde, hbc, he, hab, hae, hac]
      · apply Equiv.ext
        intro x
        simp only [Equiv.Perm.mul_apply]
        by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;>
          by_cases hxe : x = e <;> simp [cycle_apply, had, had.symm, hac, hac.symm, hbc, hbc.symm, hae, hae.symm,
            hde, hde.symm, he, (Ne.symm he), hxa, hxb, hxc, hxe]
      · intro x hx hy
        obtain ⟨hxa, hxb, hxc, _, hxe⟩ := out x hx hy
        simp [cycle_apply, hac, hab, hbc.symm, hde, hbc, he, hxa, hxb, hxc, hxe]
  · subst d
    by_cases he : e = b
    · subst e
      refine ⟨1, 1, Or.inl rfl, Or.inl rfl, rfl, ?_, by simp⟩
      apply Equiv.ext
      intro x
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;>
        simp [cycle_apply, hab, hab.symm, hac, hac.symm, hbc, hbc.symm, hxa, hxb, hxc]
    · refine ⟨1, cycle b c e, Or.inl rfl, Or.inr (proper_cycle hbc (Ne.symm he) hde), ?_, ?_, ?_⟩
      · simp [cycle_apply, hbc, (Ne.symm he), hde, hab, hac, hae]
      · apply Equiv.ext
        intro x
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
        by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;>
          by_cases hxe : x = e <;> simp [cycle_apply, hab, hab.symm, had, had.symm, hbc, hbc.symm, hae, hae.symm,
            hde, hde.symm, he, (Ne.symm he), hxa, hxb, hxc, hxe]
      · intro x hx hy
        obtain ⟨_, hxb, hxc, _, hxe⟩ := out x hx hy
        simp [cycle_apply, hbc, (Ne.symm he), hde, hxb, hxc, hxe]


def FixesBelow {n : ℕ} (k : ℕ) (p : Perm (Fin n)) : Prop :=
  ∀ i : Fin n, i.val < k → p i = i

private theorem eval_fixesBelow (k : ℕ) (steps : List (Perm (Fin n)))
    (h : ∀ p ∈ steps, FixesBelow k p) : FixesBelow k (eval id steps) := by
  induction steps with
  | nil => intro i _; rfl
  | cons p ps ih =>
    intro i hi
    rw [eval_cons, id_eq, Equiv.Perm.mul_apply, h p (by simp) i hi]
    exact ih (fun q hq => h q (by simp [hq])) i hi

private theorem normalize_at (a : Fin n) (steps : List (Perm (Fin n)))
    (h : ∀ p ∈ steps, p.IsThreeCycle ∧ FixesBelow a.val p) :
    ∃ u : Perm (Fin n), ∃ tail : List (Perm (Fin n)),
      (u = 1 ∨ u.IsThreeCycle ∧ u a ≠ a) ∧ FixesBelow a.val u ∧
      (∀ p ∈ tail, p.IsThreeCycle ∧ FixesBelow (a.val + 1) p) ∧
      eval id steps = u * eval id tail ∧
      (if u = 1 then 0 else 1) + tail.length ≤ steps.length := by
  induction steps with
  | nil => exact ⟨1, [], Or.inl rfl, fun _ _ => rfl, by simp, by simp, by simp⟩
  | cons p ps ih =>
    obtain ⟨hp, hfix⟩ := h p (by simp)
    obtain ⟨u, tail, hu, hufix, ht, he, hlen⟩ := ih (fun q hq => h q (by simp [hq]))
    by_cases hpa : p a = a
    · have hfix' : FixesBelow (a.val + 1) p := by
        intro i hi
        by_cases heq : i = a
        · exact heq ▸ hpa
        · exact hfix i (by have : i.val ≠ a.val := fun hv => heq (Fin.ext hv); omega)
      refine ⟨u, p :: tail, hu, hufix, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨hp, hfix'⟩
        · exact ht q hq
      · simp [eval_cons, he, mul_assoc]
      · simpa only [List.length_cons, Nat.add_assoc] using Nat.add_le_add_right hlen 1
    · let f := eval id tail
      let q := f * p * f⁻¹
      have hf := eval_fixesBelow (a.val + 1) tail (fun r hr => (ht r hr).2)
      have hq : q.IsThreeCycle := conj_three p f hp
      have hfixq (i : Fin n) (hi : i.val < a.val) : q i = i := by
        have hfi : f i = i := hf i (by omega)
        have hfi' := (Equiv.symm_apply_eq f).mpr hfi.symm
        have hpi := hfix i hi
        simp [q, Equiv.Perm.mul_apply, show f⁻¹ i = i from hfi', hpi, hfi]
      have hqa : q a ≠ a := by
        have hfa : f a = a := hf a (by omega)
        have hfa' := (Equiv.symm_apply_eq f).mpr hfa.symm
        intro hq'
        have heq : f (p a) = a := by
          simpa [q, Equiv.Perm.mul_apply, show f⁻¹ a = a from hfa'] using hq'
        exact hpa (f.injective (heq.trans hfa.symm))
      have heq : eval id (p :: ps) = u * q * f := by
        rw [eval_cons, id_eq, he]
        dsimp only [q, f]
        group
      rcases hu with rfl | ⟨hu, hua⟩
      · refine ⟨q, tail, Or.inr ⟨hq, hqa⟩, hfixq, ht, ?_, ?_⟩
        · simpa [f] using heq
        · simp at hlen
          rw [ite_eq_right hq.ne_one, List.length_cons]
          omega
      · obtain ⟨u', v, hu', hv, hva, hev, hfv⟩ := absorb_at a u q hu hq hua hqa
        have huv (i : Fin n) (hi : i.val < a.val) : u' i = i ∧ v i = i :=
          hfv i (hufix i hi) (hfixq i hi)
        have hufix' : FixesBelow a.val u' := fun i hi => (huv i hi).1
        have hvfix : FixesBelow (a.val + 1) v := by
          intro i hi
          by_cases eq : i = a
          · exact eq ▸ hva
          · exact (huv i (by have : i.val ≠ a.val := fun hv => eq (Fin.ext hv); omega)).2
        have huLen : (if u' = 1 then 0 else 1) ≤ 1 := by split <;> omega
        rw [ite_eq_right hu.ne_one] at hlen
        rw [hev] at heq
        rcases hv with rfl | hv
        · exact ⟨u', tail, hu', hufix', ht, by simpa [f] using heq, by
            simp only [List.length_cons]; omega⟩
        · refine ⟨u', tail ++ [v], hu', hufix', ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_append.mp hr with hr | hr
            · exact ht r hr
            · rw [List.mem_singleton] at hr
              exact hr ▸ ⟨hv, hvfix⟩
          · simpa [eval_append, eval_cons, eval_nil, mul_assoc, f] using heq
          · simp [List.length_append, List.length_cons]
            omega

/-- A strict order on 3-cycles induced by their least moved point. -/
def EarlierCycle {n : ℕ} (p q : Perm (Fin n)) : Prop :=
  ∃ i : Fin n, p i ≠ i ∧ FixesBelow i.val p ∧ FixesBelow (i.val + 1) q

private theorem descending_factorization (k : ℕ) (hk : k ≤ n)
    (steps : List (Perm (Fin n)))
    (h : ∀ p ∈ steps, p.IsThreeCycle ∧ FixesBelow k p) :
    ∃ word : List (Perm (Fin n)), word.Pairwise (fun p q => EarlierCycle q p) ∧
      (∀ p ∈ word, p.IsThreeCycle ∧ FixesBelow k p) ∧
      eval id word = eval id steps ∧ word.length ≤ steps.length := by
  induction hmeasure : n - k using Nat.strong_induction_on generalizing k steps with
  | ind measure ih =>
    by_cases hkn : k = n
    · have hs : steps = [] := by
        cases steps with
        | nil => rfl
        | cons p ps =>
          have hp := h p (by simp)
          have hid : p = 1 := Equiv.ext fun i => hp.2 i (hkn ▸ i.isLt)
          exact (hp.1.ne_one hid).elim
      subst steps
      exact ⟨[], by simp, by simp, rfl, le_rfl⟩
    · have hkn' : k < n := lt_of_le_of_ne hk hkn
      let a : Fin n := ⟨k, hkn'⟩
      obtain ⟨u, tail, hu, hfix, ht, he, hlen⟩ := normalize_at a steps h
      obtain ⟨word, horder, hgood, hword, hwl⟩ :=
        ih (n - (k + 1)) (by omega) (k + 1) (by omega) tail ht rfl
      have hgood' (p : Perm (Fin n)) (hp : p ∈ word) : p.IsThreeCycle ∧ FixesBelow k p :=
        ⟨(hgood p hp).1, fun i hi => (hgood p hp).2 i (by omega)⟩
      rcases hu with rfl | ⟨hu, hua⟩
      · exact ⟨word, horder, hgood', hword.trans (by simpa using he.symm), by simp at hlen; omega⟩
      · refine ⟨word ++ [u], ?_, ?_, ?_, ?_⟩
        · apply List.pairwise_append.mpr
          refine ⟨horder, by simp, ?_⟩
          intro p hp v hv
          rw [List.mem_singleton] at hv
          subst v
          exact ⟨a, hua, hfix, (hgood p hp).2⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hgood' p hp
          · rw [List.mem_singleton] at hp
            exact hp ▸ ⟨hu, hfix⟩
        · rw [eval_append, eval_cons, eval_nil, one_mul, hword, he]
          rfl
        · simp only [List.length_append, List.length_singleton]
          rw [ite_eq_right hu.ne_one] at hlen
          omega

private theorem inverse_earlier {p q : Perm (Fin n)} (h : EarlierCycle p q) :
    EarlierCycle p⁻¹ q⁻¹ := by
  obtain ⟨i, hi, hp, hq⟩ := h
  have he (g : Perm (Fin n)) (j : Fin n) : g⁻¹ j = j ↔ g j = j := by
    change g.symm j = j ↔ g j = j
    exact (Equiv.symm_apply_eq g).trans eq_comm
  exact ⟨i, fun hh => hi ((he p i).mp hh), fun j hj => (he p j).mpr (hp j hj),
    fun j hj => (he q j).mpr (hq j hj)⟩

/-- An even permutation of the 24 wing positions admits a factorization of
length at most twelve in strictly increasing order of the least moved point. -/
theorem wing_orbit_ordered_twelve (p : Perm (Fin 24)) (hp : sign p = 1) :
    ∃ word : List (Perm (Fin 24)), word.Pairwise EarlierCycle ∧
      (∀ q ∈ word, q.IsThreeCycle) ∧ eval id word = p ∧ word.length ≤ 12 := by
  obtain ⟨steps, hsteps, he, hlen⟩ := wing_orbit_twelve p⁻¹ (by simp [hp])
  obtain ⟨word, hord, hw, heval, hwl⟩ :=
    descending_factorization 0 (by omega) steps (fun q hq => ⟨hsteps q hq, by simp [FixesBelow]⟩)
  refine ⟨undo Inv.inv word, ?_, ?_, ?_, ?_⟩
  · unfold undo
    rw [List.pairwise_map, List.pairwise_reverse]
    exact hord.imp inverse_earlier
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact (hw r (List.mem_reverse.mp hr)).1.inv
  · rw [eval_undo id Inv.inv (fun _ => rfl), heval, he, inv_inv]
  · rw [undo_length]
    exact hwl.trans hlen

end Rubik
