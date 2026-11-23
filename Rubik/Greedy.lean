module

public import Rubik.Word
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! Greedy solving of balanced colorings by 3-cycles (Lemma 3). -/

@[expose] public section

namespace Rubik

open Finset

section Greedy

variable {P C : Type*} [Fintype P] [DecidableEq P] [DecidableEq C]

def fiber (state : P → C) (c : C) : Finset P :=
  univ.filter fun p => state p = c

def Balanced (target state : P → C) : Prop :=
  ∀ c, (fiber state c).card = (fiber target c).card

def wrong (target state : P → C) : Finset P :=
  univ.filter fun p => state p ≠ target p

def permute (p : Equiv.Perm P) (state : P → C) : P → C :=
  state ∘ p.symm

omit [DecidableEq P] in
theorem balanced_permute (target state : P → C) (h : Balanced target state) (p : Equiv.Perm P) :
    Balanced target (permute p state) := by
  intro c
  have heq : (fiber state c).map p.toEmbedding = fiber (permute p state) c := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      have hcolor : state y = c := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, by simpa [permute] using hcolor⟩
    · intro hx
      have hcolor : state (p.symm x) = c := (mem_filter.mp hx).2
      exact mem_map.mpr ⟨p.symm x, mem_filter.mpr ⟨mem_univ _, hcolor⟩, p.apply_symm_apply x⟩
  rw [← heq, card_map, h c]

omit [Fintype P] in
private theorem exists_mem_diff_of_card_eq {A B : Finset P} {a : P}
    (hc : A.card = B.card) (ha : a ∈ A) (hb : a ∉ B) :
    ∃ b ∈ B, b ∉ A := by
  by_contra! h
  have heq : B = A := eq_of_subset_of_card_le h hc.le
  exact hb (heq ▸ ha)

private theorem can_receive {target state : P → C} (h : Balanced target state)
    (a : P) (ha : state a ≠ target a) :
    ∃ b, target b = state a ∧ state b ≠ target b := by
  obtain ⟨b, hb, hb'⟩ :=
    exists_mem_diff_of_card_eq (h (state a)) (a := a)
      (by simp [fiber]) (by simpa [fiber] using Ne.symm ha)
  simp only [fiber, mem_filter, mem_univ, true_and] at hb hb'
  exact ⟨b, hb, fun he => hb' (he.trans hb)⟩

private theorem can_supply {target state : P → C} (h : Balanced target state)
    (a : P) (ha : state a ≠ target a) :
    ∃ c, state c = target a ∧ state c ≠ target c := by
  obtain ⟨c, hc, hc'⟩ :=
    exists_mem_diff_of_card_eq (h (target a)).symm (a := a)
      (by simp [fiber]) (by simpa [fiber] using ha)
  simp only [fiber, mem_filter, mem_univ, true_and] at hc hc'
  exact ⟨c, hc, fun he => hc' (he.symm.trans hc)⟩

/-- The cycle sends a to b, b to c and c to a. -/
def cycle (a b c : P) : Equiv.Perm P :=
  Equiv.swap a c * Equiv.swap a b

omit [Fintype P] [DecidableEq C] in
theorem permute_cycle_a (state : P → C) {a b c : P} (hac : a ≠ c) (hbc : b ≠ c) :
    permute (cycle a b c) state a = state c := by
  change state (Equiv.swap a b (Equiv.swap a c a)) = state c
  simp [Equiv.swap_apply_of_ne_of_ne, hac.symm, hbc.symm]

omit [Fintype P] [DecidableEq C] in
theorem permute_cycle_b (state : P → C) {a b c : P} (hab : a ≠ b) (hbc : b ≠ c) :
    permute (cycle a b c) state b = state a := by
  change state (Equiv.swap a b (Equiv.swap a c b)) = state a
  simp [Equiv.swap_apply_of_ne_of_ne, hab.symm, hbc]

omit [Fintype P] [DecidableEq C] in
theorem permute_cycle_c (state : P → C) {a b c : P} :
    permute (cycle a b c) state c = state b := by
  change state (Equiv.swap a b (Equiv.swap a c c)) = state b
  simp

omit [Fintype P] [DecidableEq C] in
theorem permute_cycle_of_ne (state : P → C) {a b c p : P}
    (ha : p ≠ a) (hb : p ≠ b) (hc : p ≠ c) :
    permute (cycle a b c) state p = state p := by
  change state (Equiv.swap a b (Equiv.swap a c p)) = state p
  simp [Equiv.swap_apply_of_ne_of_ne, ha, hb, hc]

/-- A usable center cycle involves at least two faces. Rotating its notation
allows its first two positions to be on distinct faces. -/
def UsableCycle (target : P → C) (p : Equiv.Perm P) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ target a ≠ target b ∧ p = cycle a b c

private theorem wrong_decrease {target state next : P → C} {a b : P}
    (hab : a ≠ b) (ha : state a ≠ target a) (hb : state b ≠ target b)
    (hna : next a = target a) (hnb : next b = target b)
    (h : wrong target next ⊆ wrong target state) :
    (wrong target next).card + 2 ≤ (wrong target state).card := by
  have ha' : a ∈ wrong target state := by simp [wrong, ha]
  have hb' : b ∈ (wrong target state).erase a := by simp [wrong, hab.symm, hb]
  have hs : wrong target next ⊆ ((wrong target state).erase a).erase b := by
    intro x hx
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, h hx⟩⟩
    · rintro rfl
      simp [wrong, hnb] at hx
    · rintro rfl
      simp [wrong, hna] at hx
  have hle := card_le_card hs
  have hapos := card_pos.mpr ⟨a, ha'⟩
  have hbpos := card_pos.mpr ⟨b, hb'⟩
  rw [card_erase_of_mem hb', card_erase_of_mem ha'] at hle
  rw [card_erase_of_mem ha'] at hbpos
  omega

/-- A single usable cycle corrects at least two positions and preserves
every position which already has the right color. -/
theorem greedy_step_at {target state : P → C} (h : Balanced target state)
    (a : P) (ha : state a ≠ target a) (allowed : Equiv.Perm P → Prop)
    (helper : ∀ b, target a ≠ target b → state b ≠ target b →
      ∃ d, d ≠ b ∧ target d = target b ∧ allowed (cycle a d b))
    (distinct : ∀ b c, target a ≠ target b → target a ≠ target c → target b ≠ target c →
      state b ≠ target b → state c ≠ target c → allowed (cycle a b c)) :
    ∃ p, UsableCycle target p ∧ allowed p ∧
      (wrong target (permute p state)).card + 2 ≤ (wrong target state).card ∧
      wrong target (permute p state) ⊆ wrong target state ∧ permute p state a = target a := by
  obtain ⟨c, hc, hcw⟩ := can_supply h a ha
  have hacolor : target a ≠ target c := fun e => hcw (hc.trans e)
  have hac : a ≠ c := fun e => ha (e ▸ hc)
  -- An exchange between two faces can use a helper on the receiving face.
  by_cases hsame : target c = state a
  · obtain ⟨d, hdc, hdcolor, hdallowed⟩ := helper c hacolor hcw
    have had : a ≠ d := fun e => hacolor (e ▸ hdcolor)
    let next := permute (cycle a d c) state
    have hna : next a = target a := (permute_cycle_a state hac hdc).trans hc
    have hnd : next d = target d := (permute_cycle_b state had hdc).trans
      (hsame.symm.trans hdcolor.symm)
    have hs : wrong target next ⊆ wrong target state := by
      intro x hx
      simp only [wrong, mem_filter, mem_univ, true_and] at hx ⊢
      by_cases hxa : x = a
      · subst x
        exact (hx hna).elim
      by_cases hxd : x = d
      · subst x
        exact (hx hnd).elim
      by_cases hxc : x = c
      · subst x
        exact hcw
      exact fun he => hx ((permute_cycle_of_ne state hxa hxd hxc).trans he)
    refine ⟨cycle a d c, ⟨a, d, c, had, hac, hdc,
      fun e => hacolor (e.trans hdcolor), rfl⟩, hdallowed, ?_, hs, hna⟩
    by_cases hdw : state d = target d
    · have hnc : next c = target c := (permute_cycle_c state).trans (hdw.trans hdcolor)
      exact wrong_decrease hac ha hcw hna hnc hs
    · exact wrong_decrease had ha hdw hna hnd hs
  · obtain ⟨b, hb, hbw⟩ := can_receive h a ha
    have habcolor : target a ≠ target b := fun e => ha (hb.symm.trans e.symm)
    have hbccolor : target b ≠ target c := fun e => hsame (e.symm.trans hb)
    have hab : a ≠ b := fun e => habcolor (congrArg target e)
    have hbc : b ≠ c := fun e => hbccolor (congrArg target e)
    let next := permute (cycle a b c) state
    have hna : next a = target a := (permute_cycle_a state hac hbc).trans hc
    have hnb : next b = target b := (permute_cycle_b state hab hbc).trans hb.symm
    have hs : wrong target next ⊆ wrong target state := by
      intro x hx
      simp only [wrong, mem_filter, mem_univ, true_and] at hx ⊢
      by_cases hxa : x = a
      · subst x
        exact (hx hna).elim
      by_cases hxb : x = b
      · subst x
        exact (hx hnb).elim
      by_cases hxc : x = c
      · subst x
        exact hcw
      exact fun he => hx ((permute_cycle_of_ne state hxa hxb hxc).trans he)
    exact ⟨cycle a b c, ⟨a, b, c, hab, hac, hbc, habcolor, rfl⟩,
      distinct b c habcolor hacolor hbccolor hbw hcw,
      wrong_decrease hab ha hbw hna hnb hs, hs, hna⟩

theorem greedy_step_with {target state : P → C} (h : Balanced target state)
    (allowed : Equiv.Perm P → Prop)
    (helper : ∀ a b, target a ≠ target b →
      ∃ d, d ≠ b ∧ target d = target b ∧ allowed (cycle a d b))
    (distinct : ∀ a b c, target a ≠ target b → target a ≠ target c → target b ≠ target c →
      allowed (cycle a b c)) (a : P) (ha : state a ≠ target a) :
    ∃ p, UsableCycle target p ∧ allowed p ∧
      (wrong target (permute p state)).card + 2 ≤ (wrong target state).card := by
  obtain ⟨p, hp, hall, hcard, _, _⟩ := greedy_step_at h a ha allowed
    (fun b hdiff _ => helper a b hdiff) (fun b c hab hac hbc _ _ => distinct a b c hab hac hbc)
  exact ⟨p, hp, hall, hcard⟩

private theorem helper_of_fiber {target : P → C} (hsize : ∀ c, 2 ≤ (fiber target c).card)
    (b : P) : ∃ d, d ≠ b ∧ target d = target b := by
  have hmem : b ∈ fiber target (target b) := by simp [fiber]
  have hpos := hsize (target b)
  have hnonempty : ((fiber target (target b)).erase b).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hmem]
    omega
  obtain ⟨d, hd⟩ := hnonempty
  exact ⟨d, (mem_erase.mp hd).1, (mem_filter.mp (mem_erase.mp hd).2).2⟩

theorem greedy_step {target state : P → C} (h : Balanced target state)
    (hsize : ∀ c, 2 ≤ (fiber target c).card) (a : P) (ha : state a ≠ target a) :
    ∃ p, UsableCycle target p ∧
      (wrong target (permute p state)).card + 2 ≤ (wrong target state).card := by
  obtain ⟨p, hp, _, hn⟩ := greedy_step_with h (fun _ => True)
    (fun _ b _ => let ⟨d, hd, hc⟩ := helper_of_fiber hsize b; ⟨d, hd, hc, trivial⟩)
    (fun _ _ _ _ _ _ => trivial) a ha
  exact ⟨p, hp, hn⟩

omit [Fintype P] [DecidableEq P] [DecidableEq C] in
@[simp] theorem permute_mul (p q : Equiv.Perm P) (state : P → C) :
    permute (p * q) state = permute p (permute q state) := rfl

/-- A balanced coloring is solvable in at most half its number of wrong positions. -/
theorem greedy_solve_with (target state : P → C) (h : Balanced target state)
    (allowed : Equiv.Perm P → Prop)
    (helper : ∀ a b, target a ≠ target b →
      ∃ d, d ≠ b ∧ target d = target b ∧ allowed (cycle a d b))
    (distinct : ∀ a b c, target a ≠ target b → target a ≠ target c → target b ≠ target c →
      allowed (cycle a b c)) :
    ∃ word : List (Equiv.Perm P), (∀ p ∈ word, UsableCycle target p ∧ allowed p) ∧
      permute (eval id word) state = target ∧ 2 * word.length ≤ (wrong target state).card := by
  let bound := (wrong target state).card
  have hbound : (wrong target state).card ≤ bound := le_rfl
  clear_value bound
  induction bound using Nat.strong_induction_on generalizing state with
  | ind bound ih =>
    by_cases heq : state = target
    · subst state
      exact ⟨[], by simp, by rfl, by simp⟩
    obtain ⟨a, ha⟩ := Function.ne_iff.mp heq
    obtain ⟨p, hp, hpa, hdec⟩ := greedy_step_with h allowed helper distinct a ha
    let next := permute p state
    have hn : (wrong target next).card < bound := by
      change (wrong target next).card + 2 ≤ _ at hdec
      omega
    obtain ⟨word, hw, hs, hl⟩ :=
      ih _ hn next (balanced_permute target state h p) le_rfl
    refine ⟨p :: word, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hp, hpa⟩
      · exact hw _ hq
    · simpa [eval_cons, next] using hs
    · change 2 * word.length ≤ (wrong target next).card at hl
      change (wrong target next).card + 2 ≤ _ at hdec
      simp only [List.length_cons]
      omega

theorem greedy_solve (target state : P → C) (h : Balanced target state)
    (hsize : ∀ c, 2 ≤ (fiber target c).card) :
    ∃ word : List (Equiv.Perm P), (∀ p ∈ word, UsableCycle target p) ∧
      permute (eval id word) state = target ∧ 2 * word.length ≤ (wrong target state).card := by
  obtain ⟨word, hw, hs, hn⟩ := greedy_solve_with target state h (fun _ => True)
    (fun _ b _ => let ⟨d, hd, hc⟩ := helper_of_fiber hsize b; ⟨d, hd, hc, trivial⟩)
    (fun _ _ _ _ _ _ => trivial)
  exact ⟨word, fun p hp => (hw p hp).1, hs, hn⟩

end Greedy

/-- The 24 center positions are four positions of each of the six face colors. -/
abbrev Center := Fin 6 × Fin 4

/-- Lemma 3 for a 24-position center orbit. -/
theorem center_solve_twelve (state : Center → Fin 6) (h : Balanced Prod.fst state) :
    ∃ word : List (Equiv.Perm Center), (∀ p ∈ word, UsableCycle Prod.fst p) ∧
      permute (eval id word) state = Prod.fst ∧ word.length ≤ 12 := by
  have hfiber (c : Fin 6) : fiber (fun p : Center => p.1) c = ({c} : Finset (Fin 6)) ×ˢ
      (univ : Finset (Fin 4)) := by
    ext p
    rw [fiber, mem_filter, mem_product, mem_singleton]
    simp
  have hsize (c : Fin 6) : 2 ≤ (fiber (fun p : Center => p.1) c).card := by
    simp [hfiber]
  obtain ⟨word, hw, hs, hl⟩ := greedy_solve Prod.fst state h hsize
  have hcard := Finset.card_le_univ (wrong Prod.fst state)
  rw [show Fintype.card (Fin 6 × Fin 4) = 24 by decide] at hcard
  refine ⟨word, hw, hs, ?_⟩
  omega

end Rubik
