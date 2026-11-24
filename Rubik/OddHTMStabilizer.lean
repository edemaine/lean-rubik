module

public import Rubik.OddHTM
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic

/-! Check a stabilizer chain on three-by-three sticker permutations.
The certificate consists of transverse representatives at each pivot. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

structure StabilizerLevel where
  pivot : Sticker 0
  reps : List PositionPerm

abbrev StabilizerChain := List StabilizerLevel

namespace StabilizerChain

def representatives (chain : StabilizerChain) : List PositionPerm :=
  chain.flatMap StabilizerLevel.reps

def products : StabilizerChain → Set PositionPerm
  | [] => {1}
  | level :: tail => {p | ∃ r ∈ level.reps, ∃ q ∈ products tail, r * q = p}

def generated (chain : StabilizerChain) : Subgroup PositionPerm :=
  Subgroup.closure {p | p ∈ representatives chain}

def sift : StabilizerChain → PositionPerm → Bool
  | [], p => stickerSignature p == stickerSignature 1
  | level :: tail, p =>
    match level.reps.find? (fun r => (r level.pivot).val == (p level.pivot).val) with
    | none => false
    | some r => sift tail (r⁻¹ * p)

theorem sift_sound (chain : StabilizerChain) (p : PositionPerm)
    (h : sift chain p = true) : p ∈ products chain := by
  induction chain generalizing p with
  | nil => exact Set.mem_singleton_iff.mpr (stickerSignature_inj (beq_iff_eq.mp h))
  | cons level tail ih =>
    unfold sift at h
    split at h
    · contradiction
    · rename_i r hr
      exact ⟨r, List.mem_of_find?_eq_some hr, r⁻¹ * p, ih _ h, by group⟩

def exchange (level : StabilizerLevel) (tail : StabilizerChain)
    (a : PositionPerm) (r : PositionPerm) : Bool :=
  sift (level :: tail) (a * r)

def check : StabilizerChain → Bool
  | [] => true
  | level :: tail =>
    level.reps.any (fun p => stickerSignature p == stickerSignature 1) &&
    (representatives (level :: tail)).all (fun a =>
      level.reps.all fun r => exchange level tail a r && exchange level tail a⁻¹ r) &&
    check tail

private def preserves (s : Set PositionPerm) : Subgroup PositionPerm where
  carrier := {a | (∀ p ∈ s, a * p ∈ s) ∧ (∀ p ∈ s, a⁻¹ * p ∈ s)}
  one_mem' := ⟨by simpa only [one_mul] using (fun _ h => h), by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, hai⟩ ⟨hb, hbi⟩
    exact ⟨fun p hp => by simpa only [mul_assoc] using ha _ (hb _ hp),
      fun p hp => by simpa only [mul_inv_rev, mul_assoc] using hbi _ (hai _ hp)⟩
  inv_mem' := fun ⟨ha, hai⟩ => ⟨hai, by simpa only [inv_inv] using ha⟩

theorem products_subset_generated (chain : StabilizerChain) :
    ∀ p ∈ products chain, p ∈ generated chain := by
  induction chain with
  | nil => rintro p (rfl : p = 1); exact one_mem _
  | cons level tail ih =>
    rintro p ⟨r, hr, q, hq, rfl⟩
    apply mul_mem
    · exact Subgroup.subset_closure (List.mem_append_left _ hr)
    · apply Subgroup.closure_mono (h := {p | p ∈ representatives tail}) _ (ih q hq)
      intro a ha
      exact List.mem_append_right _ ha

set_option maxHeartbeats 700000 in
theorem products_eq_generated (chain : StabilizerChain) (hc : check chain = true) :
    ∀ p, p ∈ products chain ↔ p ∈ generated chain := by
  intro p
  refine ⟨products_subset_generated chain p, ?_⟩
  induction chain generalizing p with
  | nil => simp [products, generated, representatives, Subgroup.closure_empty, Subgroup.mem_bot]
  | cons level tail ih =>
    simp only [check, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hc
    obtain ⟨⟨⟨id, hid, hid'⟩, hc⟩, ht⟩ := hc
    have hOne : (1 : PositionPerm) ∈ products (level :: tail) := by
      have h : id = 1 := stickerSignature_inj (beq_iff_eq.mp hid')
      exact ⟨1, h ▸ hid, 1, ih ht 1 (one_mem _), mul_one _⟩
    have exchange_mem {a r q : PositionPerm} (hr : sift (level :: tail) (a * r) = true)
        (hq : q ∈ products tail) :
        a * (r * q) ∈ products (level :: tail) := by
      obtain ⟨s, hsm, z, hzm, hze⟩ := sift_sound _ _ hr
      have htq : z * q ∈ products tail :=
        ih ht _ (mul_mem (products_subset_generated tail _ hzm) (products_subset_generated tail _ hq))
      exact ⟨s, hsm, z * q, htq, by rw [← mul_assoc, hze, mul_assoc]⟩
    have hg : generated (level :: tail) ≤ preserves (products (level :: tail)) := by
      rw [generated, Subgroup.closure_le]
      intro a ha
      have hgen := hc a ha
      refine ⟨?_, ?_⟩
      · rintro _ ⟨r, hr, q, hq, rfl⟩
        exact exchange_mem (hgen r hr).1 hq
      · rintro _ ⟨r, hr, q, hq, rfl⟩
        exact exchange_mem (hgen r hr).2 hq
    intro hp
    have hm := (hg hp).1 1 hOne
    rwa [mul_one] at hm

/-- Each row advertises exactly one representative for each pivot image,
and all deeper rows fix that pivot. -/
def separated : StabilizerChain → Bool
  | [] => true
  | level :: tail =>
    letI : DecidableEq (Slot 0) := fun a b => decidable_of_iff (a == b) beq_iff_eq
    @decide _ (List.nodupDecidable (level.reps.map fun p => (p level.pivot).val)) &&
      (representatives tail).all (fun p => (p level.pivot).val == level.pivot.val) &&
      separated tail

def order (chain : StabilizerChain) : ℕ :=
  (chain.map (fun level => level.reps.length)).prod

theorem products_fix {s : Sticker 0} (chain : StabilizerChain)
    (hf : ∀ g ∈ representatives chain, g s = s) {p : PositionPerm}
    (hp : p ∈ products chain) : p s = s := by
  induction chain generalizing p with
  | nil =>
    change p = 1 at hp
    subst p
    rfl
  | cons level tail ih =>
    obtain ⟨r, hr, q, hq, rfl⟩ := hp
    have hq' := ih (fun g hg => hf g (List.mem_append_right _ hg)) hq
    change r (q s) = s
    rw [hq']
    exact hf r (List.mem_append_left _ hr)

theorem order_products (chain : StabilizerChain) (hc : separated chain = true) :
    Nat.card (products chain) = order chain := by
  induction chain with
  | nil =>
    have h : Unique (products ([] : StabilizerChain)) :=
      ⟨⟨1, rfl⟩, fun ⟨_, hp⟩ => Subtype.ext hp⟩
    let _ := h
    simp [order]
  | cons level tail ih =>
    simp only [separated, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨hn, hf⟩, ht⟩ := hc
    let rep (i : Fin level.reps.length) : PositionPerm := level.reps[i.val]
    let toProduct (p : Fin level.reps.length × products tail) : products (level :: tail) :=
      ⟨rep p.1 * p.2.val, rep p.1, List.getElem_mem p.1.isLt, p.2, p.2.property, rfl⟩
    have hinj : Function.Injective toProduct := by
      intro a b he
      have hm : rep a.1 * a.2.val = rep b.1 * b.2.val := congrArg Subtype.val he
      have hq (g : products tail) : g.val level.pivot = level.pivot :=
        products_fix tail (fun p hp => Subtype.ext (beq_iff_eq.mp (hf p hp))) g.property
      have hs := congrArg (fun p : PositionPerm => (p level.pivot).val) hm
      change (rep a.1 (a.2.val level.pivot)).val =
        (rep b.1 (b.2.val level.pivot)).val at hs
      rw [hq a.2, hq b.2] at hs
      have hn' : ((level.reps.map fun p => (p level.pivot).val)[a.1.val]'(by simp)) =
          ((level.reps.map fun p => (p level.pivot).val)[b.1.val]'(by simp)) := by
        simpa only [List.getElem_map, rep] using hs
      have hab : a.1 = b.1 := Fin.ext (hn.getElem_inj.mp hn')
      refine Prod.ext hab (Subtype.ext ?_)
      rw [congrArg rep hab] at hm
      exact mul_left_cancel hm
    have hsurj : Function.Surjective toProduct := by
      rintro ⟨p, r, hr, q, hq, rfl⟩
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hr
      exact ⟨(⟨i, hi⟩, ⟨q, hq⟩), Subtype.ext (by change level.reps[i] * q = r * q; rw [he])⟩
    have he := Nat.card_congr (Equiv.ofBijective toProduct ⟨hinj, hsurj⟩).symm
    rw [he, Nat.card_prod, Nat.card_fin, ih ht]
    rfl

theorem generated_eq_closure (chain : StabilizerChain) (S : Set PositionPerm)
    (hc : check chain = true) (hin : ∀ g ∈ S, sift chain g = true)
    (hout : ∀ g ∈ representatives chain, g ∈ Subgroup.closure S) :
    Subgroup.closure S = generated chain := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    exact fun g hg => (products_eq_generated chain hc g).mp (sift_sound chain g (hin g hg))
  · rw [generated, Subgroup.closure_le]
    exact hout

/-- A successful certificate gives the exact order of the subgroup generated
by the supplied permutations once all transversal entries have certificates
in that subgroup and all its generators sift through the chain. -/
theorem order_subgroup (chain : StabilizerChain) (S : Set PositionPerm)
    (hc : check chain = true) (hsep : separated chain = true)
    (hin : ∀ g ∈ S, sift chain g = true)
    (hout : ∀ g ∈ representatives chain, g ∈ Subgroup.closure S) :
    Nat.card (Subgroup.closure S) = order chain := by
  have hp := Set.ext (products_eq_generated chain hc)
  rw [generated_eq_closure chain S hc hin hout]
  exact (congrArg (fun s : Set PositionPerm => Nat.card s) hp).symm.trans (order_products chain hsep)

theorem representatives_eq_of_image (level : StabilizerLevel)
    (hd : (level.reps.map fun p => (p level.pivot).val).Nodup)
    {p q : PositionPerm} (hp : p ∈ level.reps) (hq : q ∈ level.reps)
    (he : p level.pivot = q level.pivot) : p = q := by
  obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, hjq⟩ := List.mem_iff_getElem.mp hq
  have hij := hd.getElem_inj.mp
    (show ((level.reps.map fun p => (p level.pivot).val)[i]'(by simp [hi])) =
      ((level.reps.map fun p => (p level.pivot).val)[j]'(by simp [hj])) by
      simp only [List.getElem_map, hip, hjq, he])
  subst j
  exact hip.symm.trans hjq

/-- Fixing the first pivots forces the corresponding digits to be identity,
so the element is represented by the tail of the chain. -/
theorem products_drop_of_fixes (n : ℕ) (chain : StabilizerChain) (p : PositionPerm)
    (hc : check chain = true) (hd : separated chain = true)
    (hp : p ∈ products chain) (hf : ∀ row ∈ chain.take n, p row.pivot = row.pivot) :
    p ∈ products (chain.drop n) := by
  induction n generalizing chain p with
  | zero => exact hp
  | succ n ih =>
    cases chain with
    | nil => exact hp
    | cons level tail =>
      simp only [check, Bool.and_eq_true, List.any_eq_true] at hc
      simp only [separated, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
      obtain ⟨⟨⟨e, he, hei⟩, _⟩, hc⟩ := hc
      obtain ⟨⟨hn, hfix⟩, hd⟩ := hd
      obtain ⟨r, hr, q, hq, rfl⟩ := hp
      have heq : e = 1 := stickerSignature_inj (beq_iff_eq.mp hei)
      have hpivot := hf level (by simp)
      have hqfix := products_fix tail (fun g hg => Subtype.ext (beq_iff_eq.mp (hfix g hg))) hq
      change r (q level.pivot) = level.pivot at hpivot
      rw [hqfix] at hpivot
      have hrone : r = 1 := representatives_eq_of_image level hn hr (heq ▸ he) hpivot
      subst r
      simp only [one_mul] at hf ⊢
      exact ih tail q hc hd hq (fun row hm => hf row (List.mem_cons_of_mem _ hm))

end StabilizerChain
end Rubik.Cube.Odd.HTM
