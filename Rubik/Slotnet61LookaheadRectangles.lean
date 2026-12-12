module

public import Rubik.Slotnet61LookaheadJointCover
import Mathlib.Tactic

/-! Count joint selections by rectangles of first palettes and input tail masks.
For a fixed first splitter, the finisher choices depend on the first palette,
and the tail mask changes by a permutation independent of that palette. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset

abbrev FirstMask := Fin firstPacketSize
abbrev Palette := Fin paletteSize

structure RectangularPolicy (R G : Type) where
  classify : FirstMask → Palette → G
  selected : FirstMask → G → R → CoarseTail → Bool
  pick : JointKey → R
  pick_ok : ∀ k, selected k.1.2 (classify k.1.2 k.1.1) (pick k) k.2 = true
  route : (k : FirstKey) → R → FirstRoute k
  output : FirstMask → R → CoarseTail → CoarseTail
  output_ok : ∀ (k : JointKey) (r : R),
    tailOrdinal ((route k.1 r).remaining (tailReference k.2)) = output k.1.2 r k.2
  second : Fin paletteSize → List Nat
  second_ok : ∀ j, secondPacketCheck j.val (second j) = true

def RectangularPolicy.cover {R G : Type} (p : RectangularPolicy R G) : JointCover R :=
  ⟨fun r k => p.selected k.1.2 (p.classify k.1.2 k.1.1) r k.2, p.pick, p.pick_ok,
    fun k r => p.route k.1 r, p.second, p.second_ok⟩

private theorem sum_by_class {A G : Type} [Fintype A] [Fintype G] [DecidableEq G]
    (cls : A → G) (test : A → Bool) (weight : G → Nat) :
    (∑ j : A, if test j then weight (cls j) else 0) =
      ∑ g : G, ((univ.filter fun j => test j).filter fun j => cls j = g).card * weight g := by
  rw [← sum_filter]
  rw [← sum_fiberwise_of_maps_to (g := cls) (t := univ) (fun _ _ => mem_univ _)
    (f := fun j => weight (cls j))]
  apply sum_congr rfl
  intro g _
  apply sum_const_nat
  intro j hj
  exact congrArg weight (mem_filter.mp hj).2

def RectangularPolicy.branch {R G : Type} (p : RectangularPolicy R G)
    (stage : Nat) (complement : Bool) (x : FirstMask) (r : R) (j : Palette) : Bool :=
  ((p.route (j, x) r).firstWord[stage]?.getD false) ^^ complement

theorem RectangularPolicy.first_rectangle_count {R G : Type} [Fintype G] [DecidableEq G]
    (p : RectangularPolicy R G) (r : R) (stage : Nat) (complement : Bool) :
    (univ.filter fun k => p.cover.marked r k &&
      ((p.cover.route k r).firstWord[stage]?.getD false ^^ complement)).card =
      ∑ x : FirstMask, ∑ g : G,
        ((univ.filter (fun j => p.branch stage complement x r j)).filter fun j => p.classify x j = g).card *
          (univ.filter (fun h => p.selected x g r h)).card := by
  rw [card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro x _
  let weight (g : G) := (univ.filter (fun h => p.selected x g r h)).card
  rw [← sum_by_class (p.classify x) (p.branch stage complement x r) weight]
  apply sum_congr rfl
  intro j _
  change (∑ h : CoarseTail, if p.selected x (p.classify x j) r h &&
    p.branch stage complement x r j then 1 else 0) =
    if p.branch stage complement x r j then weight (p.classify x j) else 0
  cases p.branch stage complement x r j
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, sum_const_zero]
  · simp only [Bool.and_true, ↓reduceIte, weight, card_filter]

theorem RectangularPolicy.tail_rectangle_count {R G : Type} [Fintype G] [DecidableEq G]
    (p : RectangularPolicy R G) (r : R) (stage : Nat) (complement : Bool) :
    (∑ k : JointKey, if p.cover.marked r k then
      p.cover.table.tailCount stage complement (p.cover.nextMask r k) else 0) =
      ∑ x : FirstMask, ∑ g : G,
        (univ.filter fun j => p.classify x j = g).card *
          (∑ h : CoarseTail, if p.selected x g r h then
            p.cover.table.tailCount stage complement (p.output x r h) else 0) := by
  have hnext (k : JointKey) : p.cover.nextMask r k = p.output k.1.2 r k.2 := p.output_ok k r
  simp only [hnext]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro x _
  let weight (g : G) := ∑ h : CoarseTail, if p.selected x g r h then
    p.cover.table.tailCount stage complement (p.output x r h) else 0
  change (∑ j : Palette, weight (p.classify x j)) =
    ∑ g : G, (univ.filter fun j => p.classify x j = g).card * weight g
  have h := sum_by_class (p.classify x) (fun _ => true) weight
  simpa only [Bool.true_eq, ↓reduceIte, filter_true] using h

/-- If a proposal succeeds whenever three independent palette conditions hold,
subtracting the earlier proposal requires only the three pairwise overlaps. -/
theorem rectangle_sdiff_card {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (a b : Finset A) (c d : Finset B) (e f : Finset C) :
    ((a ×ˢ (c ×ˢ e)) \ (b ×ˢ (d ×ˢ f))).card =
      a.card * (c.card * e.card) - (a ∩ b).card * ((c ∩ d).card * (e ∩ f).card) := by
  have h : (b ×ˢ (d ×ˢ f)) ∩ (a ×ˢ (c ×ˢ e)) =
      (a ∩ b) ×ˢ ((c ∩ d) ×ˢ (e ∩ f)) := by
    ext ⟨x,y,z⟩
    simp only [mem_inter, mem_product]
    tauto
  rw [card_sdiff, h]
  simp only [card_product]

private theorem card_good_inter (a b : Finset (Fin 70)) (ha : a.card = 6) (hb : b.card = 6) :
    (aᶜ ∩ bᶜ).card = 58 + (a ∩ b).card := by
  have h : aᶜ ∩ bᶜ = (a ∪ b)ᶜ := by ext x; simp
  rw [h, card_compl, Fintype.card_fin]
  have he := card_inter_add_card_union a b
  omega

/-- With six excluded palettes per finisher, selecting the second route when it
passes all three finishers and the first route fails depends on three integers. -/
theorem second_choice_card (a b c d e f : Finset (Fin 70))
    (ha : a.card = 6) (hb : b.card = 6) (hc : c.card = 6)
    (hd : d.card = 6) (he : e.card = 6) (hf : f.card = 6) :
    ((bᶜ ×ˢ (dᶜ ×ˢ fᶜ)) \ (aᶜ ×ˢ (cᶜ ×ˢ eᶜ))).card =
      64 ^ 3 - (58 + (b ∩ a).card) * ((58 + (d ∩ c).card) * (58 + (f ∩ e).card)) := by
  rw [rectangle_sdiff_card, card_good_inter b a hb ha,
    card_good_inter d c hd hc, card_good_inter f e hf he]
  simp [card_compl, hb, hd, hf]

/-- After a fallback to the first route, a finisher fails only on its own first
bad set with the second route's entire good rectangle removed. -/
theorem fallback_first_finisher_card (a b d f : Finset (Fin 70))
    (ha : a.card = 6) (hd : d.card = 6) (hf : f.card = 6) :
    ((a ×ˢ (univ ×ˢ univ)) \ (bᶜ ×ˢ (dᶜ ×ˢ fᶜ))).card =
      6 * (70 * 70) - (6 - (a ∩ b).card) * (64 * 64) := by
  have hab : a ∩ bᶜ = a \ b := by ext x; simp
  rw [rectangle_sdiff_card, hab, card_sdiff, inter_comm b a]
  simp [ha, hd, hf, card_compl]

/-- The preferred first decision is on for the first finisher and off for the
other two. With that decision fixed, exactly sixty-four palettes are sortable. -/
theorem preferred_finisher_count (g : Fin 3) :
    ((BitVec.ofNat 256 (TwoOptionNetwork.binaryReachable
      ((fun _ => ((refinedFinish g).headD (fun _ => [])) (g == 0)) :: (refinedFinish g).tail)
      15#8)).cpop).toNat = 64 := by
  fin_cases g <;> decide +kernel

end Rubik.Cube.Slotnet61.Lookahead
