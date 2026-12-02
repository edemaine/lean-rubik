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

end Rubik.Cube.Slotnet61.Lookahead
