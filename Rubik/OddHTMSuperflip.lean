module

public import Rubik.OddHTMEdgeModel
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-! The action of the published superflip word and constraints on matching it. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.EdgeEleven

/-- The twenty-turn superflip sequence from the [cube diameter computation](https://www.cube20.org/). -/
def superflip : List Turn :=
  [((.x, true), .negative), ((.x, false), .positive), ((.y, true), .half),
   ((.z, true), .negative), ((.y, true), .positive), ((.y, false), .positive),
   ((.z, true), .half), ((.x, true), .half), ((.z, false), .half),
   ((.x, false), .positive), ((.y, true), .half), ((.z, true), .positive),
   ((.z, false), .negative), ((.y, true), .negative), ((.x, true), .half),
   ((.y, false), .positive), ((.z, true), .half), ((.y, true), .negative),
   ((.x, true), .half), ((.y, true), .negative)]

set_option maxRecDepth 4096 in
private theorem superflip_checked :
    (edgeStickers.all fun e =>
      (eval action superflip (edgeSticker e)).val == (edgeSticker (e.1, e.2 + 1)).val) = true := by
  decide +kernel

theorem superflip_edges (e : EdgeSticker) :
    eval action superflip (edgeSticker e) = edgeSticker (e.1, e.2 + 1) :=
  Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp superflip_checked e (mem_edgeStickers e)))

/-- The quarter turns about the given axis, counted with either direction. -/
def quarterOn (a : Axis) (t : Turn) : Bool :=
  decide (t.1.1 = a ∧ t.2 ≠ Angle.half)

private def nonHalf (t : Turn) : Bool := decide (t.2 ≠ Angle.half)

/-- Change the orientation convention so that only quarter turns about the
specified axis flip the edges they move. -/
def orientationMask : Axis → Nat
  | .x => 0
  | .y => 0x606
  | .z => 0xf0

def gauge (axis : Axis) (i : EdgeIndex) : EdgeOrientation :=
  if (orientationMask axis).testBit i.val then 1 else 0

private def reframed (r : Axis) (a : EdgeAction) (i : EdgeIndex) : EdgeOrientation :=
  a.flip i + gauge r i + gauge r (a.piece i)

private def flipWeight (r : Axis) (a : EdgeAction) : Nat := ∑ i : EdgeIndex, (reframed r a i).val

private theorem orientation_self_add (x : EdgeOrientation) : x + x = 0 := by
  fin_cases x <;> decide +kernel

private theorem orientationAdd_le (x y : EdgeOrientation) : (x + y).val ≤ x.val + y.val := by
  fin_cases x <;> fin_cases y <;> decide +kernel

private theorem reframed_comp (r : Axis) (a b : EdgeAction) (i : EdgeIndex) :
    reframed r (a.comp b) i = reframed r b i + reframed r a (b.piece i) := by
  simp only [reframed, EdgeAction.comp, Equiv.Perm.mul_apply]
  symm
  rw [show b.flip i + gauge r i + gauge r (b.piece i) +
      (a.flip (b.piece i) + gauge r (b.piece i) + gauge r (a.piece (b.piece i))) =
      (b.flip i + a.flip (b.piece i) + gauge r i + gauge r (a.piece (b.piece i))) +
        (gauge r (b.piece i) + gauge r (b.piece i)) by abel, orientation_self_add, add_zero]

private theorem flipWeight_comp (r : Axis) (a b : EdgeAction) :
    flipWeight r (a.comp b) ≤ flipWeight r a + flipWeight r b := by
  calc
    _ ≤ ∑ i : EdgeIndex, ((reframed r b i).val + (reframed r a (b.piece i)).val) :=
      Finset.sum_le_sum fun i _ => reframed_comp r a b i ▸ orientationAdd_le _ _
    _ = _ := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp b.piece (fun i => (reframed r a i).val)]
      exact Nat.add_comm _ _

set_option maxRecDepth 8192 in
private theorem generatorFlipWeight (r : Axis) (t : Turn) :
    flipWeight r (generatorEdgeAction t) = if quarterOn r t then 4 else 0 := by
  rcases t with ⟨⟨a, b⟩, θ⟩
  cases r <;> cases a <;> cases b <;> cases θ <;> decide +kernel

private theorem wordFlipWeight_le (r : Axis) (w : List Turn) :
    flipWeight r (wordEdgeAction w) ≤ 4 * w.countP (quarterOn r) := by
  induction w with
  | nil =>
    simp only [wordEdgeAction, List.countP_nil, Nat.mul_zero, Nat.le_zero]
    simp [flipWeight, reframed, EdgeAction.id, orientation_self_add]
  | cons t w ih =>
    rw [wordEdgeAction, List.countP_cons]
    have h := flipWeight_comp r (wordEdgeAction w) (generatorEdgeAction t)
    rw [generatorFlipWeight] at h
    cases hq : quarterOn r t <;>
      simp only [hq, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at h ⊢ <;> omega

private theorem action_matches_superflip {w : List Turn}
    (h : ∀ e : EdgeSticker, eval action w (edgeSticker e) = eval action superflip (edgeSticker e))
    (i : EdgeIndex) : (wordEdgeAction w).onSticker (i, 0) = (i, 1) := by
  have he := (wordEdgeAction_apply w (i, 0)).trans ((h (i, 0)).trans (superflip_edges (i, 0)))
  exact (show Function.LeftInverse edgeCode edgeSticker from edgeCode_sticker).injective he

private theorem weight_superflip (r : Axis) {w : List Turn}
    (h : ∀ e : EdgeSticker, eval action w (edgeSticker e) = eval action superflip (edgeSticker e)) :
    flipWeight r (wordEdgeAction w) = 12 := by
  have hp (i : EdgeIndex) : (wordEdgeAction w).piece i = i :=
    congrArg Prod.fst (action_matches_superflip h i)
  have hf (i : EdgeIndex) : (wordEdgeAction w).flip i = 1 := by
    simpa only [EdgeAction.onSticker, zero_add] using congrArg Prod.snd (action_matches_superflip h i)
  simp only [flipWeight, reframed, hp, hf, add_assoc, orientation_self_add, add_zero]
  decide +kernel

private theorem quarterOn_ge_three (r : Axis) {w : List Turn}
    (h : ∀ e : EdgeSticker, eval action w (edgeSticker e) = eval action superflip (edgeSticker e)) :
    3 ≤ w.countP (quarterOn r) := by
  have hcount := wordFlipWeight_le r w
  rw [weight_superflip r h] at hcount
  omega

set_option maxRecDepth 8192 in
private theorem generatorSign (t : Turn) :
    Equiv.Perm.sign (generatorEdgeAction t).piece = if nonHalf t then -1 else 1 := by
  rcases t with ⟨⟨a, b⟩, θ⟩
  cases a <;> cases b <;> cases θ <;> decide +kernel

private theorem word_sign (w : List Turn) :
    Equiv.Perm.sign (wordEdgeAction w).piece = (-1 : ℤˣ) ^ (w.countP nonHalf) := by
  induction w with
  | nil => simp [wordEdgeAction, EdgeAction.id]
  | cons t w ih =>
    rw [wordEdgeAction, EdgeAction.comp, map_mul, ih, generatorSign, List.countP_cons]
    cases h : nonHalf t <;> simp [pow_succ]

private theorem even_quarter_count {w : List Turn}
    (h : ∀ e : EdgeSticker, eval action w (edgeSticker e) = eval action superflip (edgeSticker e)) :
    Even (w.countP nonHalf) := by
  have hp : (wordEdgeAction w).piece = 1 :=
    Equiv.ext fun i => congrArg Prod.fst (action_matches_superflip h i)
  have hs := word_sign w
  rw [hp, map_one] at hs
  by_contra hodd
  have hr : w.countP nonHalf = 2 * (w.countP nonHalf / 2) + 1 := by
    have hn : w.countP nonHalf % 2 ≠ 0 := fun e => hodd (Nat.even_iff.mpr e)
    omega
  rw [hr, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hs
  exact (by decide : (1 : ℤˣ) ≠ -1) hs

private theorem quarter_count_partition (w : List Turn) :
    w.countP nonHalf = w.countP (quarterOn .x) + w.countP (quarterOn .y) + w.countP (quarterOn .z) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rcases t with ⟨⟨a, b⟩, θ⟩
    cases a <;> cases θ <;> simp [nonHalf, quarterOn, ih] <;> omega

private theorem half_count_partition (w : List Turn) :
    w.length = w.countP nonHalf + w.countP (fun t => t.2 == Angle.half) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rcases t with ⟨⟨a, b⟩, θ⟩
    cases θ <;> simp [nonHalf] <;> omega

/-- Any match of length at most eleven uses four quarter turns about one
axis, three about each other axis, and at most one half turn. -/
theorem superflip_turn_counts {w : List Turn} (hlen : w.length ≤ 11)
    (h : ∀ e : EdgeSticker, eval action w (edgeSticker e) = eval action superflip (edgeSticker e)) :
    let x := w.countP (quarterOn .x)
    let y := w.countP (quarterOn .y)
    let z := w.countP (quarterOn .z)
    ((x = 4 ∧ y = 3 ∧ z = 3) ∨ (x = 3 ∧ y = 4 ∧ z = 3) ∨
      (x = 3 ∧ y = 3 ∧ z = 4)) ∧ w.countP (fun t => t.2 == Angle.half) ≤ 1 := by
  dsimp only
  have hx := quarterOn_ge_three .x h
  have hy := quarterOn_ge_three .y h
  have hz := quarterOn_ge_three .z h
  have hsum := quarter_count_partition w
  have htot := half_count_partition w
  have hmod := Nat.even_iff.mp (even_quarter_count h)
  omega

/-- The orientation change in the chosen frame along a tracked edge. -/
def frameValue (r : Axis) (i : EdgeIndex) (image : EdgeSticker) : Nat :=
  (image.2 + gauge r i + gauge r image.1).val

private theorem edgeAction_eq (a b : EdgeAction) (hp : a.piece = b.piece)
    (hf : a.flip = b.flip) : a = b := by
  rcases a with ⟨p, f, ha⟩
  rcases b with ⟨q, g, hb⟩
  change p = q at hp
  change f = g at hf
  subst q g
  rfl

private theorem wordEdgeAction_append (u v : List Turn) :
    wordEdgeAction (u ++ v) = (wordEdgeAction v).comp (wordEdgeAction u) := by
  let a := wordEdgeAction (u ++ v)
  let b := (wordEdgeAction v).comp (wordEdgeAction u)
  have h (i : EdgeIndex) : a.onSticker (i, 0) = b.onSticker (i, 0) := by
    apply (show Function.LeftInverse edgeCode edgeSticker from edgeCode_sticker).injective
    simp only [a, b, wordEdgeAction_apply, eval_append, EdgeAction.comp_apply, Equiv.Perm.mul_apply]
  have hp : a.piece = b.piece := Equiv.ext fun i => congrArg Prod.fst (h i)
  have hf : a.flip = b.flip := funext fun i => by
    simpa only [EdgeAction.onSticker, zero_add] using congrArg Prod.snd (h i)
  exact edgeAction_eq a b hp hf

/-- The prefix's current orientation weight bounds the remaining quarter turns. -/
theorem remaining_quarter_count (r : Axis) (u v : List Turn)
    (h : ∀ e : EdgeSticker, eval action (u ++ v) (edgeSticker e) =
      eval action superflip (edgeSticker e)) :
    12 ≤ (∑ i : EdgeIndex, frameValue r i ((wordEdgeAction u).onSticker (i, 0))) +
      4 * v.countP (quarterOn r) := by
  have he := weight_superflip r h
  rw [wordEdgeAction_append] at he
  have hm := flipWeight_comp r (wordEdgeAction v) (wordEdgeAction u)
  rw [he] at hm
  have hn := wordFlipWeight_le r v
  have hsum : (∑ i : EdgeIndex, frameValue r i ((wordEdgeAction u).onSticker (i, 0))) =
      flipWeight r (wordEdgeAction u) := by
    simp only [frameValue, EdgeAction.onSticker, zero_add, flipWeight, reframed]
  rw [hsum]
  omega

end Rubik.Cube.Odd.HTM.EdgeEleven
