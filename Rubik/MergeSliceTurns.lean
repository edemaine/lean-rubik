module

public import Rubik.Batch
import Mathlib.Tactic

/-! Adjacent turns of a single slice can be merged without changing the action. -/

@[expose] public section

namespace Rubik.Cube

def quarterCount : Angle → ℕ
  | .positive => 1
  | .half => 2
  | .negative => 3

def mergeAngles (a b : Angle) : Option Angle :=
  match (quarterCount a + quarterCount b) % 4 with
  | 1 => some .positive
  | 2 => some .half
  | 3 => some .negative
  | _ => none

def mergeSliceStep (acc : List (Move 2)) (move : Move 2) : List (Move 2) :=
  match acc with
  | [] => [move]
  | head :: rest =>
    if move.1 = head.1 ∧ move.2.1 = head.2.1 then
      match mergeAngles head.2.2 move.2.2 with
      | some angle => (move.1, move.2.1, angle) :: rest
      | none => rest
    else move :: acc

/-- Merge successive turns of the same slice. -/
def mergeSliceTurns (w : List (Move 2)) : List (Move 2) :=
  (w.foldl mergeSliceStep []).reverse

private theorem quarter_pow_four {m : Nat} (a : Axis) (c : Coord m) : quarter a c ^ 4 = 1 := by
  apply Equiv.ext
  intro s
  exact rotateLayer_four a c s

private theorem turn_eq_pow {m : Nat} (a : Axis) (c : Coord m) (θ : Angle) :
    permutation (a, c, θ) = quarter a c ^ quarterCount θ := by
  cases θ with
  | positive => simp [permutation, quarterCount]
  | half => simp [permutation, quarterCount, pow_two]
  | negative =>
    change (quarter a c)⁻¹ = quarter a c ^ 3
    calc
      (quarter a c)⁻¹ = (quarter a c)⁻¹ * quarter a c ^ 4 := by rw [quarter_pow_four, mul_one]
      _ = _ := by rw [show (4 : Nat) = 1 + 3 by decide, pow_add, pow_one, ← mul_assoc,
        inv_mul_cancel, one_mul]

private theorem turn_merge {m : Nat} (a : Axis) (c : Coord m) (θ φ : Angle) :
    (match mergeAngles θ φ with
      | none => 1
      | some angle => permutation (a, c, angle)) = permutation (a, c, θ) * permutation (a, c, φ) := by
  rw [turn_eq_pow a c θ, turn_eq_pow a c φ, ← pow_add]
  let n := quarterCount θ + quarterCount φ
  have hpow : quarter a c ^ n = quarter a c ^ (n % 4) := by
    calc
      quarter a c ^ n = quarter a c ^ (n % 4 + 4 * (n / 4)) :=
        congrArg (fun exponent => quarter a c ^ exponent) (Nat.mod_add_div n 4).symm
      _ = _ := by rw [pow_add, pow_mul, quarter_pow_four, one_pow, mul_one]
  change _ = quarter a c ^ n
  rw [hpow]
  cases θ <;> cases φ <;> simp [n, mergeAngles, quarterCount, turn_eq_pow]

private def sliceAction {m : Nat} (f : Fin 3 → Option (Fin (m + 1)))
    (v : Move 2) : Equiv.Perm (Sticker m) :=
  match f v.2.1.1 with
  | none => 1
  | some d => permutation (v.1, (d, v.2.1.2), v.2.2)

private theorem sliceAction_merge {m : Nat} (f : Fin 3 → Option (Fin (m + 1)))
    (a : Axis) (c : Coord 2) (φ θ : Angle) :
    (match mergeAngles φ θ with
      | none => 1
      | some angle => sliceAction f (a, c, angle)) =
      sliceAction f (a, c, θ) * sliceAction f (a, c, φ) := by
  have hcomm : mergeAngles θ φ = mergeAngles φ θ := by
    simp only [mergeAngles, Nat.add_comm (quarterCount θ) (quarterCount φ)]
  rcases c with ⟨c, side⟩
  cases h : f c with
  | none =>
    cases mergeAngles φ θ <;> simp [sliceAction, h]
  | some d =>
    have hm := turn_merge a (d, side) θ φ
    rw [hcomm] at hm
    cases he : mergeAngles φ θ <;> simpa [sliceAction, h, he] using hm

private theorem eval_mergeSliceStep {m : Nat} (f : Fin 3 → Option (Fin (m + 1)))
    (acc : List (Move 2)) (t : Move 2) :
    eval (sliceAction f) (mergeSliceStep acc t).reverse =
      sliceAction f t * eval (sliceAction f) acc.reverse := by
  cases acc with
  | nil => simp [mergeSliceStep, eval_nil, eval_singleton]
  | cons head rest =>
    rcases head with ⟨a, c, φ⟩
    rcases t with ⟨b, d, θ⟩
    by_cases h : b = a ∧ d = c
    · obtain ⟨haxis, hdepth⟩ := h
      subst b
      subst d
      have hmerge := sliceAction_merge f a c φ θ
      cases he : mergeAngles φ θ <;> {
        simp only [mergeSliceStep, true_and, ite_true, he, List.reverse_cons,
          eval_append, eval_singleton, ← mul_assoc]
        simp only [he] at hmerge
        simp [← hmerge]
      }
    · simp [mergeSliceStep, h, List.reverse_cons, eval_append, eval_cons, eval_nil, mul_assoc]

private theorem eval_mergeSliceTurns_partial {m : Nat} (f : Fin 3 → Option (Fin (m + 1)))
    (w : List (Move 2)) :
    eval (sliceAction f) (mergeSliceTurns w) = eval (sliceAction f) w := by
  have h (word acc : List (Move 2)) :
      eval (sliceAction f) (word.foldl mergeSliceStep acc).reverse =
        eval (sliceAction f) word * eval (sliceAction f) acc.reverse := by
    induction word generalizing acc with
    | nil => simp [eval_nil]
    | cons t rest ih =>
      simp only [List.foldl_cons, ih, eval_mergeSliceStep, eval_cons, mul_assoc]
  simpa [mergeSliceTurns, eval_nil] using h w []

/-- Merging turns preserves the action even when reference depths are reassigned. -/
theorem eval_mergeSliceTurns {m : Nat} (f : Fin 3 → Fin (m + 1)) (w : List (Move 2)) :
    eval (permutation ∘ mapMove f) (mergeSliceTurns w) = eval (permutation ∘ mapMove f) w :=
  eval_mergeSliceTurns_partial (some ∘ f) w

private theorem eval_batchWord_sliceAction {m : Nat} (rows cols : List (Fin (m + 1)))
    (hr : rows.length ≤ 1) (hc : cols.length ≤ 1) (w : List (Move 2)) :
    eval permutation (batchWord rows cols w) =
      eval (sliceAction (fun d => (depthsFor rows cols d).head?)) w := by
  have h (v : Move 2) : eval permutation (expandReferenceTurn rows cols v) =
      sliceAction (fun d => (depthsFor rows cols d).head?) v := by
    have hd : (depthsFor rows cols v.2.1.1).length ≤ 1 := by
      rcases v with ⟨a, ⟨d, b⟩, q⟩
      fin_cases d <;> simp [depthsFor, hr, hc]
    unfold expandReferenceTurn sliceAction
    cases hs : depthsFor rows cols v.2.1.1 with
    | nil => simp [layerWord, hs]
    | cons d ds =>
      have hds : ds = [] := by
        rw [hs, List.length_cons] at hd
        exact List.length_eq_zero_iff.mp (by omega)
      simp [hds, layerWord, hs]
  induction w with
  | nil => rfl
  | cons v w ih =>
    simp only [batchWord, List.flatMap_cons] at ih ⊢
    rw [eval_append, eval_cons, h, ih]

/-- The normalization preserves a batch whenever each reference label is
omitted or assigned to a single physical layer. -/
theorem eval_batchWord_mergeSliceTurns {m : Nat} (rows cols : List (Fin (m + 1)))
    (hr : rows.length ≤ 1) (hc : cols.length ≤ 1) (w : List (Move 2)) :
    eval permutation (batchWord rows cols (mergeSliceTurns w)) =
      eval permutation (batchWord rows cols w) := by
  rw [eval_batchWord_sliceAction _ _ hr hc, eval_mergeSliceTurns_partial,
    ← eval_batchWord_sliceAction _ _ hr hc]

end Rubik.Cube
