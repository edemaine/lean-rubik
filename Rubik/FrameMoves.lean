module

public import Rubik.Batch
import Mathlib.Tactic

/-! Conjugating slice turns by rigid rotations of the cube. -/

@[expose] public section

namespace Rubik.Cube

def rotateSticker {m : Nat} (a : Axis) (s : Sticker m) : Sticker m :=
  ⟨rotateSlot a s.val, onSurface_rotate a s.property⟩

@[simp] theorem rotateSticker_four {m : Nat} (a : Axis) (s : Sticker m) :
    rotateSticker a (rotateSticker a (rotateSticker a (rotateSticker a s))) = s :=
  Subtype.ext (rotateSlot_four a s.val)

/-- A rigid positive quarter turn changes the frame of every sticker. -/
def frameQuarter {m : Nat} (a : Axis) : Equiv.Perm (Sticker m) where
  toFun := rotateSticker a
  invFun s := rotateSticker a (rotateSticker a (rotateSticker a s))
  left_inv := rotateSticker_four a
  right_inv := rotateSticker_four a

/-- Reorient the axis, slice, and direction in a new frame. -/
def rotateMove {m : Nat} (a : Axis) (u : Move m) : Move m :=
  let dest := rotateFace a (u.1, u.2.1.2)
  (dest.1, (u.2.1.1, dest.2), if dest.2 = u.2.1.2 then u.2.2 else (inverse u).2.2)

private theorem frameQuarter_val {m : Nat} (r : Axis) (s : Sticker m) :
    (frameQuarter r s).val = rotateSlot r s.val := rfl

private theorem quarter_val {m : Nat} (a : Axis) (c : Coord m) (s : Sticker m) :
    (quarter a c s).val =
      if coordinate a s.val.1 = c then rotateSlot a s.val else s.val := by
  change (rotateLayer a c s).val = _
  by_cases h : coordinate a s.val.1 = c <;> simp [rotateLayer, h]

private theorem quarter_inv_val {m : Nat} (a : Axis) (c : Coord m) (s : Sticker m) :
    ((quarter a c).symm s).val =
      if coordinate a s.val.1 = c then
        rotateSlot a (rotateSlot a (rotateSlot a s.val))
      else s.val := by
  change (rotateLayer a c (rotateLayer a c (rotateLayer a c s))).val = _
  by_cases h : coordinate a s.val.1 = c <;> simp [rotateLayer, h]

private theorem frameQuarter_positive {m : Nat} (r a : Axis) (c : Coord m) (s : Sticker m) :
    frameQuarter r (quarter a c s) =
      permutation (rotateMove r (a, c, .positive)) (frameQuarter r s) := by
  apply Subtype.ext
  rcases c with ⟨d, side⟩
  rcases s with ⟨⟨⟨x, y, z⟩, b, normal⟩, hs⟩
  by_cases h : coordinate a (x, y, z) = (d, side) <;>
    cases r <;> cases a <;> cases b <;>
    simp only [coordinate, Prod.ext_iff] at h <;>
    simp [frameQuarter_val, rotateMove, permutation, inverse, quarter_val, quarter_inv_val,
      rotateSlot, rotatePosition, rotateFace, coordinate, reflect, Prod.ext_iff, h]

private theorem frameQuarter_positive_mul {m : Nat} (r a : Axis) (c : Coord m) :
    frameQuarter r * quarter a c =
      permutation (rotateMove r (a, c, .positive)) * frameQuarter r := by
  apply Equiv.ext
  intro s
  exact frameQuarter_positive r a c s

private theorem rotateMove_inv {m : Nat} (r : Axis) (u : Move m) :
    rotateMove r (inverse u) = inverse (rotateMove r u) := by
  rcases u with ⟨a, ⟨d, side⟩, angle⟩
  cases r <;> cases a <;> cases side <;> cases angle <;> rfl

private theorem rotateMove_half {m : Nat} (r a : Axis) (c : Coord m) :
    permutation (rotateMove r (a, c, .half)) =
      permutation (rotateMove r (a, c, .positive)) ^ 2 := by
  rcases c with ⟨d, side⟩
  have h (axis : Axis) (coord : Coord m) : quarter axis coord ^ 4 = 1 := by
    apply Equiv.ext
    intro s
    exact rotateLayer_four axis coord s
  have hinv (axis : Axis) (coord : Coord m) :
      ((quarter axis coord)⁻¹) ^ 2 = quarter axis coord ^ 2 := by
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_add, h]
  cases r <;> cases a <;> cases side <;>
    simp [rotateMove, rotateFace, permutation, inverse, hinv, pow_two]

/-- Slice evaluation commutes with a rigid change of frame. -/
theorem frameQuarter_turn {m : Nat} (r : Axis) (u : Move m) :
    frameQuarter r * permutation u =
      permutation (rotateMove r u) * frameQuarter r := by
  rcases u with ⟨a, c, angle⟩
  have h := frameQuarter_positive_mul r a c
  cases angle with
  | positive => exact h
  | negative =>
    rw [show (a, c, Angle.negative) = inverse (a, c, .positive) by rfl, rotateMove_inv,
      inverse_perm, inverse_perm]
    let p := permutation (rotateMove r (a, c, .positive))
    change frameQuarter r * (quarter a c)⁻¹ = p⁻¹ * frameQuarter r
    calc
      _ = p⁻¹ * (p * frameQuarter r) * (quarter a c)⁻¹ := by group
      _ = _ := by
        rw [show p * frameQuarter r = frameQuarter r * quarter a c from h.symm]
        group
  | half =>
    rw [rotateMove_half, pow_two]
    change frameQuarter r * (quarter a c * quarter a c) = _
    rw [← mul_assoc, h, mul_assoc, h, ← mul_assoc]

/-- Rotate the cube successively around the axes in the given word. -/
def frameWord {m : Nat} (axes : List Axis) : Equiv.Perm (Sticker m) := eval frameQuarter axes

/-- Send a turn to its conjugate under the corresponding rigid rotation. -/
def rotateMoveWord {m : Nat} (axes : List Axis) (u : Move m) : Move m :=
  axes.foldl (fun v r => rotateMove r v) u

theorem frameWord_turn {m : Nat} (axes : List Axis) (u : Move m) :
    frameWord axes * permutation u =
      permutation (rotateMoveWord axes u) * frameWord axes := by
  induction axes generalizing u with
  | nil => simp [frameWord, rotateMoveWord]
  | cons r axes ih =>
    simp only [frameWord, eval_cons, rotateMoveWord, List.foldl_cons] at *
    rw [mul_assoc, frameQuarter_turn, ← mul_assoc, ih, mul_assoc]

/-- Reorienting the turns of a word conjugates its sticker permutation. -/
theorem frameWord_eval {m : Nat} (axes : List Axis) (word : List (Move m)) :
    frameWord axes * eval permutation word =
      eval permutation (word.map (rotateMoveWord axes)) * frameWord axes := by
  induction word with
  | nil => simp
  | cons u word ih =>
    rw [List.map_cons, eval_cons, eval_cons, ← mul_assoc, ih, mul_assoc, frameWord_turn, ← mul_assoc]

private theorem rotateMove_expandReferenceTurn {m : Nat} (r : Axis)
    (rows cols : List (Fin (m + 1))) (u : Move 2) :
    (expandReferenceTurn rows cols u).map (rotateMove r) =
      expandReferenceTurn rows cols (rotateMove r u) := by
  rcases u with ⟨a, ⟨d, side⟩, angle⟩
  cases angle <;> simp only [expandReferenceTurn, layerWord, List.map_map] <;> rfl

private theorem rotateMoveWord_expandReferenceTurn {m : Nat} (axes : List Axis)
    (rows cols : List (Fin (m + 1))) (u : Move 2) :
    (expandReferenceTurn rows cols u).map (rotateMoveWord axes) =
      expandReferenceTurn rows cols (rotateMoveWord axes u) := by
  induction axes generalizing u with
  | nil => exact List.map_id _
  | cons r axes ih =>
    change (expandReferenceTurn rows cols u).map (rotateMoveWord axes ∘ rotateMove r) = _
    rw [← List.map_map, rotateMove_expandReferenceTurn, ih]
    rfl

/-- Rigidity also holds after copying the two depth labels onto lists of slices. -/
theorem frameWord_batch {m : Nat} (axes : List Axis) (rows cols : List (Fin (m + 1)))
    (word : List (Move 2)) :
    frameWord axes * eval permutation (batchWord rows cols word) =
      eval permutation (batchWord rows cols (word.map (rotateMoveWord axes))) * frameWord axes := by
  have h : (batchWord rows cols word).map (rotateMoveWord axes) =
      batchWord rows cols (word.map (rotateMoveWord axes)) := by
    induction word with
    | nil => rfl
    | cons u word ih =>
      simp only [batchWord, List.map_cons, List.flatMap_cons, List.map_append,
        rotateMoveWord_expandReferenceTurn] at ih ⊢
      rw [ih]
  rw [← h]
  exact frameWord_eval axes (batchWord rows cols word)

end Rubik.Cube
