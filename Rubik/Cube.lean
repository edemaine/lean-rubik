module

public import Rubik.Word
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma


/-! Stickers and slice turns on an even cube of side length `2 * (m + 1)`. -/

@[expose] public section

namespace Rubik.Cube

/-- The Cartesian axes. The positive axes point right, up and front. -/
inductive Axis where
  | x | y | z
  deriving DecidableEq, Repr

instance : Fintype Axis where
  elems := {.x, .y, .z}
  complete a := by cases a <;> decide

/-- A coordinate stores depth from a face and the sign of that face. True is positive. -/
abbrev Coord (m : ℕ) := Fin (m + 1) × Bool

abbrev Face := Axis × Bool

abbrev Position (m : ℕ) := Coord m × Coord m × Coord m

def coordinate {m : ℕ} : Axis → Position m → Coord m
  | .x, p => p.1
  | .y, p => p.2.1
  | .z, p => p.2.2

def reflect {m : ℕ} (c : Coord m) : Coord m := (c.1, !c.2)

@[simp] theorem reflect_reflect {m : ℕ} (c : Coord m) : reflect (reflect c) = c := by
  simp [reflect]

/-- A slot contains both a cubie position and the sticker's outward normal. -/
abbrev Slot (m : ℕ) := Position m × Face

/-- A sticker slot lies on the exterior plane with the given outward normal. -/
def OnSurface {m : ℕ} (s : Slot m) : Prop :=
  coordinate s.2.1 s.1 = (0, s.2.2)

instance {m : ℕ} (s : Slot m) : Decidable (OnSurface s) :=
  inferInstanceAs (Decidable (_ = _))

abbrev Sticker (m : ℕ) := {s : Slot m // OnSurface s}

def rotatePosition {m : ℕ} : Axis → Position m → Position m
  | .x, (x, y, z) => (x, reflect z, y)
  | .y, (x, y, z) => (z, y, reflect x)
  | .z, (x, y, z) => (reflect y, x, z)

def rotateFace : Axis → Face → Face
  | .x, (.x, s) => (.x, s)
  | .x, (.y, s) => (.z, s)
  | .x, (.z, s) => (.y, !s)
  | .y, (.x, s) => (.z, !s)
  | .y, (.y, s) => (.y, s)
  | .y, (.z, s) => (.x, s)
  | .z, (.x, s) => (.y, s)
  | .z, (.y, s) => (.x, !s)
  | .z, (.z, s) => (.z, s)

/-- A positive quarter turn about an axis through the middle of the cube. -/
def rotateSlot {m : ℕ} (a : Axis) (s : Slot m) : Slot m :=
  (rotatePosition a s.1, rotateFace a s.2)

@[simp] theorem rotateSlot_four {m : ℕ} (a : Axis) (s : Slot m) :
    rotateSlot a (rotateSlot a (rotateSlot a (rotateSlot a s))) = s := by
  rcases s with ⟨⟨x, y, z⟩, b, sign⟩
  cases a <;> cases b <;> simp [rotateSlot, rotatePosition, rotateFace]

theorem onSurface_rotate {m : ℕ} (a : Axis) {s : Slot m} (h : OnSurface s) :
    OnSurface (rotateSlot a s) := by
  rcases s with ⟨⟨x, y, z⟩, b, sign⟩
  cases a <;> cases b <;>
    simp_all [OnSurface, rotateSlot, rotatePosition, rotateFace, coordinate, reflect]

@[simp] theorem axis_coordinate_rotate {m : ℕ} (a : Axis) (s : Slot m) :
    coordinate a (rotateSlot a s).1 = coordinate a s.1 := by
  rcases s with ⟨⟨x, y, z⟩, b⟩
  cases a <;> rfl

def rotateLayer {m : ℕ} (a : Axis) (c : Coord m) (s : Sticker m) : Sticker m :=
  if coordinate a s.val.1 = c then
    ⟨rotateSlot a s, onSurface_rotate a s.property⟩
  else s

@[simp] theorem rotateLayer_four {m : ℕ} (a : Axis) (c : Coord m) (s : Sticker m) :
    rotateLayer a c (rotateLayer a c (rotateLayer a c (rotateLayer a c s))) = s := by
  by_cases h : coordinate a s.val.1 = c <;> simp [rotateLayer, h]

/-- The permutation induced by a positive quarter turn of a single layer. -/
def quarter {m : ℕ} (a : Axis) (c : Coord m) : Equiv.Perm (Sticker m) where
  toFun := rotateLayer a c
  invFun s := rotateLayer a c (rotateLayer a c (rotateLayer a c s))
  left_inv s := rotateLayer_four a c s
  right_inv s := rotateLayer_four a c s

/-- The three turns of a slice, each costing one move in the slice turn metric. -/
inductive Angle where
  | positive | half | negative
  deriving DecidableEq, Repr

instance : Fintype Angle where
  elems := {.positive, .half, .negative}
  complete a := by cases a <;> decide

abbrev Move (m : ℕ) := Axis × Coord m × Angle

def permutation {m : ℕ} : Move m → Equiv.Perm (Sticker m)
  | (a, c, .positive) => quarter a c
  | (a, c, .half) => quarter a c * quarter a c
  | (a, c, .negative) => (quarter a c)⁻¹

def inverse {m : ℕ} : Move m → Move m
  | (a, c, .positive) => (a, c, .negative)
  | (a, c, .half) => (a, c, .half)
  | (a, c, .negative) => (a, c, .positive)

theorem inverse_perm {m : ℕ} (move : Move m) :
    permutation (inverse move) = (permutation move)⁻¹ := by
  rcases move with ⟨a, c, angle⟩
  cases angle with
  | positive => rfl
  | negative => simp [inverse, permutation]
  | half =>
      apply Equiv.ext
      intro s
      change rotateLayer a c (rotateLayer a c s) =
        rotateLayer a c (rotateLayer a c (rotateLayer a c
          (rotateLayer a c (rotateLayer a c (rotateLayer a c s)))))
      rw [rotateLayer_four]

/-- Color configurations record the color seen at each sticker slot. -/
abbrev State (m : ℕ) := Sticker m → Face

def solved {m : ℕ} : State m := fun s => s.val.2

def execute {m : ℕ} (word : List (Move m)) (state : State m) : State m :=
  state ∘ (Rubik.eval permutation word).symm

def Reachable {m : ℕ} (state : State m) : Prop := ∃ word, execute word solved = state

def Solves {m : ℕ} (word : List (Move m)) (state : State m) : Prop :=
  execute word state = solved

theorem card_moves (m : ℕ) : Fintype.card (Move m) = 9 * (2 * (m + 1)) := by
  have ha : Fintype.card Axis = 3 := by decide
  have hb : Fintype.card Angle = 3 := by decide
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ha, hb]
  omega

end Rubik.Cube
