module

public import Rubik.WholeCube
import Mathlib.Tactic

/-! A middle slice on each axis, and the projection that deletes them. -/

@[expose] public section

namespace Rubik.Cube.Odd

open Filter

abbrev Coord (m : ℕ) := Option (Cube.Coord m)
abbrev Position (m : ℕ) := Coord m × Coord m × Coord m
abbrev Slot (m : ℕ) := Position m × Face
abbrev Move (m : ℕ) := Axis × Coord m × Angle

def coordinate {m : ℕ} : Axis → Position m → Coord m
  | .x, p => p.1
  | .y, p => p.2.1
  | .z, p => p.2.2

def reflect {m : ℕ} (c : Coord m) : Coord m := c.map Cube.reflect

@[simp] theorem reflect_reflect {m : ℕ} (c : Coord m) : reflect (reflect c) = c := by
  cases c <;> simp [reflect]

def OnSurface {m : ℕ} (s : Slot m) : Prop := coordinate s.2.1 s.1 = some (0, s.2.2)

instance {m : ℕ} (s : Slot m) : Decidable (OnSurface s) :=
  inferInstanceAs (Decidable (_ = _))

abbrev Sticker (m : ℕ) := {s : Slot m // OnSurface s}

def rotatePosition {m : ℕ} : Axis → Position m → Position m
  | .x, (x, y, z) => (x, reflect z, y)
  | .y, (x, y, z) => (z, y, reflect x)
  | .z, (x, y, z) => (reflect y, x, z)

def rotateSlot {m : ℕ} (a : Axis) (s : Slot m) : Slot m :=
  (rotatePosition a s.1, rotateFace a s.2)

private theorem rotateSlot_four {m : ℕ} (a : Axis) (s : Slot m) :
    rotateSlot a (rotateSlot a (rotateSlot a (rotateSlot a s))) = s := by
  rcases s with ⟨⟨x, y, z⟩, b, sign⟩
  cases a <;> cases b <;> simp [rotateSlot, rotatePosition, rotateFace]

theorem onSurface_rotate {m : ℕ} (a : Axis) {s : Slot m} (h : OnSurface s) :
    OnSurface (rotateSlot a s) := by
  rcases s with ⟨⟨x, y, z⟩, b, sign⟩
  cases a <;> cases b <;>
    simp_all [OnSurface, rotateSlot, rotatePosition, rotateFace, coordinate, reflect, Cube.reflect]

@[simp] theorem axis_coordinate_rotate {m : ℕ} (a : Axis) (s : Slot m) :
    coordinate a (rotateSlot a s).1 = coordinate a s.1 := by
  rcases s with ⟨⟨x, y, z⟩, f⟩
  cases a <;> rfl

def rotateLayer {m : ℕ} (a : Axis) (c : Coord m) (s : Sticker m) : Sticker m :=
  if coordinate a s.val.1 = c then ⟨rotateSlot a s, onSurface_rotate a s.property⟩ else s

theorem rotateLayer_four {m : ℕ} (a : Axis) (c : Coord m) (s : Sticker m) :
    rotateLayer a c (rotateLayer a c (rotateLayer a c (rotateLayer a c s))) = s := by
  by_cases h : coordinate a s.val.1 = c <;> simp [rotateLayer, h, rotateSlot_four]

def quarter {m : ℕ} (a : Axis) (c : Coord m) : Equiv.Perm (Sticker m) where
  toFun := rotateLayer a c
  invFun s := rotateLayer a c (rotateLayer a c (rotateLayer a c s))
  left_inv s := rotateLayer_four a c s
  right_inv s := rotateLayer_four a c s

def permutation {m : ℕ} : Move m → Equiv.Perm (Sticker m)
  | (a, c, .positive) => quarter a c
  | (a, c, .half) => quarter a c * quarter a c
  | (a, c, .negative) => (quarter a c)⁻¹

abbrev State (m : ℕ) := Sticker m → Face

def solved {m : ℕ} : State m := fun s => s.val.2

def execute {m : ℕ} (word : List (Move m)) (state : State m) : State m :=
  state ∘ (eval permutation word).symm

def includeSlot {m : ℕ} (s : Cube.Slot m) : Slot m :=
  ((some s.1.1, some s.1.2.1, some s.1.2.2), s.2)

private theorem coordinate_include {m : ℕ} (a : Axis) (s : Cube.Slot m) :
    coordinate a (includeSlot s).1 = some (Cube.coordinate a s.1) := by
  cases a <;> rfl

/-- The stickers with all three coordinates away from the middle planes. -/
def includeSticker {m : ℕ} (s : Cube.Sticker m) : Sticker m :=
  ⟨includeSlot s.val, by
    change coordinate s.val.2.1 (includeSlot s.val).1 = some (0, s.val.2.2)
    rw [coordinate_include, s.property]⟩

def restrict {m : ℕ} (q : State m) : Cube.State m := q ∘ includeSticker

def includeMove {m : ℕ} (turn : Cube.Move m) : Move m := (turn.1, some turn.2.1, turn.2.2)

def projectMove {m : ℕ} : Move m → List (Cube.Move m)
  | (a, some c, θ) => [(a, c, θ)]
  | (_, none, _) => []

private theorem rotate_includeSlot {m : ℕ} (a : Axis) (s : Cube.Slot m) :
    rotateSlot a (includeSlot s) = includeSlot (Cube.rotateSlot a s) := by
  rcases s with ⟨⟨x, y, z⟩, f⟩
  cases a <;> rfl

private theorem rotateLayer_include {m : ℕ} (a : Axis) (c : Cube.Coord m) (s : Cube.Sticker m) :
    rotateLayer a (some c) (includeSticker s) = includeSticker (Cube.rotateLayer a c s) := by
  by_cases h : Cube.coordinate a s.val.1 = c
  · have ho : coordinate a (includeSticker s).val.1 = some c := by
      change coordinate a (includeSlot s.val).1 = _
      rw [coordinate_include, h]
    simp only [rotateLayer, Cube.rotateLayer, ho, h, ite_true]
    exact Subtype.ext (rotate_includeSlot a s.val)
  · have ho : coordinate a (includeSticker s).val.1 ≠ some c := by
      change coordinate a (includeSlot s.val).1 ≠ _
      simpa [coordinate_include] using h
    simp [rotateLayer, Cube.rotateLayer, ho, h]

private theorem rotateLayer_middle {m : ℕ} (a : Axis) (s : Cube.Sticker m) :
    rotateLayer a none (includeSticker s) = includeSticker s := by
  have h : coordinate a (includeSticker s).val.1 ≠ none := by
    change coordinate a (includeSlot s.val).1 ≠ _
    rw [coordinate_include]
    exact Option.some_ne_none _
  simp [rotateLayer, h]

private theorem project_move_action {m : ℕ} (move : Move m) (s : Cube.Sticker m) :
    permutation move (includeSticker s) = includeSticker (eval Cube.permutation (projectMove move) s) := by
  rcases move with ⟨a, _ | c, θ⟩
  · cases θ <;> simp only [permutation, projectMove, eval_nil, Equiv.Perm.one_apply]
    · exact rotateLayer_middle a s
    · change rotateLayer a none (rotateLayer a none (includeSticker s)) = _
      rw [rotateLayer_middle, rotateLayer_middle]
    · change rotateLayer a none (rotateLayer a none (rotateLayer a none (includeSticker s))) = _
      rw [rotateLayer_middle, rotateLayer_middle, rotateLayer_middle]
  · cases θ <;> simp only [permutation, projectMove, eval_singleton, Cube.permutation]
    · exact rotateLayer_include a c s
    · change rotateLayer a (some c) (rotateLayer a (some c) (includeSticker s)) = _
      rw [rotateLayer_include, rotateLayer_include]
      rfl
    · change rotateLayer a (some c) (rotateLayer a (some c) (rotateLayer a (some c) (includeSticker s))) = _
      rw [rotateLayer_include, rotateLayer_include, rotateLayer_include]
      rfl

private theorem project_word_action {m : ℕ} (word : List (Move m)) (s : Cube.Sticker m) :
    eval permutation word (includeSticker s) = includeSticker (eval Cube.permutation (word.flatMap projectMove) s) := by
  induction word generalizing s with
  | nil => simp
  | cons t ts ih =>
    rw [eval_cons, Equiv.Perm.mul_apply, project_move_action, ih, List.flatMap_cons, eval_append,
      Equiv.Perm.mul_apply]

/-- Deleting the three middle coordinate planes removes exactly the middle
slice moves from any scramble or solution. -/
theorem restrict_execute {m : ℕ} (word : List (Move m)) (state : State m) :
    restrict (execute word state) = Cube.execute (word.flatMap projectMove) (restrict state) := by
  funext s
  let before := (eval Cube.permutation (word.flatMap projectMove)).symm s
  have h := project_word_action word before
  rw [Equiv.apply_symm_apply] at h
  have hpre := (Equiv.symm_apply_eq _).2 h.symm
  exact congrArg state hpre

private theorem project_include {m : ℕ} (word : List (Cube.Move m)) :
    (word.map includeMove).flatMap projectMove = word := by
  induction word with
  | nil => rfl
  | cons a as ih =>
    simp [projectMove, includeMove, ih]

/-- The even schedule solves the part of the odd cube away from its middle
planes. The bound uses the side length after deleting those planes. -/
theorem upper_off_middle (net : CertifiedSchedule) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), restrict (execute word (execute scramble solved)) = Cube.solved ∧
        (word.length : ℝ) ≤ ((net.templates.length : ℝ) / 2 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  filter_upwards [net.upper ε hε] with m hm
  intro scramble
  obtain ⟨word, hsol, hlen⟩ := hm (scramble.flatMap projectMove)
  refine ⟨word.map includeMove, ?_, by simpa using hlen⟩
  rw [restrict_execute, restrict_execute, project_include]
  exact hsol

end Rubik.Cube.Odd
