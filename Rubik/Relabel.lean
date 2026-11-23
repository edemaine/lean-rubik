module

public import Rubik.Cube

/-! Depth relabeling for transferring finite geometric checks to arbitrary cube sizes. -/

@[expose] public section

namespace Rubik.Cube

variable {m k : ℕ}

def mapCoord (f : Fin (m + 1) → Fin (k + 1)) (c : Coord m) : Coord k := (f c.1, c.2)

def mapPosition (f : Fin (m + 1) → Fin (k + 1)) (p : Position m) : Position k :=
  (mapCoord f p.1, mapCoord f p.2.1, mapCoord f p.2.2)

@[simp] theorem coordinate_mapPosition (f : Fin (m + 1) → Fin (k + 1)) (p : Position m)
    (a : Axis) :
    coordinate a (mapPosition f p) = mapCoord f (coordinate a p) := by
  cases a <;> rfl

def mapSlot (f : Fin (m + 1) → Fin (k + 1)) (s : Slot m) : Slot k :=
  (mapPosition f s.1, s.2)

def mapSticker (f : Fin (m + 1) → Fin (k + 1)) (hf : f 0 = 0) (s : Sticker m) : Sticker k :=
  ⟨mapSlot f s.val, by
    show coordinate s.val.2.1 (mapPosition f s.val.1) = (0, s.val.2.2)
    rw [coordinate_mapPosition, show coordinate s.val.2.1 s.val.1 = _ from s.property]
    simp [mapCoord, hf]⟩

def mapMove (f : Fin (m + 1) → Fin (k + 1)) (move : Move m) : Move k :=
  (move.1, mapCoord f move.2.1, move.2.2)

theorem mapSlot_rotateSlot (f : Fin (m + 1) → Fin (k + 1)) (a : Axis) (s : Slot m) :
    mapSlot f (rotateSlot a s) = rotateSlot a (mapSlot f s) := by
  rcases s with ⟨⟨x, y, z⟩, normal⟩
  cases a <;> rfl

/-- It suffices for the relabeling to separate the depth of the slice being turned.
Depths unused by the word can coincide in the image. -/
theorem mapSticker_rotateLayer (f : Fin (m + 1) → Fin (k + 1)) (hf : f 0 = 0)
    (a : Axis) (c : Coord m) (hc : ∀ d, f d = f c.1 → d = c.1) (s : Sticker m) :
    mapSticker f hf (rotateLayer a c s) =
      rotateLayer a (mapCoord f c) (mapSticker f hf s) := by
  have heq : coordinate a (mapSticker f hf s).val.1 = mapCoord f c ↔
      coordinate a s.val.1 = c := by
    change coordinate a (mapPosition f s.val.1) = mapCoord f c ↔ _
    rw [coordinate_mapPosition]
    simp only [mapCoord, Prod.mk.injEq]
    constructor
    · intro h
      exact Prod.ext (hc _ h.1) h.2
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
  by_cases h : coordinate a s.val.1 = c
  · simp only [rotateLayer, h, heq.mpr h]
    exact Subtype.ext (mapSlot_rotateSlot f a s)
  · simp [rotateLayer, h, heq]

theorem mapSticker_turn (f : Fin (m + 1) → Fin (k + 1)) (hf : f 0 = 0)
    (turn : Move m) (hc : ∀ d, f d = f turn.2.1.1 → d = turn.2.1.1) (s : Sticker m) :
    mapSticker f hf (permutation turn s) = permutation (mapMove f turn) (mapSticker f hf s) := by
  rcases turn with ⟨a, c, angle⟩
  have h (p : Sticker m) := mapSticker_rotateLayer f hf a c hc p
  cases angle with
  | positive => exact h s
  | half =>
    change mapSticker f hf (rotateLayer a c (rotateLayer a c s)) =
      rotateLayer a (mapCoord f c) (rotateLayer a (mapCoord f c) (mapSticker f hf s))
    rw [h, h]
  | negative =>
    change mapSticker f hf (rotateLayer a c (rotateLayer a c (rotateLayer a c s))) =
      rotateLayer a (mapCoord f c) (rotateLayer a (mapCoord f c)
        (rotateLayer a (mapCoord f c) (mapSticker f hf s)))
    rw [h, h, h]

theorem mapSticker_word (f : Fin (m + 1) → Fin (k + 1)) (hf : f 0 = 0)
    (word : List (Move m))
    (hword : ∀ turn ∈ word, ∀ d, f d = f turn.2.1.1 → d = turn.2.1.1) (s : Sticker m) :
    mapSticker f hf (eval permutation word s) =
      eval permutation (word.map (mapMove f)) (mapSticker f hf s) := by
  induction word generalizing s with
  | nil => rfl
  | cons t word ih =>
    simp only [List.map_cons, eval_cons, Equiv.Perm.mul_apply]
    rw [ih (fun turn ht => hword turn (List.mem_cons_of_mem _ ht)), mapSticker_turn f hf t]
    exact hword t (List.mem_cons_self ..)

/-- Every turn permutes the three depths of the affected sticker. -/
def DepthsIn (allowed : Fin (m + 1) → Prop) (s : Sticker m) : Prop :=
  ∀ a, allowed (coordinate a s.val.1).1

theorem rotateLayer_depthsIn {allowed : Fin (m + 1) → Prop} (a : Axis) (c : Coord m)
    (s : Sticker m) (hs : DepthsIn allowed s) :
    DepthsIn allowed (rotateLayer a c s) := by
  unfold rotateLayer
  split
  · intro b
    have hx := hs .x
    have hy := hs .y
    have hz := hs .z
    rcases s with ⟨⟨⟨x, y, z⟩, normal⟩, hs⟩
    cases a <;> cases b <;>
      simp only [rotateSlot, rotatePosition, reflect, coordinate] at hx hy hz ⊢ <;> assumption
  · exact hs

theorem turn_depthsIn {allowed : Fin (m + 1) → Prop} (turn : Move m) (s : Sticker m)
    (hs : DepthsIn allowed s) : DepthsIn allowed (permutation turn s) := by
  rcases turn with ⟨a, c, angle⟩
  cases angle
  · exact rotateLayer_depthsIn a c s hs
  · exact rotateLayer_depthsIn a c _ (rotateLayer_depthsIn a c s hs)
  · exact rotateLayer_depthsIn a c _ (rotateLayer_depthsIn a c _ (rotateLayer_depthsIn a c s hs))

theorem word_depthsIn {allowed : Fin (m + 1) → Prop} (word : List (Move m)) (s : Sticker m)
    (hs : DepthsIn allowed s) : DepthsIn allowed (eval permutation word s) := by
  induction word generalizing s with
  | nil => exact hs
  | cons turn word ih =>
    simp only [eval_cons, Equiv.Perm.mul_apply]
    exact ih _ (turn_depthsIn turn s hs)

end Rubik.Cube
