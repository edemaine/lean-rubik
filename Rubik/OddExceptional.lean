module

public import Rubik.CubeOdd
public import Rubik.ScopedShorten
import Mathlib.Tactic

/-! Compress the odd cube's exceptional stickers using a fixed five-by-five reference. -/

@[expose] public section

namespace Rubik.Cube.Odd

def inverse {m : ℕ} : Move m → Move m
  | (a, c, .positive) => (a, c, .negative)
  | (a, c, .half) => (a, c, .half)
  | (a, c, .negative) => (a, c, .positive)

theorem inverse_perm {m : ℕ} (t : Move m) :
    permutation (inverse t) = (permutation t)⁻¹ := by
  rcases t with ⟨a, c, θ⟩
  cases θ
  · rfl
  · apply Equiv.ext
    intro s
    change rotateLayer a c (rotateLayer a c s) =
      rotateLayer a c (rotateLayer a c (rotateLayer a c (rotateLayer a c
        (rotateLayer a c (rotateLayer a c s)))))
    rw [rotateLayer_four]
  · simp [permutation, inverse]

def mapCoord {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (c : Coord m) : Coord n :=
  c.map (Cube.mapCoord f)

def mapSlot {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (s : Slot m) : Slot n :=
  ((mapCoord f s.1.1, mapCoord f s.1.2.1, mapCoord f s.1.2.2), s.2)

theorem coordinate_mapSlot {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (a : Axis) (s : Slot m) :
    coordinate a (mapSlot f s).1 = mapCoord f (coordinate a s.1) := by cases a <;> rfl

def mapSticker {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (hf : f 0 = 0)
    (s : Sticker m) : Sticker n :=
  ⟨mapSlot f s.val, by
    show coordinate s.val.2.1 (mapSlot f s.val).1 = _
    rw [coordinate_mapSlot, show coordinate s.val.2.1 s.val.1 = _ from s.property]
    simp [mapCoord, Cube.mapCoord, mapSlot, hf]⟩

private theorem mapCoord_injective {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hf : Function.Injective f) : Function.Injective (mapCoord f) := by
  rintro (_ | ⟨x, a⟩) (_ | ⟨y, b⟩) h
  · rfl
  · simp [mapCoord] at h
  · simp [mapCoord] at h
  · simp only [mapCoord, Option.map_some, Option.some.injEq, Cube.mapCoord, Prod.mk.injEq] at h
    rw [hf h.1, h.2]

private theorem mapSlot_rotate {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (a : Axis) (s : Slot m) : mapSlot f (rotateSlot a s) = rotateSlot a (mapSlot f s) := by
  have href (c : Coord m) : mapCoord f (reflect c) = reflect (mapCoord f c) := by cases c <;> rfl
  rcases s with ⟨⟨x, y, z⟩, normal⟩
  cases a <;> simp only [mapSlot, rotateSlot, rotatePosition, href]

theorem mapSticker_turn {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (hf : f 0 = 0)
    (hi : Function.Injective f) (a : Axis) (c : Coord m) (angle : Angle) (s : Sticker m) :
    mapSticker f hf (permutation (a, c, angle) s) =
      permutation (a, mapCoord f c, angle) (mapSticker f hf s) := by
  have h (p : Sticker m) : mapSticker f hf (rotateLayer a c p) =
      rotateLayer a (mapCoord f c) (mapSticker f hf p) := by
    have htest : coordinate a (mapSticker f hf p).val.1 = mapCoord f c ↔
        coordinate a p.val.1 = c := by
      change coordinate a (mapSlot f p.val).1 = _ ↔ _
      rw [coordinate_mapSlot, (mapCoord_injective hi).eq_iff]
    by_cases ha : coordinate a p.val.1 = c
    · simp only [rotateLayer, ha, htest.mpr ha, ite_true]
      exact Subtype.ext (mapSlot_rotate f a p.val)
    · simp [rotateLayer, ha, htest]
  cases angle
  · exact h s
  · change mapSticker f hf (rotateLayer a c (rotateLayer a c s)) =
      rotateLayer a (mapCoord f c) (rotateLayer a (mapCoord f c) (mapSticker f hf s))
    rw [h, h]
  · change mapSticker f hf (rotateLayer a c (rotateLayer a c (rotateLayer a c s))) =
      rotateLayer a (mapCoord f c) (rotateLayer a (mapCoord f c)
        (rotateLayer a (mapCoord f c) (mapSticker f hf s)))
    rw [h, h, h]

/-- Middle slices and outer slices act in every reference. An inner depth
other than the tracked depth acts trivially. -/
def localAction {m : ℕ} (i : Option (Fin (m + 1))) (t : Move m) : Equiv.Perm (Sticker 1) :=
  match t with
  | (a, none, θ) => permutation (a, none, θ)
  | (a, some (d, side), θ) =>
    if d = 0 then permutation (a, some (0, side), θ)
    else if i = some d then permutation (a, some (1, side), θ) else 1

def scope {m : ℕ} (t : Move m) : Option (Fin (m + 1)) :=
  t.2.1.bind fun c => if c.1 = 0 then none else some c.1

def liftOne {m : ℕ} (d : Fin (m + 1)) (s : Sticker 1) : Sticker m :=
  mapSticker (Cube.untagDepth d) rfl s

def LocalSticker {m : ℕ} (d : Fin (m + 1)) (s : Sticker m) : Prop :=
  ∀ a, ∀ c ∈ coordinate a s.val.1, c.1 = 0 ∨ c.1 = d

theorem localSticker_lift {m : ℕ} (d : Fin (m + 1)) (s : Sticker 1) :
    LocalSticker d (liftOne d s) := by
  intro a c h
  change c ∈ coordinate a (mapSlot (Cube.untagDepth d) s.val).1 at h
  rw [coordinate_mapSlot] at h
  cases hc : coordinate a s.val.1 with
  | none => simp [mapCoord, hc] at h
  | some value =>
    have he : c = Cube.mapCoord (Cube.untagDepth d) value := by simpa [mapCoord, hc] using h.symm
    subst c
    change Cube.untagDepth d value.1 = 0 ∨ Cube.untagDepth d value.1 = d
    rcases value with ⟨e, side⟩
    fin_cases e <;> simp [Cube.untagDepth]

theorem liftOne_surjective {m : ℕ} (d : Fin (m + 1)) (s : Sticker m) (h : LocalSticker d s) :
    ∃ t, liftOne d t = s := by
  refine ⟨mapSticker Cube.tagOne (by simp [Cube.tagOne]) s, Subtype.ext ?_⟩
  have hcoord (a : Axis) : mapCoord (Cube.untagDepth d) (mapCoord Cube.tagOne (coordinate a s.val.1)) =
      coordinate a s.val.1 := by
    cases he : coordinate a s.val.1 with
    | none => rfl
    | some c =>
      rcases h a c (by simp [he]) with hc | hc
      · simpa [mapCoord, Cube.mapCoord, Cube.tagOne, Cube.untagDepth, hc] using
          (Prod.ext hc.symm rfl : (0, c.2) = c)
      · by_cases hd : d = 0 <;>
          simpa [mapCoord, Cube.mapCoord, Cube.tagOne, Cube.untagDepth, hc, hd] using
            (Prod.ext hc.symm rfl : (d, c.2) = c)
  exact Prod.ext (Prod.ext (hcoord .x) (Prod.ext (hcoord .y) (hcoord .z))) rfl

theorem off_layer {m : ℕ} (a : Axis) (c : Coord m) (angle : Angle) (s : Sticker m)
    (h : coordinate a s.val.1 ≠ c) : permutation (a, c, angle) s = s := by
  have hr : rotateLayer a c s = s := by simp [rotateLayer, h]
  cases angle
  · exact hr
  · change rotateLayer a c (rotateLayer a c s) = s
    rw [hr, hr]
  · change rotateLayer a c (rotateLayer a c (rotateLayer a c s)) = s
    rw [hr, hr, hr]

theorem liftOne_action {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (t : Move m) (s : Sticker 1) :
    liftOne d (localAction (some d) t s) = permutation t (liftOne d s) := by
  have hinj := Cube.untagDepth_injective hd
  rcases t with ⟨a, _ | ⟨e, side⟩, angle⟩
  · exact mapSticker_turn _ rfl hinj a none angle s
  · by_cases he : e = 0
    · subst e
      simp only [localAction, ite_true]
      exact mapSticker_turn _ rfl hinj a (some (0, side)) angle s
    by_cases hed : e = d
    · subst e
      simp only [localAction, hd, ite_false, ite_true]
      exact mapSticker_turn _ rfl hinj a (some (1, side)) angle s
    simp only [localAction, he, Ne.symm hed, Option.some.injEq, ite_false, Equiv.Perm.one_apply]
    symm
    apply off_layer
    intro hh
    exact (localSticker_lift d s a (e, side) (by simp [hh])).elim he hed

theorem liftOne_word {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (w : List (Move m)) (s : Sticker 1) :
    liftOne d (eval (localAction (some d)) w s) = eval permutation w (liftOne d s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [eval_cons, Equiv.Perm.mul_apply, ih, liftOne_action hd]

noncomputable opaque localFintype : Fintype (Equiv.Perm (Sticker 1)) := by classical exact inferInstance

noncomputable def exceptionalConstant : ℕ := @Fintype.card _ localFintype ^ 2

/-- Solve every sticker represented in a five-by-five reference with
a linear number of odd-cube slice turns. -/
theorem exceptional_preprocess {m : ℕ} (scramble : List (Move m)) :
    ∃ u : List (Move m), u.length ≤ exceptionalConstant * (m + 2) ∧
      ∀ (d : Fin (m + 1)) (s : Sticker m), d ≠ 0 → LocalSticker d s →
        execute u (execute scramble solved) s = solved s := by
  classical
  let := localFintype
  have hinv (i : Option (Fin (m + 1))) (t : Move m) :
      localAction i (inverse t) = (localAction i t)⁻¹ := by
    rcases t with ⟨a, _ | ⟨d, b⟩, angle⟩
    · cases angle <;> simp [localAction, inverse, ← inverse_perm]
    · by_cases hd : d = 0 <;> by_cases hi : i = some d <;>
        cases angle <;> simp [localAction, inverse, hd, hi, ← inverse_perm]
  obtain ⟨u, hu, hproj⟩ := scopedShorten scope inverse localAction
    (by rintro ⟨a, c, angle⟩; cases angle <;> rfl) hinv
    (by
      rintro i ⟨a, _ | ⟨d, side⟩, angle⟩ h
      · rfl
      · by_cases hd : d = 0 <;> simp_all [scope, localAction])
    (by
      rintro i ⟨a, _ | ⟨d, side⟩, angle⟩ h hi
      · exact (h rfl).elim
      · by_cases hd : d = 0
        · exact (h (by simp [scope, hd])).elim
        · have hn : i ≠ some d := by simpa [scope, hd, eq_comm] using hi
          simp [localAction, hd, hn])
    (undo inverse scramble)
  refine ⟨u, by simpa [exceptionalConstant, Nat.add_assoc] using hu, ?_⟩
  intro d s hd hs
  obtain ⟨r, rfl⟩ := liftOne_surjective d s hs
  have h := liftOne_word hd (undo inverse u) r
  rw [eval_undo _ _ (hinv _), hproj d, eval_undo _ _ (hinv _), inv_inv,
    liftOne_word hd scramble, eval_undo _ _ inverse_perm] at h
  change eval permutation scramble (liftOne d r) = (eval permutation u).symm (liftOne d r) at h
  change solved ((eval permutation scramble).symm ((eval permutation u).symm (liftOne d r))) = _
  rw [← h, Equiv.symm_apply_apply]

end Rubik.Cube.Odd
