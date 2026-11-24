module

public import Rubik.OddExceptional
import Mathlib.Tactic

/-! Replace an odd middle slice by two adjacent even slices. -/

@[expose] public section

namespace Rubik.Cube.Odd

def collapseCoord {m : ℕ} (c : Cube.Coord (m + 1)) : Coord m :=
  if h : c.1 = Fin.last (m + 1) then none else some (c.1.castPred h, c.2)

@[simp] theorem collapseCoord_cast {m : ℕ} (d : Fin (m + 1)) (b : Bool) :
    collapseCoord (d.castSucc, b) = some (d, b) := by
  simp [collapseCoord, Fin.castSucc_ne_last, Fin.castPred_castSucc]

@[simp] theorem collapseCoord_last {m : ℕ} (b : Bool) :
    collapseCoord (Fin.last (m + 1), b) = (none : Coord m) := by simp [collapseCoord]

def padCoord {m : ℕ} : Coord m → Cube.Coord (m + 1)
  | none => (Fin.last (m + 1), false)
  | some (d, side) => (d.castSucc, side)

@[simp] theorem collapseCoord_pad {m : ℕ} (c : Coord m) :
    collapseCoord (padCoord c) = c := by rcases c with _ | ⟨d, b⟩ <;> simp [padCoord]

theorem collapseCoord_eq_some {m : ℕ} (c : Cube.Coord (m + 1)) (d : Cube.Coord m) :
    collapseCoord c = some d ↔ c = (d.1.castSucc, d.2) := by
  rcases c with ⟨c, b⟩
  rcases d with ⟨d, e⟩
  rcases Fin.eq_castSucc_or_eq_last c with ⟨i, rfl⟩ | rfl
  · simp [Fin.castSucc_inj]
  · simp [Fin.castSucc_ne_last, Ne.symm]

theorem collapseCoord_eq_none {m : ℕ} (c : Cube.Coord (m + 1)) :
    (collapseCoord c : Coord m) = none ↔ c.1 = Fin.last (m + 1) := by
  rcases c with ⟨c, b⟩
  rcases Fin.eq_castSucc_or_eq_last c with ⟨i, rfl⟩ | rfl <;> simp [Fin.castSucc_ne_last]

def collapseSlot {m : ℕ} (s : Cube.Slot (m + 1)) : Slot m :=
  ((collapseCoord s.1.1, collapseCoord s.1.2.1, collapseCoord s.1.2.2), s.2)

@[simp] theorem coordinate_collapse {m : ℕ} (s : Cube.Slot (m + 1)) (a : Axis) :
    coordinate a (collapseSlot s : Slot m).1 = collapseCoord (Cube.coordinate a s.1) := by
  cases a <;> rfl

def collapseSticker {m : ℕ} (s : Cube.Sticker (m + 1)) : Sticker m :=
  ⟨collapseSlot s.val, by
    change coordinate s.val.2.1 (collapseSlot s.val).1 = _
    rw [coordinate_collapse, show Cube.coordinate s.val.2.1 s.val.1 = _ from s.property]
    exact collapseCoord_cast 0 _⟩

theorem collapseSticker_surjective (m : ℕ) : Function.Surjective (@collapseSticker m) := by
  intro s
  let p : Cube.Slot (m + 1) :=
    ((padCoord s.val.1.1, padCoord s.val.1.2.1, padCoord s.val.1.2.2), s.val.2)
  have hp : Cube.OnSurface p := by
    have ha (a : Axis) : Cube.coordinate a p.1 = padCoord (coordinate a s.val.1) := by
      cases a <;> rfl
    change Cube.coordinate s.val.2.1 p.1 = _
    rw [ha, show coordinate s.val.2.1 s.val.1 = _ from s.property]
    rfl
  refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
  simp [collapseSticker, collapseSlot, p]

private theorem collapse_rotate {m : ℕ} (a : Axis) (s : Cube.Slot (m + 1)) :
    (collapseSlot (Cube.rotateSlot a s) : Slot m) = rotateSlot a (collapseSlot s) := by
  have href (c : Cube.Coord (m + 1)) : (collapseCoord (Cube.reflect c) : Coord m) =
      reflect (collapseCoord c) := by
    rcases c with ⟨c, b⟩
    rcases Fin.eq_castSucc_or_eq_last c with ⟨d, rfl⟩ | rfl <;> simp [Cube.reflect, reflect]
  rcases s with ⟨⟨x, y, z⟩, f⟩
  cases a <;> simp only [collapseSlot, Cube.rotateSlot, Cube.rotatePosition, rotateSlot, rotatePosition, href]

private theorem collapse_turn_at {m : ℕ} (a : Axis) (d : Cube.Coord (m + 1)) (c : Coord m)
    (θ : Angle) (s : Cube.Sticker (m + 1))
    (h : Cube.coordinate a s.val.1 = d ↔ coordinate a (collapseSticker s).val.1 = c) :
    collapseSticker (Cube.permutation (a, d, θ) s) =
      permutation (a, c, θ) (collapseSticker s) := by
  have turn (p : Cube.Sticker (m + 1))
      (ht : Cube.coordinate a p.val.1 = d ↔ coordinate a (collapseSticker p).val.1 = c) :
      collapseSticker (Cube.rotateLayer a d p) = rotateLayer a c (collapseSticker p) := by
    by_cases ha : Cube.coordinate a p.val.1 = d
    · simp only [Cube.rotateLayer, rotateLayer, ha, ht.mp ha, ite_true]
      exact Subtype.ext (collapse_rotate a p.val)
    · simp [Cube.rotateLayer, rotateLayer, ha, mt ht.mpr ha]
  have hnext (p : Cube.Sticker (m + 1))
      (ht : Cube.coordinate a p.val.1 = d ↔ coordinate a (collapseSticker p).val.1 = c) :
      Cube.coordinate a (Cube.rotateLayer a d p).val.1 = d ↔
        coordinate a (collapseSticker (Cube.rotateLayer a d p)).val.1 = c := by
    rw [Cube.coordinate_rotateLayer]
    change Cube.coordinate a p.val.1 = d ↔
      coordinate a (collapseSlot (Cube.rotateLayer a d p).val).1 = c
    rw [coordinate_collapse, Cube.coordinate_rotateLayer, ← coordinate_collapse]
    exact ht
  cases θ
  · exact turn s h
  · change collapseSticker (Cube.rotateLayer a d (Cube.rotateLayer a d s)) =
      rotateLayer a c (rotateLayer a c (collapseSticker s))
    rw [turn _ (hnext s h), turn s h]
  · change collapseSticker (Cube.rotateLayer a d (Cube.rotateLayer a d (Cube.rotateLayer a d s))) =
      rotateLayer a c (rotateLayer a c (rotateLayer a c (collapseSticker s)))
    rw [turn _ (hnext _ (hnext s h)), turn _ (hnext s h), turn s h]

theorem collapse_castTurn {m : ℕ} (t : Cube.Move m) (s : Cube.Sticker (m + 1)) :
    collapseSticker (Cube.permutation (Cube.mapMove Fin.castSucc t) s) =
      permutation (includeMove t) (collapseSticker s) := by
  rcases t with ⟨a, ⟨d, b⟩, θ⟩
  apply collapse_turn_at
  change _ ↔ coordinate a (collapseSlot s.val).1 = some (d, b)
  rw [coordinate_collapse, collapseCoord_eq_some]
  rfl

def expandMove {m : ℕ} : Move m → List (Cube.Move (m + 1))
  | (a, some (d, b), θ) => [(a, (d.castSucc, b), θ)]
  | (a, none, θ) => [(a, (Fin.last _, false), θ), (a, (Fin.last _, true), θ)]

private theorem collapse_expand {m : ℕ} (t : Move m) (s : Cube.Sticker (m + 1)) :
    collapseSticker (eval Cube.permutation (expandMove t) s) =
      permutation t (collapseSticker s) := by
  rcases t with ⟨a, _ | ⟨d, b⟩, θ⟩
  · let d : Fin (m + 2) := Fin.last (m + 1)
    let c := Cube.coordinate a s.val.1
    have htest : coordinate a (collapseSticker s).val.1 = none ↔ c.1 = d := by
      change coordinate a (collapseSlot s.val).1 = none ↔ _
      rw [coordinate_collapse, collapseCoord_eq_none]
    change collapseSticker
      (eval Cube.permutation [(a, (d, false), θ), (a, (d, true), θ)] s) = _
    rw [eval_cons, eval_singleton, Equiv.Perm.mul_apply]
    by_cases hd : c.1 = d
    · cases hb : c.2
      · have he : c = (d, false) := Prod.ext hd hb
        rw [Cube.permutation_off_layer]
        · exact collapse_turn_at a (d, false) none θ s
            (iff_of_true he (htest.mpr hd))
        · rw [Cube.coordinate_permutation]
          exact fun h => Bool.false_ne_true (hb.symm.trans (congrArg Prod.snd h))
      · have he : c = (d, true) := Prod.ext hd hb
        rw [Cube.permutation_off_layer a (d, false) θ s]
        · exact collapse_turn_at a (d, true) none θ s
            (iff_of_true he (htest.mpr hd))
        · exact fun h => Bool.false_ne_true ((congrArg Prod.snd h).symm.trans hb)
    · rw [Cube.permutation_off_layer a (d, false) θ s (fun h => hd (congrArg Prod.fst h)),
        Cube.permutation_off_layer a (d, true) θ s (fun h => hd (congrArg Prod.fst h))]
      symm
      exact off_layer a none θ _ (fun h => hd (htest.mp h))
  · simpa [expandMove, Cube.mapMove, Cube.mapCoord, includeMove] using
      collapse_castTurn (a, (d, b), θ) s

theorem collapse_expandWord {m : ℕ} (w : List (Move m)) (s : Cube.Sticker (m + 1)) :
    collapseSticker (eval Cube.permutation (w.flatMap expandMove) s) =
      eval permutation w (collapseSticker s) := by
  induction w generalizing s with
  | nil => rfl
  | cons t w ih =>
    rw [List.flatMap_cons, eval_append, Equiv.Perm.mul_apply, ih, collapse_expand, eval_cons,
      Equiv.Perm.mul_apply]

theorem execute_expandWord {m : ℕ} (w : List (Move m)) (q : State m) :
    Cube.execute (w.flatMap expandMove) (q ∘ collapseSticker) = execute w q ∘ collapseSticker := by
  funext s
  have h := collapse_expandWord w ((eval Cube.permutation (w.flatMap expandMove)).symm s)
  rw [Equiv.apply_symm_apply] at h
  exact congrArg q ((Equiv.symm_apply_eq _).mpr h).symm

end Rubik.Cube.Odd
