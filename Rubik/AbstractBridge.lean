module

public import Rubik.OddWholeCube
import Mathlib.Tactic

/-! Transport the even and odd move bounds to a common cube model on `Fin n`
coordinates. The cube definitions here match the ones in `Rubik.Abstract`. -/

@[expose] public section

namespace Rubik.AbstractBridge

open Filter

abbrev Axis := Fin 3
abbrev Face := Axis × Bool
abbrev Position (n : ℕ) := Axis → Fin n
abbrev Slot (n : ℕ) := Position n × Face

def OnSurface {n : ℕ} (s : Slot n) : Prop :=
  (s.1 s.2.1).val = if s.2.2 then n - 1 else 0

abbrev Sticker (n : ℕ) := {s : Slot n // OnSurface s}
abbrev Move (n : ℕ) := Axis × Fin n × Fin 3

def rotate {n : ℕ} (a : Axis) (s : Slot n) : Slot n :=
  let (p, (d, positive)) := s
  let b := a + 1
  let c := a + 2
  (fun i => if i = a then p a else if i = b then (p c).rev else p b,
    if d = a then (a, positive) else if d = b then (c, positive) else (b, !positive))

def quarter {n : ℕ} (a : Axis) (layer : Fin n) (s : Slot n) : Slot n :=
  if s.1 a = layer then rotate a s else s

private theorem rotate_onSurface {n : ℕ} (a : Axis) {s : Slot n} (h : OnSurface s) :
    OnSurface (rotate a s) := by
  rcases s with ⟨p, d, sign⟩
  fin_cases a <;> fin_cases d <;> cases sign <;>
    simp_all [OnSurface, rotate, Fin.val_rev, Fin.reduceAdd] <;> omega

theorem iterate_quarter_onSurface {n : ℕ} (a : Axis) (layer : Fin n) (k : ℕ)
    {s : Slot n} (hs : OnSurface s) :
    OnSurface (Nat.iterate (quarter a layer) k s) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    unfold quarter
    split
    · exact rotate_onSurface a ih
    · exact ih

def before {n : ℕ} (move : Move n) (s : Sticker n) : Sticker n :=
  let (a, layer, angle) := move
  ⟨Nat.iterate (quarter a layer) (3 - angle.val) s.val,
    iterate_quarter_onSurface a layer _ s.property⟩

abbrev Coloring (n : ℕ) := Sticker n → Face

def solved {n : ℕ} : Coloring n := fun s => s.val.2

def execute {n : ℕ} (moves : List (Move n)) (q : Coloring n) : Coloring n :=
  moves.foldl (fun state move s => state (before move s)) q

/-! ### Coordinates counted from a face or from zero -/

private abbrev evenSide (m : ℕ) := 2 * (m + 1)
private abbrev oddSide (m : ℕ) := 2 * (m + 1) + 1

private def signedIndex {m n : ℕ} (h : evenSide m ≤ n) (c : Cube.Coord m) : Fin n :=
  ⟨if c.2 then n - 1 - c.1.val else c.1.val, by
    have := c.1.isLt
    dsimp [evenSide] at h
    split <;> omega⟩

private theorem signedIndex_injective {m n : ℕ} (h : evenSide m ≤ n) :
    Function.Injective (signedIndex h) := by
  rintro ⟨⟨i, hi⟩, b⟩ ⟨⟨j, hj⟩, c⟩ he
  have hv := congrArg Fin.val he
  have hpair : i = j ∧ b = c := by
    dsimp [evenSide] at h
    cases b <;> cases c <;> simp [signedIndex] at hv ⊢ <;> omega
  obtain ⟨rfl, rfl⟩ := hpair
  rfl

private theorem signedIndex_reflect {m n : ℕ} (h : evenSide m ≤ n) (c : Cube.Coord m) :
    signedIndex h (Cube.reflect c) = (signedIndex h c).rev := by
  rcases c with ⟨⟨i, hi⟩, sign⟩
  dsimp [evenSide] at h
  apply Fin.ext
  cases sign <;> simp [signedIndex, Cube.reflect, Fin.val_rev] <;> omega

private theorem signedIndex_face {m n : ℕ} (h : evenSide m ≤ n) (sign : Bool) :
    (signedIndex h (0, sign)).val = if sign then n - 1 else 0 := by
  cases sign <;> simp [signedIndex]

private theorem evenIndex_surjective (m : ℕ) :
    Function.Surjective (signedIndex (m := m) (n := evenSide m) le_rfl) := by
  intro i
  have hi := i.isLt
  dsimp [evenSide] at hi
  by_cases h : i.val < m + 1
  · exact ⟨(⟨i.val, h⟩, false), rfl⟩
  · refine ⟨(⟨evenSide m - 1 - i.val, by dsimp [evenSide]; omega⟩, true), Fin.ext ?_⟩
    simp [signedIndex, evenSide]
    omega

private noncomputable def evenCoord (m : ℕ) : Cube.Coord m ≃ Fin (evenSide m) :=
  Equiv.ofBijective (signedIndex le_rfl) ⟨signedIndex_injective _, evenIndex_surjective m⟩

private def oddIndex {m : ℕ} : Cube.Odd.Coord m → Fin (oddSide m)
  | none => ⟨m + 1, by dsimp [oddSide]; omega⟩
  | some c => signedIndex (by dsimp [evenSide, oddSide]; omega) c

private theorem oddIndex_reflect {m : ℕ} (c : Cube.Odd.Coord m) :
    oddIndex (Cube.Odd.reflect c) = (oddIndex c).rev := by
  cases c with
  | none =>
    apply Fin.ext
    simp [Cube.Odd.reflect, oddIndex, Fin.val_rev, oddSide]
    omega
  | some c => exact signedIndex_reflect (Nat.le_succ _) c

private theorem oddIndex_ne_middle {m : ℕ} (c : Cube.Coord m) :
    (oddIndex (some c)).val ≠ m + 1 := by
  rcases c with ⟨⟨i, hi⟩, sign⟩
  cases sign <;> simp [oddIndex, signedIndex, oddSide] <;> omega

private theorem oddIndex_injective (m : ℕ) : Function.Injective (oddIndex (m := m)) := by
  rintro (_ | c) (_ | d) h
  · rfl
  · exact (oddIndex_ne_middle d (congrArg Fin.val h).symm).elim
  · exact (oddIndex_ne_middle c (congrArg Fin.val h)).elim
  · exact congrArg some (signedIndex_injective (Nat.le_succ _) h)

private theorem oddIndex_surjective (m : ℕ) :
    Function.Surjective (oddIndex (m := m)) := by
  intro i
  have hi := i.isLt
  dsimp [oddSide] at hi
  rcases lt_trichotomy i.val (m + 1) with h | h | h
  · exact ⟨some (⟨i.val, h⟩, false), rfl⟩
  · exact ⟨none, Fin.ext h.symm⟩
  · refine ⟨some (⟨oddSide m - 1 - i.val, by dsimp [oddSide]; omega⟩, true), Fin.ext ?_⟩
    simp [oddIndex, signedIndex, oddSide]
    omega

private noncomputable def oddCoord (m : ℕ) : Cube.Odd.Coord m ≃ Fin (oddSide m) :=
  Equiv.ofBijective oddIndex ⟨oddIndex_injective m, oddIndex_surjective m⟩

/-! ### Correspondence of sticker positions and slice turns -/

private def axisIndex : Cube.Axis ≃ Axis where
  toFun
    | .x => 0
    | .y => 1
    | .z => 2
  invFun i := if i = 0 then .x else if i = 1 then .y else .z
  left_inv a := by cases a <;> decide
  right_inv i := by fin_cases i <;> decide

private def angleIndex : Cube.Angle ≃ Fin 3 where
  toFun
    | .positive => 0
    | .half => 1
    | .negative => 2
  invFun i := if i = 0 then .positive else if i = 1 then .half else .negative
  left_inv t := by cases t <;> decide
  right_inv i := by fin_cases i <;> decide

private abbrev Triple (C : Type) := C × C × C
private abbrev CubeSlot (C : Type) := Triple C × Cube.Face

private def cubeCoordinate {C : Type} : Cube.Axis → Triple C → C
  | .x, p => p.1
  | .y, p => p.2.1
  | .z, p => p.2.2

private def cubeRotate {C : Type} (reflect : C → C) : Cube.Axis → Triple C → Triple C
  | .x, (x, y, z) => (x, reflect z, y)
  | .y, (x, y, z) => (z, y, reflect x)
  | .z, (x, y, z) => (reflect y, x, z)

private def faceOf (f : Cube.Face) : Face := (axisIndex f.1, f.2)

private def slotOf {C : Type} {n : ℕ} (index : C → Fin n) (s : CubeSlot C) : Slot n :=
  (![index s.1.1, index s.1.2.1, index s.1.2.2], faceOf s.2)

private theorem slotOf_coordinate {C : Type} {n : ℕ} (index : C → Fin n)
    (a : Cube.Axis) (s : CubeSlot C) :
    (slotOf index s).1 (axisIndex a) = index (cubeCoordinate a s.1) := by
  cases a <;> rfl

private theorem slotOf_surjective {C : Type} {n : ℕ} (index : C ≃ Fin n) :
    Function.Surjective (slotOf index) := by
  rintro ⟨p, d, sign⟩
  refine ⟨((index.symm (p 0), index.symm (p 1), index.symm (p 2)),
    axisIndex.symm d, sign), Prod.ext ?_ ?_⟩
  · funext i
    fin_cases i <;> simp [slotOf]
  · exact Prod.ext (axisIndex.apply_symm_apply d) rfl

private theorem slotOf_onSurface {C : Type} {n : ℕ} (index : C ≃ Fin n) (edge : Bool → C)
    (he : ∀ sign, (index (edge sign)).val = if sign then n - 1 else 0)
    (s : CubeSlot C) :
    OnSurface (slotOf index s) ↔ cubeCoordinate s.2.1 s.1 = edge s.2.2 := by
  change ((slotOf index s).1 (axisIndex s.2.1)).val = (if s.2.2 then n - 1 else 0) ↔ _
  rw [slotOf_coordinate, ← he s.2.2]
  exact ⟨fun h => index.injective (Fin.ext h), fun h => congrArg (fun c => (index c).val) h⟩

private def stickerOf {C : Type} {n : ℕ} (index : C ≃ Fin n) (edge : Bool → C)
    (he : ∀ sign, (index (edge sign)).val = if sign then n - 1 else 0)
    (s : {s : CubeSlot C // cubeCoordinate s.2.1 s.1 = edge s.2.2}) : Sticker n :=
  ⟨slotOf index s.val, (slotOf_onSurface index edge he s.val).mpr s.property⟩

private theorem stickerOf_surjective {C : Type} {n : ℕ} (index : C ≃ Fin n)
    (edge : Bool → C) (he : ∀ sign, (index (edge sign)).val = if sign then n - 1 else 0) :
    Function.Surjective (stickerOf index edge he) := by
  intro t
  obtain ⟨s, hs⟩ := slotOf_surjective index t.val
  have ht : OnSurface (slotOf index s) := hs ▸ t.property
  exact ⟨⟨s, (slotOf_onSurface index edge he s).mp ht⟩, Subtype.ext hs⟩

private theorem slotOf_rotate {C : Type} {n : ℕ} (index : C → Fin n) (reflect : C → C)
    (hr : ∀ c, index (reflect c) = (index c).rev) (a : Cube.Axis) (s : CubeSlot C) :
    rotate (axisIndex a) (slotOf index s) =
      slotOf index (cubeRotate reflect a s.1, Cube.rotateFace a s.2) := by
  rcases s with ⟨⟨x, y, z⟩, d, sign⟩
  apply Prod.ext
  · funext i
    cases a <;> fin_cases i <;>
      simp [slotOf, rotate, axisIndex, cubeRotate, hr, Fin.reduceAdd]
  · cases a <;> cases d <;> rfl

private def moveOf {C : Type} {n : ℕ} (index : C → Fin n) (t : Cube.Axis × C × Cube.Angle) :
    Move n :=
  (axisIndex t.1, index t.2.1, angleIndex t.2.2)

private theorem moveOf_surjective {C : Type} {n : ℕ} (index : C ≃ Fin n) :
    Function.Surjective (moveOf index) := by
  rintro ⟨a, layer, angle⟩
  refine ⟨(axisIndex.symm a, index.symm layer, angleIndex.symm angle), ?_⟩
  simp [moveOf]

private theorem evenCoordinate_eq {m : ℕ} (a : Cube.Axis) (p : Cube.Position m) :
    cubeCoordinate a p = Cube.coordinate a p := by
  cases a <;> rfl

private theorem oddCoordinate_eq {m : ℕ} (a : Cube.Axis) (p : Cube.Odd.Position m) :
    cubeCoordinate a p = Cube.Odd.coordinate a p := by
  cases a <;> rfl

private noncomputable def evenSticker {m : ℕ} (s : Cube.Sticker m) : Sticker (evenSide m) :=
  stickerOf (evenCoord m) (fun sign => (0, sign)) (signedIndex_face le_rfl)
    ⟨s.val, by rw [evenCoordinate_eq]; exact s.property⟩

private noncomputable def oddSticker {m : ℕ} (s : Cube.Odd.Sticker m) : Sticker (oddSide m) :=
  stickerOf (oddCoord m) (fun sign => some (0, sign)) (signedIndex_face (Nat.le_succ _))
    ⟨s.val, by rw [oddCoordinate_eq]; exact s.property⟩

private theorem evenSticker_surjective (m : ℕ) : Function.Surjective (evenSticker (m := m)) := by
  intro t
  obtain ⟨s, hs⟩ := stickerOf_surjective (evenCoord m) (fun sign => (0, sign))
    (signedIndex_face le_rfl) t
  refine ⟨⟨s.val, ?_⟩, hs⟩
  change Cube.coordinate s.val.2.1 s.val.1 = _
  rw [← evenCoordinate_eq]
  exact s.property

private theorem oddSticker_surjective (m : ℕ) : Function.Surjective (oddSticker (m := m)) := by
  intro t
  obtain ⟨s, hs⟩ := stickerOf_surjective (oddCoord m) (fun sign => some (0, sign))
    (signedIndex_face (Nat.le_succ _)) t
  refine ⟨⟨s.val, ?_⟩, hs⟩
  change Cube.Odd.coordinate s.val.2.1 s.val.1 = _
  rw [← oddCoordinate_eq]
  exact s.property

private theorem even_quarter {m : ℕ} (a : Cube.Axis) (c : Cube.Coord m) :
    Function.Semiconj (fun s : Cube.Sticker m => (evenSticker s).val) (Cube.rotateLayer a c)
      (quarter (axisIndex a) (evenCoord m c)) := by
  intro s
  change slotOf (evenCoord m) (Cube.rotateLayer a c s).val =
    quarter (axisIndex a) (evenCoord m c) (slotOf (evenCoord m) s.val)
  simp only [quarter, slotOf_coordinate, (evenCoord m).injective.eq_iff, evenCoordinate_eq]
  by_cases h : Cube.coordinate a s.val.1 = c
  · simp only [Cube.rotateLayer, h, ite_true]
    have hslot : Cube.rotateSlot a s.val =
        (cubeRotate Cube.reflect a s.val.1, Cube.rotateFace a s.val.2) := by
      rcases s with ⟨⟨⟨x, y, z⟩, d, sign⟩, hs⟩
      cases a <;> rfl
    rw [hslot]
    exact (slotOf_rotate (evenCoord m) Cube.reflect (signedIndex_reflect le_rfl) a s.val).symm
  · simp only [Cube.rotateLayer, h, ite_false]

private theorem odd_quarter {m : ℕ} (a : Cube.Axis) (c : Cube.Odd.Coord m) :
    Function.Semiconj (fun s : Cube.Odd.Sticker m => (oddSticker s).val) (Cube.Odd.rotateLayer a c)
      (quarter (axisIndex a) (oddCoord m c)) := by
  intro s
  change slotOf (oddCoord m) (Cube.Odd.rotateLayer a c s).val =
    quarter (axisIndex a) (oddCoord m c) (slotOf (oddCoord m) s.val)
  simp only [quarter, slotOf_coordinate, (oddCoord m).injective.eq_iff, oddCoordinate_eq]
  by_cases h : Cube.Odd.coordinate a s.val.1 = c
  · simp only [Cube.Odd.rotateLayer, h, ite_true]
    have hslot : Cube.Odd.rotateSlot a s.val =
        (cubeRotate Cube.Odd.reflect a s.val.1, Cube.rotateFace a s.val.2) := by
      rcases s with ⟨⟨⟨x, y, z⟩, d, sign⟩, hs⟩
      cases a <;> rfl
    rw [hslot]
    exact (slotOf_rotate (oddCoord m) Cube.Odd.reflect oddIndex_reflect a s.val).symm
  · simp only [Cube.Odd.rotateLayer, h, ite_false]

private theorem even_before {m : ℕ} (t : Cube.Move m) (s : Cube.Sticker m) :
    before (moveOf (evenCoord m) t) (evenSticker s) = evenSticker ((Cube.permutation t).symm s) := by
  rcases t with ⟨a, c, angle⟩
  apply Subtype.ext
  have h := ((even_quarter a c).iterate_right (3 - (angleIndex angle).val)) s
  cases angle with
  | positive => exact h.symm
  | half =>
    change _ = (evenSticker ((Cube.permutation (a, c, .half))⁻¹ s)).val
    rw [show (Cube.permutation (a, c, .half))⁻¹ = Cube.permutation (a, c, .half) from
      (Cube.inverse_perm (m := m) (a, c, .half)).symm]
    exact h.symm
  | negative => exact h.symm

private theorem odd_before {m : ℕ} (t : Cube.Odd.Move m) (s : Cube.Odd.Sticker m) :
    before (moveOf (oddCoord m) t) (oddSticker s) = oddSticker ((Cube.Odd.permutation t).symm s) := by
  rcases t with ⟨a, c, angle⟩
  apply Subtype.ext
  have h := ((odd_quarter a c).iterate_right (3 - (angleIndex angle).val)) s
  cases angle with
  | positive => exact h.symm
  | half =>
    change _ = (oddSticker ((Cube.Odd.permutation (a, c, .half))⁻¹ s)).val
    rw [show (Cube.Odd.permutation (a, c, .half))⁻¹ = Cube.Odd.permutation (a, c, .half) from
      (Cube.Odd.inverse_perm (m := m) (a, c, .half)).symm]
    exact h.symm
  | negative => exact h.symm

/-! ### Transfer the solutions and combine the parity cases -/

private theorem execute_map {n : ℕ} {M S : Type}
    (move : M → Move n) (sticker : S → Sticker n) (permutation : M → Equiv.Perm S)
    (hbefore : ∀ t s, before (move t) (sticker s) = sticker ((permutation t).symm s))
    (word : List M) (q : Coloring n) (s : S) :
    execute (word.map move) q (sticker s) = q (sticker ((eval permutation word).symm s)) := by
  induction word generalizing q s with
  | nil => rfl
  | cons t ts ih =>
    change execute (ts.map move) (fun s => q (before (move t) s)) (sticker s) = _
    rw [ih, hbefore, eval_cons]
    rfl

private theorem transfer {n : ℕ} {M S : Type}
    (move : M → Move n) (sticker : S → Sticker n) (permutation : M → Equiv.Perm S)
    (home : S → Cube.Face) (hm : Function.Surjective move) (hs : Function.Surjective sticker)
    (hbefore : ∀ t s, before (move t) (sticker s) = sticker ((permutation t).symm s))
    (hhome : ∀ s, solved (sticker s) = faceOf (home s))
    {bound : ℝ}
    (upper : ∀ w : List M, ∃ u : List M,
      (home ∘ (eval permutation w).symm) ∘ (eval permutation u).symm = home ∧
      (u.length : ℝ) ≤ bound)
    (scramble : List (Move n)) :
    ∃ solution : List (Move n), execute solution (execute scramble solved) = solved ∧
      (solution.length : ℝ) ≤ bound := by
  obtain ⟨w, rfl⟩ := hm.list_map scramble
  obtain ⟨u, hu, hlen⟩ := upper w
  refine ⟨u.map move, ?_, by simpa only [List.length_map] using hlen⟩
  funext s
  obtain ⟨s, rfl⟩ := hs s
  simp only [execute_map move sticker permutation hbefore, hhome]
  exact congrArg faceOf (congrFun hu s)

theorem large_cube_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q : Coloring n,
      (∃ scramble : List (Move n), execute scramble solved = q) →
      ∃ solution : List (Move n), execute solution q = solved ∧
        (solution.length : ℝ) ≤ (30.5 + ε) * (n : ℝ) ^ 2 / Real.logb 2 n := by
  obtain ⟨evenStart, he⟩ := eventually_atTop.mp (Cube.even_cube_upper ε hε)
  obtain ⟨oddStart, ho⟩ := eventually_atTop.mp (Cube.Odd.odd_cube_upper ε hε)
  refine ⟨2 * (max evenStart oddStart + 1) + 1, ?_⟩
  rintro n hn q ⟨scramble, rfl⟩
  have hside : ∃ m, n = evenSide m ∨ n = oddSide m := by
    refine ⟨n / 2 - 1, ?_⟩
    dsimp [evenSide, oddSide]
    omega
  have hcoef : (61 / 2 : ℝ) = 30.5 := by norm_num
  rcases hside with ⟨m, rfl | rfl⟩
  · have hm : evenStart ≤ m := by
      have := le_max_left evenStart oddStart
      dsimp [evenSide] at hn
      omega
    obtain ⟨u, hu, hlen⟩ := transfer (moveOf (evenCoord m)) evenSticker Cube.permutation
      (fun s => s.val.2) (moveOf_surjective _) (evenSticker_surjective m)
      even_before (fun _ => rfl) (he m hm) scramble
    exact ⟨u, hu, by simpa [hcoef, lg] using hlen⟩
  · have hm : oddStart ≤ m := by
      have := le_max_right evenStart oddStart
      dsimp [oddSide] at hn
      omega
    obtain ⟨u, hu, hlen⟩ := transfer (moveOf (oddCoord m)) oddSticker Cube.Odd.permutation
      (fun s => s.val.2) (moveOf_surjective _) (oddSticker_surjective m)
      odd_before (fun _ => rfl) (ho m hm) scramble
    exact ⟨u, hu, by simpa [hcoef, lg] using hlen⟩

end Rubik.AbstractBridge
