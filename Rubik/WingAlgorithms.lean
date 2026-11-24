module

public import Rubik.WingParity
public import Rubik.WingCycleRecipes
public import Rubik.FrameMoves
public meta import Rubik.WingCycleRecipes
public import Rubik.CenterCycles
public import Rubik.ExceptionalBatch
public import Rubik.StickerCoverage
public meta import Rubik.CenterCycles
public meta import Rubik.WingParity
public meta import Rubik.ExceptionalBatch
import Rubik.BatchUndo
import Mathlib.Tactic

/-! The wing algorithms from Table D.2 and their physical batch certificates. -/

@[expose] public section

namespace Rubik.Cube

open Equiv.Perm

def wingStickerSide {m : ℕ} (d : Fin (m + 1)) : WingPosition → Bool → Sticker m
  | (.x, x, y, z), false => ⟨(wingPosition d (.x, x, y, z), (.y, y)), rfl⟩
  | (.x, x, y, z), true => ⟨(wingPosition d (.x, x, y, z), (.z, z)), rfl⟩
  | (.y, x, y, z), false => ⟨(wingPosition d (.y, x, y, z), (.z, z)), rfl⟩
  | (.y, x, y, z), true => ⟨(wingPosition d (.y, x, y, z), (.x, x)), rfl⟩
  | (.z, x, y, z), false => ⟨(wingPosition d (.z, x, y, z), (.x, x)), rfl⟩
  | (.z, x, y, z), true => ⟨(wingPosition d (.z, x, y, z), (.y, y)), rfl⟩

/-- Index the two wing stickers by a label preserved under proper rotations. -/
def wingSticker {m : ℕ} (d : Fin (m + 1)) (p : WingPosition) (b : Bool) : Sticker m :=
  wingStickerSide d p (b ^^ p.2.1 ^^ p.2.2.1 ^^ p.2.2.2)

def wingWire (i : Fin 24) : WingPosition :=
  (numberAxis (i.val / 8), i.val.testBit 2, i.val.testBit 1, i.val.testBit 0)

def wingTriplesAt (a : Fin 24) : List CenterTriple := do
  let b ← List.finRange 24
  let c ← List.finRange 24
  if a < b ∧ a < c ∧ b ≠ c then [(a, b, c)] else []

def wingTriples : List CenterTriple := (List.finRange 24).flatMap wingTriplesAt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem wingTriples_length : wingTriples.length = 4048 := by decide +kernel

/-- Table D.2 of arXiv:2611.11018, in table order. -/
def wingBaseTexts : List String := [
   "F D 2B' D' F' D 2B D'",
   "F' L' 2B L F L' 2B' L",
   "F D 2B2 D' F' D 2B2 D'",
   "F' L' 2B2 L F L' 2B2 L",
   "F D 2B D' F' D 2B' D'",
   "F' L' 2B' L F L' 2B L",
   "F D 2F' D' F' D 2F D'",
   "F' L' 2F L F L' 2F' L",
   "F D 2F2 D' F' D 2F2 D'",
   "F' L' 2F2 L F L' 2F2 L",
   "F D2 F' 2D F D2 F' 2D'",
   "F' L2 F 2L' F' L2 F 2L",
   "F D2 F' 2D2 F D2 F' 2D2",
   "F' L2 F 2L2 F' L2 F 2L2",
   "F D2 F' 2D' F D2 F' 2D",
   "F' L2 F 2L F' L2 F 2L'",
   "F D2 F' 2U F D2 F' 2U'",
   "F' L2 F 2R' F' L2 F 2R",
   "F D' 2B2 D F' D' 2B2 D",
   "F' L 2B2 L' F L 2B2 L'",
   "F D2 F' 2U2 F D2 F' 2U2",
   "F' L2 F 2R2 F' L2 F 2R2",
   "F D' 2F2 D F' D' 2F2 D",
   "F' L 2F2 L' F L 2F2 L'",
   "F D2 F' 2U' F D2 F' 2U",
   "F' L2 F 2R F' L2 F 2R'",
   "F D' F' 2D2 F D F' 2D2",
   "F' L F 2L2 F' L' F 2L2",
   "F D' F' 2D' F D F' 2D",
   "F' L F 2L F' L' F 2L'",
   "F D' F' 2U F D F' 2U'",
   "F' L F 2R' F' L' F 2R",
   "F D' F' 2U2 F D F' 2U2",
   "F' L F 2R2 F' L' F 2R2",
   "F 2D F' D2 F 2D' F' D2",
   "F' 2L' F L2 F' 2L F L2",
   "F 2D F' U2 F 2D' F' U2",
   "F' 2L' F R2 F' 2L F R2",
   "F 2D2 F' D2 F 2D2 F' D2",
   "F' 2L2 F L2 F' 2L2 F L2",
   "F 2D2 F' U2 F 2D2 F' U2",
   "F' 2L2 F R2 F' 2L2 F R2",
   "F 2D' F' U2 F 2D F' U2",
   "F' 2L F R2 F' 2L' F R2",
   "F D 2B D' F D 2B' D' F2",
   "F' L' 2B' L F' L' 2B L F2",
   "F D 2B' D' F D 2B D' F2",
   "F D 2F D' F D 2F' D' F2",
   "F D 2B D' F2 D 2B' D' F",
   "F' L' 2B' L F2 L' 2B L F'",
   "F D F 2D F' D' F 2D' F2",
   "F' L' F' 2L' F L F' 2L F2",
   "F D2 F 2D F' D2 F 2D' F2",
   "F' L2 F' 2L' F L2 F' 2L F2",
   "F D' F 2D F' D F 2D' F2",
   "F' L F' 2L' F L' F' 2L F2",
   "F D' F 2D2 F' D F 2D2 F2",
   "F' L F' 2L2 F L' F' 2L2 F2",
   "F 2D F D2 F' 2D' F D2 F2",
   "F 2D F U F' 2D' F U' F2",
   "F' 2L' F' R' F 2L F' R F2",
   "F 2D2 F D F' 2D2 F D' F2",
   "F 2D2 F U F' 2D2 F U' F2",
   "F B D F' 2D' F D' F' 2D B'",
   "F B D F' 2U F D' F' 2U' B'",
   "F B D' F' 2D' F D F' 2D B'",
   "F' B' L F 2L F' L' F 2L' B",
   "F B 2D2 F' D F 2D2 F' D' B'",
   "F' B' 2L2 F L' F' 2L2 F L B",
   "F B' D F' 2D' F D' F' 2D B",
   "F' B L' F 2L F' L F 2L' B'",
   "F D R' 2D2 R D' R' 2D2 R F'",
   "F D R' 2U2 R D' R' 2U2 R F'",
   "F D2 L' 2D' L D2 L' 2D L F'",
   "F' L2 D 2L D' L2 D 2L' D' F",
   "F D B2 L' 2F L B2 L' 2F' L D' F'",
   "F D' L F' D 2L D' F L' D F' 2L'",
   "F' L D' F L' 2D' L F' D L' F 2D",
   "F D' L F' D 2L2 D' F L' D F' 2L2",
   "F D' L 2F2 L' D F' L D' 2F2 D L'",
   "F' L D' 2F2 D L' F D' L 2F2 L' D",
   "F D' L 2F' L' D F' L D' 2F D L'",
   "F' L D' 2F D L' F D' L 2F' L' D",
   "F D L' F 2D' F' L D' F L' 2D L F2",
   "F' L' D F' 2L F D' L F' D 2L' D' F2",
   "F D L' F 2U F' L D' F L' 2U' L F2",
   "F' L' D F' 2R' F D' L F' D 2R D' F2"]

def wingBaseWord (i : Fin 87) : List (Move 2) :=
  unpackReferenceWord (wingRecipeBaseLength i) wingRecipeBaseCodes[i]

def wingBaseWords : List (List (Move 2)) := (List.finRange 87).map wingBaseWord

theorem wingBaseWords_length : wingBaseWords.length = 87 := by simp [wingBaseWords]

private theorem unpackReferenceWord_length (n code : Nat) :
    (unpackReferenceWord n code).length = n := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih =>
    simp only [unpackReferenceWord, List.length_cons, ih]

private theorem wingBaseWord_length (i : Fin 87) :
    (wingBaseWord i).length = wingRecipeBaseLength i :=
  unpackReferenceWord_length _ _

def wingRotations : List (Array ℕ) := do
  let axes ← ([0, 1, 2] : List ℕ).permutations
  let nx ← [false, true]
  let ny ← [false, true]
  let x := axes[0]?.getD 0
  let y := axes[1]?.getD 1
  let z := axes[2]?.getD 2
  let odd := ((decide (x > y) ^^ decide (x > z)) ^^ decide (y > z))
  let flipped := #[nx, ny, nx ^^ ny ^^ odd]
  [((List.range 6).map fun i =>
    let (a, side) := speffzFace i
    let k := axisNumber a
    (faceIndex (numberAxis (axes[k]?.getD 0), side ^^ flipped[k]?.getD false)).val).toArray]

def wingVariants : List (List (Move 2)) := do
  let w ← wingBaseWords
  let r ← wingRotations
  let v := w.map (reorient r)
  [v, undo inverse v]

def refWing (i : Fin 24) : Sticker 1 := wingSticker 1 (wingWire i) false

def wingAction (p : Equiv.Perm (Sticker 1)) (i : Fin 24) : Fin 24 :=
  let dest := (p (refWing i)).val.1
  ((List.finRange 24).find? fun j => (refWing j).val.1 == dest).getD i

/-- Each proper orientation as a short sequence of rigid quarter turns. -/
def wingRotationAxes : Vector (List Axis) 24 := #v[
  [],
  [.x, .x],
  [.y, .y],
  [.z, .z],
  [.x, .x, .z],
  [.z],
  [.z, .z, .z],
  [.y, .y, .z],
  [.y, .y, .y],
  [.x, .z, .x],
  [.y],
  [.x, .x, .y],
  [.x, .z],
  [.x, .x, .x, .z],
  [.x, .z, .z, .z],
  [.x, .y, .y, .z],
  [.x, .x, .z, .x],
  [.z, .x],
  [.x, .y],
  [.y, .z],
  [.x],
  [.x, .x, .x],
  [.x, .z, .z],
  [.x, .y, .y]
]

def wingRecipeAxes (code : Nat) : List Axis :=
  wingRotationAxes[Fin.ofNat 24 ((code - 1) / 2)]

def wingRecipeWord (code : Nat) : List (Move 2) :=
  let base := wingBaseWord (wingRecipeBase code)
  let word := base.map (rotateMoveWord (wingRecipeAxes code))
  if (code - 1) % 2 = 0 then word else undo inverse word

def wingCycleWord (t : CenterTriple) : List (Move 2) :=
  let code := wingRecipeCode t.1 t.2.1 t.2.2
  if code = 0 then [] else wingRecipeWord code

def wingCycleWords : Std.HashMap CenterTriple (List (Move 2)) :=
  wingTriples.foldl (fun table t => table.insert t (wingCycleWord t)) ∅

def wingRecordedLength (t : CenterTriple) : Nat :=
  let code := wingRecipeCode t.1 t.2.1 t.2.2
  if code = 0 then 0 else wingRecipeBaseLength (wingRecipeBase code)

theorem wingCycleWord_length_eq (t : CenterTriple) :
    (wingCycleWord t).length = wingRecordedLength t := by
  unfold wingCycleWord wingRecordedLength
  dsimp only
  split
  · rfl
  · unfold wingRecipeWord
    dsimp only
    split <;> simp only [undo_length, List.length_map, wingBaseWord_length]

def wingSpot (s : Sticker 1) : Bool :=
  (List.finRange 24).any fun i =>
    (wingSticker 1 (wingWire i) false).val == s.val ||
    (wingSticker 1 (wingWire i) true).val == s.val

def checkWing (t : CenterTriple) (w : List (Move 2)) : Bool :=
  let p := cycle t.1 t.2.1 t.2.2
  let e := eval permutation (batchWord (m := 1) [1] [] w)
  decide (w.length ≤ 13) && (w.countP (fun v => v.2.1.1 == 1) == 2) &&
    (w.countP (fun v => v.2.1.1 == 0) == w.length - 2) &&
    (w.countP (fun v => v.2.1.1 == 2) == 0) &&
    ((moved (batchWord (m := 1) [] [] w)).card == 0) &&
    (List.finRange 24).all (fun i => [false, true].all fun b =>
      (e (wingSticker 1 (wingWire i) b)).val == (wingSticker 1 (wingWire (p i)) b).val) &&
    (((moved (batchWord (m := 1) [1] [] w)).filter fun s => wingSpot s = false).card == 0) &&
    checkBatch w 1

private def wingWireIndex : WingPosition → Fin 24
  | (a, x, y, z) =>
    Fin.ofNat 24 (8 * axisNumber a + 4 * x.toNat + 2 * y.toNat + z.toNat)

private def rotateWingPosition : Axis → WingPosition → WingPosition
  | .x, (a, x, y, z) => ((rotateFace .x (a, false)).1, x, !z, y)
  | .y, (a, x, y, z) => ((rotateFace .y (a, false)).1, z, y, !x)
  | .z, (a, x, y, z) => ((rotateFace .z (a, false)).1, !y, x, z)

private def rotateWingWire (r : Axis) (i : Fin 24) : Fin 24 :=
  wingWireIndex (rotateWingPosition r (wingWire i))

private theorem rotateWingWire_four (r : Axis) (i : Fin 24) :
    rotateWingWire r (rotateWingWire r (rotateWingWire r (rotateWingWire r i))) = i := by
  fin_cases i <;> cases r <;> rfl

private def wingFrameQuarter (r : Axis) : Equiv.Perm (Fin 24) where
  toFun := rotateWingWire r
  invFun i := rotateWingWire r (rotateWingWire r (rotateWingWire r i))
  left_inv := rotateWingWire_four r
  right_inv := rotateWingWire_four r

private theorem frameQuarter_wingSticker {m : Nat} (r : Axis) (d : Fin (m+1))
    (i : Fin 24) (b : Bool) :
    frameQuarter r (wingSticker d (wingWire i) b) =
      wingSticker d (wingWire (wingFrameQuarter r i)) b := by
  fin_cases i <;> cases r <;> cases b <;> rfl

private def wingFrameWord (axes : List Axis) : Equiv.Perm (Fin 24) :=
  eval wingFrameQuarter axes

private theorem frameWord_wingSticker {m : Nat} (axes : List Axis) (d : Fin (m+1))
    (i : Fin 24) (b : Bool) :
    frameWord axes (wingSticker d (wingWire i) b) =
      wingSticker d (wingWire (wingFrameWord axes i)) b := by
  induction axes generalizing i with
  | nil => rfl
  | cons r axes ih =>
    simp only [frameWord, wingFrameWord, eval_cons, Equiv.Perm.mul_apply]
    rw [frameQuarter_wingSticker]
    exact ih _

private theorem cycle_image {P : Type} [DecidableEq P] (r : Equiv.Perm P) (a b c i : P) :
    r (cycle a b c i) = cycle (r a) (r b) (r c) (r i) := by
  simp only [cycle, Equiv.Perm.mul_apply]
  have h (x y z : P) : r (Equiv.swap x y z) = Equiv.swap (r x) (r y) (r z) := by
    simp only [Equiv.swap_apply_def, Equiv.apply_eq_iff_eq]
    split_ifs <;> rfl
  rw [h, h]

private theorem moved_filter_zero_iff {m : Nat} (w : List (Move m))
    (filter : Sticker m → Prop) [DecidablePred filter] :
    ((moved w).filter filter).card = 0 ↔
      ∀ s, filter s → eval permutation w s = s := by
  constructor
  · exact fixes_of_moved_filter_empty w filter
  · intro h
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hmove, hp⟩ := Finset.mem_filter.mp hs
    exact (mem_moved _ _).mp hmove (h _ hp)

private theorem moved_zero_iff {m : Nat} (w : List (Move m)) :
    (moved w).card = 0 ↔ ∀ s, eval permutation w s = s := by
  simpa only [Finset.filter_true, forall_true_left] using moved_filter_zero_iff w (fun _ => True)

private theorem wingSpot_true_iff (s : Sticker 1) :
    wingSpot s = true ↔ ∃ (i : Fin 24) (b : Bool), wingSticker 1 (wingWire i) b = s := by
  simp only [wingSpot, List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true,
    beq_iff_eq, Subtype.ext_iff]
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨i, false, h⟩
    · exact ⟨i, true, h⟩
  · rintro ⟨i, b, h⟩
    cases b
    · exact ⟨i, Or.inl h⟩
    · exact ⟨i, Or.inr h⟩

private theorem wingSpot_frameWord (axes : List Axis) (s : Sticker 1) :
    wingSpot (frameWord axes s) = wingSpot s := by
  apply Bool.eq_iff_iff.mpr
  simp only [wingSpot_true_iff]
  constructor
  · rintro ⟨i, b, h⟩
    refine ⟨(wingFrameWord axes).symm i, b, (frameWord axes).injective ?_⟩
    rwa [frameWord_wingSticker, Equiv.apply_symm_apply]
  · rintro ⟨i, b, rfl⟩
    exact ⟨wingFrameWord axes i, b, (frameWord_wingSticker axes 1 i b).symm⟩

private theorem rotateMoveWord_depth {m : Nat} (axes : List Axis) (v : Move m) :
    (rotateMoveWord axes v).2.1.1 = v.2.1.1 := by
  induction axes generalizing v with
  | nil => rfl
  | cons r axes ih =>
    change (rotateMoveWord axes (rotateMove r v)).2.1.1 = _
    exact ih _

private theorem frameQuarter_speffz_preimage (r : Axis) (i : Fin 24) :
    ∃ j : Fin 24, frameQuarter r (speffz (m := 2) 1 2 j) = speffz 1 2 i := by
  cases r <;> fin_cases i <;> decide +kernel

private theorem frameWord_speffz_preimage (axes : List Axis) (i : Fin 24) :
    ∃ j : Fin 24, frameWord axes (speffz (m := 2) 1 2 j) = speffz 1 2 i := by
  induction axes generalizing i with
  | nil => exact ⟨i, rfl⟩
  | cons r axes ih =>
    obtain ⟨j, hj⟩ := ih i
    obtain ⟨k, hk⟩ := frameQuarter_speffz_preimage r j
    exact ⟨k, by simp only [frameWord, eval_cons, Equiv.Perm.mul_apply, hk]; exact hj⟩

private theorem reorientBatch_apply {m : Nat} (axes : List Axis) (rows cols : List (Fin (m + 1)))
    (word : List (Move 2)) (s : Sticker m) :
    eval permutation (batchWord rows cols (word.map (rotateMoveWord axes))) (frameWord axes s) =
      frameWord axes (eval permutation (batchWord rows cols word) s) :=
  congrArg (fun p : Equiv.Perm (Sticker m) => p s) (frameWord_batch axes rows cols word).symm

private theorem checkBatch_identity_iff (w : List (Move 2)) :
    checkBatch w 1 = true ↔
      ∀ rows ∈ referenceSubsets, ∀ cols ∈ referenceSubsets, ∀ i,
        eval permutation (batchWord rows cols w) (speffz (m := 2) 1 2 i) = speffz 1 2 i := by
  simp only [checkBatch, List.all_eq_true, Equiv.Perm.one_apply, ite_self,
    beq_iff_eq, Subtype.ext_iff, List.mem_finRange, true_implies]

private theorem checkWing_rotate (w : List (Move 2)) (a b c : Fin 24) (axes : List Axis)
    (h : checkWing (a, b, c) w = true) :
    checkWing (wingFrameWord axes a, wingFrameWord axes b, wingFrameWord axes c)
      (w.map (rotateMoveWord axes)) = true := by
  simp only [checkWing, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq,
    List.length_map, List.countP_map, Function.comp_def, rotateMoveWord_depth,
    moved_zero_iff, moved_filter_zero_iff, checkBatch_identity_iff] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨hlen, hrows⟩, houters⟩, hcols⟩, hquiet⟩, haction⟩, hoff⟩, hcent⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨hlen, hrows⟩, houters⟩, hcols⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro s
    obtain ⟨ref, rfl⟩ := (frameWord axes).surjective s
    rw [reorientBatch_apply, hquiet]
  · simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at haction ⊢
    intro i label hl
    let j := (wingFrameWord axes).symm i
    have h := Subtype.ext (haction j label hl)
    have hi : wingFrameWord axes j = i := (wingFrameWord axes).apply_symm_apply i
    rw [← hi, ← frameWord_wingSticker axes 1 j label, reorientBatch_apply, h,
      frameWord_wingSticker, cycle_image]
  · intro s hspot
    obtain ⟨ref, rfl⟩ := (frameWord axes).surjective s
    rw [wingSpot_frameWord] at hspot
    rw [reorientBatch_apply, hoff _ hspot]
  · intro rows hr cols hc i
    obtain ⟨j, hj⟩ := frameWord_speffz_preimage axes i
    rw [← hj, reorientBatch_apply, hcent _ hr _ hc]



private theorem inverse_depth (v : Move 2) : (inverse v).2.1.1 = v.2.1.1 := by
  obtain ⟨_, _, angle⟩ := v
  cases angle <;> rfl

private theorem referenceSubsets_nodup (s : List (Fin 3)) (hs : s ∈ referenceSubsets) : s.Nodup := by
  simp [referenceSubsets] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> decide

private theorem checkWing_undo (w : List (Move 2)) (a b c : Fin 24)
    (h : checkWing (a, b, c) w = true) :
    checkWing (a, c, b) (undo inverse w) = true := by
  simp only [checkWing, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq,
    moved_zero_iff, moved_filter_zero_iff, checkBatch_identity_iff,
    undo, List.length_map, List.length_reverse, List.countP_map, Function.comp_def,
    inverse_depth, List.countP_reverse] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨hlen, hrows⟩, houters⟩, hcols⟩, hquiet⟩, haction⟩, hoff⟩, hcent⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨hlen, hrows⟩, houters⟩, hcols⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro s
    change eval permutation (batchWord [] [] (undo inverse w)) s = s
    rw [eval_batchWord_undo _ _ (by simp) (by simp)]
    exact (Equiv.symm_apply_eq _).mpr (hquiet s).symm
  · simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at haction ⊢
    intro i label hl
    have hcyc : cycle a c b = (cycle a b c)⁻¹ := by
      simp [cycle, mul_inv_rev]
    have h := Subtype.ext (haction ((cycle a b c)⁻¹ i) label hl)
    change eval permutation (batchWord [1] [] w)
      (wingSticker 1 (wingWire ((cycle a b c).symm i)) label) =
      wingSticker 1 (wingWire (cycle a b c ((cycle a b c).symm i))) label at h
    rw [Equiv.apply_symm_apply] at h
    apply congrArg Subtype.val
    change eval permutation (batchWord [1] [] (undo inverse w)) (wingSticker 1 (wingWire i) label) =
      wingSticker 1 (wingWire (cycle a c b i)) label
    rw [eval_batchWord_undo _ _ (by simp) (by simp), hcyc]
    exact (Equiv.symm_apply_eq _).mpr h.symm
  · intro s hs
    change eval permutation (batchWord [1] [] (undo inverse w)) s = s
    rw [eval_batchWord_undo _ _ (by simp) (by simp)]
    exact (Equiv.symm_apply_eq _).mpr (hoff s hs).symm
  · intro rows hr cols hc i
    change eval permutation (batchWord rows cols (undo inverse w)) (speffz 1 2 i) = speffz 1 2 i
    rw [eval_batchWord_undo _ _ (referenceSubsets_nodup _ hr) (referenceSubsets_nodup _ hc)]
    exact (Equiv.symm_apply_eq _).mpr (hcent _ hr _ hc _).symm


private def wingBaseTriples : Vector CenterTriple 87 := #v[
  (5, 22, 15), (7, 11, 22), (5, 18, 15), (7, 11, 20),
  (4, 15, 5), (7, 11, 10), (0, 13, 1), (3, 9, 8),
  (1, 19, 13), (3, 9, 21), (4, 13, 9), (1, 10, 3),
  (4, 13, 8), (0, 10, 3), (4, 13, 12), (2, 10, 3),
  (0, 15, 14), (6, 8, 7), (1, 22, 13), (3, 9, 22),
  (0, 15, 10), (4, 8, 7), (5, 23, 15), (7, 11, 23),
  (0, 15, 11), (5, 8, 7), (8, 21, 13), (0, 19, 3),
  (12, 21, 13), (2, 19, 3), (14, 20, 15), (6, 18, 7),
  (10, 20, 15), (4, 18, 7), (0, 8, 5), (0, 11, 8),
  (2, 5, 7), (11, 15, 12), (0, 12, 5), (2, 11, 8),
  (2, 8, 7), (0, 15, 12), (2, 12, 7), (2, 15, 12),
  (3, 4, 15), (7, 13, 10), (3, 22, 15), (7, 23, 13),
  (4, 15, 9), (1, 10, 7), (8, 17, 15), (0, 17, 7),
  (0, 15, 8), (0, 8, 7), (8, 20, 15), (0, 18, 7),
  (12, 20, 15), (2, 18, 7), (4, 5, 7), (5, 23, 8),
  (0, 11, 23), (7, 16, 8), (5, 23, 12), (0, 16, 13),
  (4, 17, 15), (0, 21, 13), (3, 8, 19), (0, 5, 17),
  (8, 11, 17), (6, 16, 13), (3, 14, 16), (5, 13, 21),
  (1, 15, 20), (7, 21, 16), (15, 19, 16), (8, 13, 14),
  (1, 3, 5), (9, 13, 11), (1, 2, 5), (1, 5, 23),
  (9, 11, 23), (1, 5, 10), (4, 9, 11), (11, 17, 16),
  (5, 17, 16), (9, 16, 17), (1, 16, 17)
]
set_option maxRecDepth 12288 in
set_option maxHeartbeats 0 in
private theorem wingBaseWord_check (i : Fin 87) :
    checkWing wingBaseTriples[i] (wingBaseWord i) = true := by
  fin_cases i <;> decide +kernel


private theorem cycle_rotate {a b c : Fin 24} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cycle b c a = cycle a b c := by
  apply Equiv.ext
  intro k
  rcases eq_or_ne k a with rfl | ha
  · simp [cycle, Equiv.swap_apply_of_ne_of_ne, hab, hab.symm, hac, hbc]
  rcases eq_or_ne k b with rfl | hb
  · simp [cycle, Equiv.swap_apply_of_ne_of_ne, hac.symm, hbc.symm]
  rcases eq_or_ne k c with rfl | hc
  · simp [cycle, Equiv.swap_apply_of_ne_of_ne, hac.symm, hbc.symm]
  · simp [cycle, Equiv.swap_apply_of_ne_of_ne, ha, hb, hc]

private theorem canonicalTriple_cycle (a b c : Fin 24)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let t := canonicalTriple a b c
    cycle t.1 t.2.1 t.2.2 = cycle a b c := by
  dsimp only
  unfold canonicalTriple
  split
  · rfl
  · split
    · exact cycle_rotate hab hac hbc
    · exact (cycle_rotate hbc hab.symm hac.symm).trans (cycle_rotate hab hac hbc)

private theorem checkWing_canonical (a b c : Fin 24) (w : List (Move 2))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hw : checkWing (a,b,c) w = true) :
    checkWing (canonicalTriple a b c) w = true := by
  unfold checkWing
  rw [canonicalTriple_cycle a b c hab hac hbc]
  exact hw

private def wingRecipeTriple (code : Nat) : CenterTriple :=
  let (a, b, c) := wingBaseTriples[wingRecipeBase code]
  let p := wingFrameWord (wingRecipeAxes code)
  if (code - 1) % 2 = 0 then canonicalTriple (p a) (p b) (p c)
  else canonicalTriple (p a) (p c) (p b)

set_option maxRecDepth 4096 in
private theorem wingBaseTriple_distinct (i : Fin 87) :
    let t := wingBaseTriples[i]
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  fin_cases i <;> decide +kernel

private theorem wingRecipeWord_check (code : Nat) :
    checkWing (wingRecipeTriple code) (wingRecipeWord code) = true := by
  let base := wingRecipeBase code
  let t := wingBaseTriples[base]
  let p := wingFrameWord (wingRecipeAxes code)
  have ⟨hab,hac,hbc⟩ := wingBaseTriple_distinct base
  have h := checkWing_rotate (wingBaseWord base) t.1 t.2.1 t.2.2 (wingRecipeAxes code)
    (wingBaseWord_check base)
  unfold wingRecipeTriple wingRecipeWord
  dsimp only
  split
  · exact checkWing_canonical _ _ _ _ (p.injective.ne hab) (p.injective.ne hac) (p.injective.ne hbc) h
  · exact checkWing_canonical _ _ _ _ (p.injective.ne hac) (p.injective.ne hab) (p.injective.ne hbc.symm)
      (checkWing_undo _ _ _ _ h)

private def wingRecipeCovers (t : CenterTriple) : Bool :=
  let code := wingRecipeCode t.1 t.2.1 t.2.2
  (code != 0) && decide (wingRecipeTriple code = t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem wingRecipeCovers_row (a : Fin 24) :
    (wingTriplesAt a).all wingRecipeCovers = true := by
  fin_cases a <;> decide +kernel

private theorem wingRecipeCovers_of_mem (t : CenterTriple) (ht : t ∈ wingTriples) :
    wingRecipeCovers t = true := by
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp ht
  exact List.all_eq_true.mp (wingRecipeCovers_row a) t ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem wingCycleWords_check :
    wingTriples.all (fun t => checkWing t (wingCycleWord t)) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  let code := wingRecipeCode t.1 t.2.1 t.2.2
  have h : code ≠ 0 ∧ wingRecipeTriple code = t := by
    simpa only [wingRecipeCovers, Bool.and_eq_true_iff, bne_iff_ne, decide_eq_true_eq] using
      wingRecipeCovers_of_mem t ht
  change checkWing t (if code = 0 then [] else wingRecipeWord code) = true
  rw [ite_eq_right h.1]
  exact h.2 ▸ wingRecipeWord_check code

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem wingCycleWords_histogram :
    ([8, 9, 10, 12, 13] : List ℕ).map
      (fun n => wingTriples.countP (fun t => (wingCycleWord t).length == n)) =
      [2112, 912, 448, 384, 192] := by
  simp only [wingCycleWord_length_eq]
  decide +kernel

theorem wingCycleWord_correct (t : CenterTriple) (ht : t ∈ wingTriples) :
    checkWing t (wingCycleWord t) = true :=
  List.all_eq_true.mp wingCycleWords_check t ht

def wingBatchWord {m : ℕ} (depths : List (Fin (m + 1))) (t : CenterTriple) : List (Move m) :=
  batchWord depths [] (wingCycleWord t)

theorem wingBatchWord_length {m : ℕ} (depths : List (Fin (m + 1)))
    (t : CenterTriple) (ht : t ∈ wingTriples) :
    (wingBatchWord depths t).length = (wingCycleWord t).length - 2 + 2 * depths.length := by
  have h := wingCycleWord_correct t ht
  simp only [checkWing, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at h
  rw [wingBatchWord, batchWord_length, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2]
  simp

theorem liftOne_wingSticker {m : ℕ} (d : Fin (m + 1)) (p : WingPosition) (b : Bool) :
    liftOne d (wingSticker 1 p b) = wingSticker d p b := by
  unfold wingSticker
  generalize (b ^^ p.2.1 ^^ p.2.2.1 ^^ p.2.2.2) = side
  rcases p with ⟨a, x, y, z⟩
  cases a <;> cases side <;> rfl

private theorem wingBatchWord_projection {m : ℕ} {d : Fin (m + 1)}
    (hd : d ≠ 0) (ds : List (Fin (m + 1))) (hn : ds.Nodup) (hz : 0 ∉ ds) (t : CenterTriple) :
    eval (projectMove d) (wingBatchWord ds t) =
      if d ∈ ds then eval permutation (wingBatchWord [1] t) else
        eval permutation (wingBatchWord [] t) := by
  unfold wingBatchWord
  rw [eval_projectBatch hd ds [] hn (by simp) hz (by simp)]
  by_cases h : d ∈ ds <;> simp [activeDepth, h]

private theorem wingBatchWord_empty (t : CenterTriple) (ht : t ∈ wingTriples) :
    eval permutation (wingBatchWord (m := 1) [] t) = 1 := by
  have h := wingCycleWord_correct t ht
  simp only [checkWing, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at h
  have hzero := h.1.1.1.2
  apply Equiv.ext
  intro s
  change eval permutation (wingBatchWord (m := 1) [] t) s = s
  apply fixes_of_moved_filter_empty (wingBatchWord (m := 1) [] t) (fun _ => True)
  · simpa only [Finset.filter_true, wingBatchWord] using hzero
  · trivial

/-- Each selected depth applies the same oriented wing 3-cycle. -/
theorem wingBatchWord_action {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (ds : List (Fin (m + 1))) (hn : ds.Nodup) (hz : 0 ∉ ds)
    (t : CenterTriple) (ht : t ∈ wingTriples) (i : Fin 24) (b : Bool) :
    eval permutation (wingBatchWord ds t) (wingSticker d (wingWire i) b) =
      wingSticker d (wingWire (if d ∈ ds then cycle t.1 t.2.1 t.2.2 i else i)) b := by
  rw [← liftOne_wingSticker d (wingWire i) b, ← liftOne_projectWord hd,
    wingBatchWord_projection hd ds hn hz,
    ← liftOne_wingSticker d (wingWire (if d ∈ ds then cycle t.1 t.2.1 t.2.2 i else i)) b]
  by_cases hm : d ∈ ds
  · simp only [hm, ite_true]
    congr 1
    have h := wingCycleWord_correct t ht
    simp only [checkWing, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at h
    have hi := List.all_eq_true.mp h.1.1.2 i (List.mem_finRange i)
    exact Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp hi b (by cases b <;> simp)))
  · simp [hm, wingBatchWord_empty t ht]

/-- The wing batch preserves every off-diagonal center orbit. -/
theorem wingBatchWord_fixes_centers {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e)
    (ds : List (Fin (m + 1))) (hn : ds.Nodup) (hz : 0 ∉ ds)
    (t : CenterTriple) (ht : t ∈ wingTriples) (i : Fin 24) :
    eval permutation (wingBatchWord ds t) (speffz d e i) = speffz d e i := by
  have h := wingCycleWord_correct t ht
  simp only [checkWing, Bool.and_eq_true_iff] at h
  simpa [wingBatchWord] using
    checkBatch_correct (wingCycleWord t) 1 h.2 hd he hde ds [] hn (by simp) hz (by simp) i

/-- Outside the selected wing orbits the entire sticker position is preserved. -/
theorem wingBatchWord_fixes {m : ℕ} (hm : 0 < m) (ds : List (Fin (m + 1)))
    (hn : ds.Nodup) (hz : 0 ∉ ds) (t : CenterTriple) (ht : t ∈ wingTriples)
    (s : Sticker m)
    (hs : ∀ d ∈ ds, ∀ i : Fin 24, ∀ b : Bool, wingSticker d (wingWire i) b ≠ s) :
    eval permutation (wingBatchWord ds t) s = s := by
  rcases sticker_covered hm s with ⟨i, hi⟩ | ⟨i, j, k, hij, rfl⟩
  · obtain ⟨ref, rfl⟩ := liftOne_surjective_on i.succ s hi
    rw [← liftOne_projectWord (Fin.succ_ne_zero i),
      wingBatchWord_projection (Fin.succ_ne_zero i) ds hn hz]
    by_cases ha : i.succ ∈ ds
    · rw [ite_eq_left ha]
      congr 1
      have h := wingCycleWord_correct t ht
      simp only [checkWing, Bool.and_eq_true_iff, beq_iff_eq] at h
      apply fixes_of_moved_filter_empty _ _ h.1.2
      apply Bool.eq_false_iff.mpr
      intro hw
      obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hw
      simp only [Bool.or_eq_true] at hk
      rcases hk with he | he
      · exact hs _ ha k false ((liftOne_wingSticker _ _ _).symm.trans
          (congrArg (liftOne i.succ) (Subtype.ext (beq_iff_eq.mp he))))
      · exact hs _ ha k true ((liftOne_wingSticker _ _ _).symm.trans
          (congrArg (liftOne i.succ) (Subtype.ext (beq_iff_eq.mp he))))
    · simp [ha, wingBatchWord_empty t ht]
  · exact wingBatchWord_fixes_centers (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
      (fun h => hij (Fin.succ_injective _ h)) ds hn hz t ht k

end Rubik.Cube
