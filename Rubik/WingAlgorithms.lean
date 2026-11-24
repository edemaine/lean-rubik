module

public import Rubik.WingParity
public import Rubik.WingCycleRecipes
public meta import Rubik.WingCycleRecipes
public import Rubik.CenterCycles
public import Rubik.ExceptionalBatch
public import Rubik.StickerCoverage
public meta import Rubik.CenterCycles
public meta import Rubik.WingParity
public meta import Rubik.ExceptionalBatch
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

def wingCycleWord (t : CenterTriple) : List (Move 2) :=
  let code := wingRecipeCode t.1 t.2.1 t.2.2
  if code = 0 then []
  else
    let index := code - 1
    let base := wingBaseWord (wingRecipeBase code)
    let faces := wingRotations[index / 2 % 24]?.getD #[]
    let word := base.map (reorient faces)
    if index % 2 = 0 then word else undo inverse word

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
  · split <;> simp only [undo_length, List.length_map, wingBaseWord_length]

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

theorem wingCycleWords_check :
    wingTriples.all (fun t => checkWing t (wingCycleWord t)) = true := by
  decide +native

theorem wingCycleWords_histogram :
    ([8, 9, 10, 12, 13] : List ℕ).map
      (fun n => wingTriples.countP (fun t => (wingCycleWord t).length == n)) =
      [2112, 912, 448, 384, 192] := by
  decide +native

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
