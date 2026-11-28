module

public import Rubik.OddHTMCornerTwelveCore
import Mathlib.Tactic

/-! Verify the setup words and their relative actions with checked sticker images. -/

public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup

open WordCertificate

/-- Sticker index of the oriented reference marker. -/
@[expose] def markerIndex (i : Fin 24) : Fin 54 :=
  (#v[28, 29, 27, 49, 48, 50, 31, 30, 32, 52, 53, 51,
    20, 19, 21, 41, 42, 40, 23, 24, 22, 44, 43, 45] : Vector (Fin 54) 24)[i.val]

/-- Sticker index of the zero-twist marker on a corner. -/
@[expose] def zeroMarkerIndex (i : CornerIndex) : Fin 54 :=
  (#v[28, 49, 31, 52, 20, 41, 23, 44] : Vector (Fin 54) 8)[i.val]

/-- Express an anchor-preserving turn in the full turn alphabet. -/
@[expose] def anchorCode (t : Fin 9) : Fin 18 :=
  (#v[0, 1, 2, 9, 10, 11, 12, 13, 14] : Vector (Fin 18) 9)[t.val]

/-- The code of the inverse outer turn. -/
@[expose] def inverseCode (t : Fin 18) : Fin 18 :=
  Fin.ofNat 18 (3 * (t.val / 3) + (2 - t.val % 3))

private theorem markerIndex_matches (i : Fin 24) :
    stickerAt (markerIndex i) = cornerSticker (marker i) := by
  fin_cases i <;> rfl

private theorem zeroMarkerIndex_matches (i : CornerIndex) :
    stickerAt (zeroMarkerIndex i) = cornerSticker (i, 0) := by
  fin_cases i <;> rfl

private theorem anchorCode_matches (t : Fin 9) : turnAt (anchorCode t) = anchorTurn t := by
  fin_cases t <;> rfl

private theorem inverseCode_matches (t : Fin 18) : turnAt (inverseCode t) = inverseTurn (turnAt t) := by
  fin_cases t <;> rfl

private theorem undo_as_codes (w : List (Fin 18)) :
    (w.reverse.map inverseCode).map turnAt = undo inverseTurn (w.map turnAt) := by
  simp only [undo, List.map_reverse, List.map_map, Function.comp_def, inverseCode_matches]

private theorem anchored_as_codes (w : List (Fin 9)) :
    (w.map anchorCode).map turnAt = w.map anchorTurn := by
  simp only [List.map_map, Function.comp_def, anchorCode_matches]

/-- Replay a word in the checked sticker-image table. -/
@[expose] def applyWord : List (Fin 18) → Fin 54 → Fin 54
  | [], i => i
  | t :: w, i => applyWord w (moveImages t)[i.val]

private theorem applyWord_matches (w : List (Fin 18)) (i : Fin 54) :
    stickerAt (applyWord w i) = eval action (w.map turnAt) (stickerAt i) := by
  induction w generalizing i with
  | nil => rfl
  | cons t w ih =>
    simp only [applyWord, ih, move_matches t i, List.map_cons, eval_cons, Equiv.Perm.mul_apply]

private def checkSetup (i : Fin 24) (w : List (Fin 18)) : Bool :=
  decide (w.length ≤ 2) && applyWord w (markerIndex i) == 28

/-- Check that the correction agrees with the relative setup action at the corner markers. -/
@[expose] def checkRelative (base : List (Fin 18)) (alt : Alternative) : Bool :=
  (List.finRange 8).all fun k =>
    applyWord (alt.correction.map anchorCode) (zeroMarkerIndex k) ==
      applyWord (alt.setup.reverse.map inverseCode ++ base) (zeroMarkerIndex k)

private def checkGeometryIndices (i : Fin 24) : Bool :=
  let p := plans[i.val]
  checkSetup i p.base && p.alternatives.all fun alt =>
    checkSetup i alt.setup && checkRelative p.base alt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem geometryIndicesChecked (i : Fin 24) : checkGeometryIndices i = true := by
  fin_cases i <;> decide +kernel

/-- A checked marker image sends the reference marker to its home sticker. -/
theorem setup_matches {i : Fin 24} {w : List (Fin 18)}
    (h : applyWord w (markerIndex i) = 28) :
    (wordCornerAction (w.map turnAt)).onSticker (marker i) = (0, 0) := by
  apply cornerSticker_injective
  rw [wordCornerAction_apply, ← markerIndex_matches, ← applyWord_matches, h]
  exact markerIndex_matches 0

private theorem relative_matches {base : List (Fin 18)} {alt : Alternative} {k : CornerIndex}
    (h : applyWord (alt.correction.map anchorCode) (zeroMarkerIndex k) =
      applyWord (alt.setup.reverse.map inverseCode ++ base) (zeroMarkerIndex k)) :
    (wordCornerAction (alt.correction.map anchorTurn)).onSticker (k, 0) =
      (wordCornerAction (undo inverseTurn (alt.setup.map turnAt) ++ base.map turnAt)).onSticker (k, 0) := by
  apply cornerSticker_injective
  rw [wordCornerAction_apply, wordCornerAction_apply, ← anchored_as_codes, ← undo_as_codes,
    ← List.map_append, ← zeroMarkerIndex_matches, ← applyWord_matches, ← applyWord_matches, h]

/-- A checked relative action agrees on all corners. -/
theorem relative_of_check {base : List (Fin 18)} {alt : Alternative}
    (h : checkRelative base alt = true) :
    wordCornerAction (alt.correction.map anchorTurn) =
      wordCornerAction (undo inverseTurn (alt.setup.map turnAt) ++ base.map turnAt) := by
  apply action_eq_of_markers
  intro k
  exact relative_matches (beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_finRange k)))

theorem geometryChecked (i : Fin 24) : checkGeometry i = true := by
  have h := geometryIndicesChecked i
  simp only [checkGeometryIndices, checkSetup, checkRelative, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  simp only [checkGeometry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨h.1.1, setup_matches h.1.2⟩, ?_⟩
  intro alt ha
  obtain ⟨hsetup, hrelative⟩ := h.2 alt ha
  exact ⟨⟨hsetup.1, setup_matches hsetup.2⟩, fun k hk => relative_matches (hrelative k hk)⟩

end Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup
