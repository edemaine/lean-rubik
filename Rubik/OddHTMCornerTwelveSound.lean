module

public import Rubik.OddHTMCornerTwelveCore
public import Rubik.OddHTMCornerAnchorCertificate
import Mathlib.Tactic

public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup

open Checks Network WordCertificate

private def twistCheck (t : Fin 9) : Bool :=
  (List.finRange 729).all fun q =>
    (packedTwist t q).val == routeIndex (routes (inverseAnchor t)) q.val

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem twistChecked (t : Fin 9) : twistCheck t = true := by
  fin_cases t <;> decide +kernel

private theorem inverseInverse (t : Fin 9) : inverseAnchor (inverseAnchor t) = t := by
  fin_cases t <;> decide +kernel

private theorem packedTwist_eq (t : Fin 9) (q : Fin 729) :
    packedTwist t q = denseTwistStep t q := by
  apply Fin.ext
  have h := List.all_eq_true.mp (twistChecked t) q (List.mem_finRange q)
  have hroute := allRoutes_checked (inverseAnchor t)
  simp only [routeCheck, Bool.and_eq_true] at hroute
  exact (beq_iff_eq.mp h).trans (by
    rw [beq_iff_eq.mp (List.all_eq_true.mp hroute.2 q (List.mem_finRange q)), inverseInverse])

private theorem fastStep_eq (t : Fin 9) (k : Key) :
    fastStep t (denseKey k) = denseKey (step (anchorTurn t) k) := by
  apply Prod.ext
  · apply Fin.ext
    let p := (denseKey k).1
    have h := allPredecessors_checked (inverseAnchor t) (rowBlock p)
    have he := List.all_eq_true.mp h (rowOffset p) (List.mem_finRange _)
    change (predecessor (inverseAnchor t) (rowBlock p) (rowOffset p)).val =
      ((permIndex 7) (step (anchorTurn t) k).1).val
    rw [beq_iff_eq.mp he, inverseInverse, rowIndex]
    exact densePermStep_correct t k
  · exact (packedTwist_eq t (twistIndex k.2)).trans (denseTwistStep_correct t k)

private theorem anchoredWord (w : List (Fin 9)) : Anchored (wordCornerAction (w.map anchorTurn)) := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons t w ih => exact anchored_comp ih (anchorTurn_anchored t)

theorem shift_eq (a : CornerAction) (ha : Anchored a) (w : List (Fin 9)) :
    shift (denseKey (encode a)) w =
      denseKey (encode (a.comp (wordCornerAction (w.map anchorTurn)))) := by
  induction w with
  | nil =>
    have he : a.comp (wordCornerAction (([] : List (Fin 9)).map anchorTurn)) = a := by
      apply action_eq_of_markers
      intro k
      simp [wordCornerAction, CornerAction.id, CornerAction.onSticker, CornerAction.comp]
    simp only [shift, List.foldr_nil, he]
  | cons t w ih =>
    change fastStep t (shift (denseKey (encode a)) w) = _
    rw [ih, fastStep_eq, step, decode_encode (anchored_comp ha (anchoredWord w))]
    have he : (a.comp (wordCornerAction (w.map anchorTurn))).comp
        (generatorCornerAction (anchorTurn t)) =
        a.comp (wordCornerAction ((t :: w).map anchorTurn)) := by
      apply action_eq_of_markers
      intro k
      simp only [List.map_cons, wordCornerAction, CornerAction.comp_apply]
    rw [he]

/-- Sending the reference sticker home makes the resulting occupant action anchored. -/
theorem anchored_after_setup (w v : List Turn) {e : CornerSticker}
    (he : (wordCornerAction w).onSticker (0, 0) = e)
    (hv : (wordCornerAction v).onSticker e = (0, 0)) :
    Anchored (cornerOccupants (w ++ v)) := by
  have h : eval action (w ++ v) (cornerSticker (0, 0)) = cornerSticker (0, 0) := by
    rw [← wordCornerAction_apply, wordCornerAction_append, CornerAction.comp_apply, he, hv]
  apply anchored_iff_marker.mpr
  apply cornerSticker_injective
  rw [cornerOccupants_apply]
  calc
    _ = (eval action (w ++ v)).symm (eval action (w ++ v) (cornerSticker (0, 0))) :=
      congrArg (eval action (w ++ v)).symm h.symm
    _ = _ := (eval action (w ++ v)).symm_apply_apply _

/-- The relative action between two setups acts on the right of the baseline occupants. -/
theorem shifted_occupants (w base alt correction : List Turn)
    (hcor : wordCornerAction correction = wordCornerAction (undo inverseTurn alt ++ base)) :
    cornerOccupants (w ++ alt) =
      (cornerOccupants (w ++ base)).comp (wordCornerAction correction) := by
  apply action_eq_of_markers
  intro i
  apply cornerSticker_injective
  rw [CornerAction.comp_apply, cornerOccupants_apply (w ++ alt),
    cornerOccupants_apply (w ++ base), hcor, wordCornerAction_apply]
  have he : (eval action (w ++ alt))⁻¹ =
      (eval action (w ++ base))⁻¹ * eval action (undo inverseTurn alt ++ base) := by
    simp only [eval_append, eval_undo _ _ inverseTurn_action]
    group
  change (eval action (w ++ alt))⁻¹ _ = (eval action (w ++ base))⁻¹ _
  rw [he, Equiv.Perm.mul_apply]

/-- A word realizing the occupant action solves the corners after the setup. -/
theorem solves_from_occupants (w setup answer : List Turn)
    (h : wordCornerAction answer = cornerOccupants (w ++ setup)) (e : CornerSticker) :
    eval action (w ++ (setup ++ answer)) (cornerSticker e) = cornerSticker e := by
  rw [← List.append_assoc, eval_append, Equiv.Perm.mul_apply, ← wordCornerAction_apply (w ++ setup) e,
    ← wordCornerAction_apply answer, h, cornerOccupants_apply, wordCornerAction_apply]
  exact (eval action (w ++ setup)).symm_apply_apply _

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem holesChecked (b : Fin 70) : checkHoles b = true := by
  fin_cases b <;> decide +kernel

theorem in_holes {p : Fin 5040} {q : Fin 729} (h : seen (p, q) = false) :
    (rowOffset p, q) ∈ holes[(rowBlock p).val] := by
  let b := rowBlock p
  let j := rowOffset p
  have hpack := congrArg (fun x : Nat => x.testBit (1024 * j.val + q.val))
    (beq_iff_eq.mp (holesChecked b))
  have hten : cornerLayers[10][b.val].testBit (1024 * j.val + q.val) = false := by
    rw [← rowAt_testBit _ b j (q.isLt.trans (by decide))]
    change (rowAt cornerLayers[10] (rowEquiv (rowBlock p, rowOffset p))).testBit q.val = false
    rw [rowIndex]
    exact h
  have heleven : cornerLayers[11][b.val].testBit (1024 * j.val + q.val) = true := by
    rw [← rowAt_testBit _ b j (q.isLt.trans (by decide))]
    exact full_layer_bit _ q
  change ((cornerLayers[10][b.val]) ||| holeMask b).testBit _ = _ at hpack
  rw [Nat.testBit_or, hten, Bool.false_or, heleven] at hpack
  rcases (foldl_or_testBit _ _ _ _).mp hpack with hzero | ⟨⟨j',q'⟩, hm, he⟩
  · simp at hzero
  · rw [Nat.testBit_two_pow] at he
    have heq : 1024 * j'.val + q'.val = 1024 * j.val + q.val := of_decide_eq_true he
    have hj : j' = j := by apply Fin.ext; have := q.isLt; have := q'.isLt; omega
    have hq : q' = q := by apply Fin.ext; rw [hj] at heq; omega
    rwa [hj, hq] at hm

end Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup
