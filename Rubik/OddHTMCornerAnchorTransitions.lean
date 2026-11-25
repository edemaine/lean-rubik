module

public import Rubik.OddHTMCornerAnchor
import Mathlib.Tactic

/-! Read anchored corner generator actions directly in the two ranking coordinates. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor

private theorem moves_length : moves.length = 9 := by decide +kernel

def anchorTurn (t : Fin 9) : Turn :=
  moves[t.val]'(by simpa only [moves_length] using t.isLt)

theorem anchorTurn_anchored (t : Fin 9) : Anchored (generatorCornerAction (anchorTurn t)) :=
  mem_moves_anchored (List.getElem_mem _)

-- Each source marker uses three bits for its destination piece and two for its twist.
def turnCode : Vector Nat 9 := #v[0x69a24b8960, 0x9864288e0, 0x59ae4889a0, 0x29c8618820, 0x214c718820, 0x310e518820, 0x9bca455820, 0x10ca431c20, 0xb28a47cc20]

def markerImage (t : Fin 9) (i : CornerIndex) : CornerSticker :=
  let field := (turnCode[t.val] >>> (5 * i.val)) % 32
  (Fin.ofNat 8 field, (field / 8 : Nat))

set_option maxRecDepth 8192 in
private theorem markerImage_check (t : Fin 9) :
    ((List.finRange 8).all fun i =>
      markerImage t i == (generatorCornerAction (anchorTurn t)).onSticker (i, 0)) = true := by
  fin_cases t <;> decide +kernel

private theorem markerImage_eq (t : Fin 9) (i : CornerIndex) :
    markerImage t i =
      ((generatorCornerAction (anchorTurn t)).piece i, (generatorCornerAction (anchorTurn t)).twist i) := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp (markerImage_check t) i (List.mem_finRange i))
  simpa only [CornerAction.onSticker, zero_add] using h

def denseTwistStep (t : Fin 9) (q : Fin 729) : Fin 729 :=
  let a := decode ((1 : Equiv.Perm (Fin 7)), twistIndex.symm q)
  twistIndex fun i =>
    let (piece, twist) := markerImage t i.succ.succ
    twist + a.twist piece

theorem denseTwistStep_correct (t : Fin 9) (k : Key) :
    denseTwistStep t (twistIndex k.2) = twistIndex (step (anchorTurn t) k).2 := by
  apply congrArg twistIndex
  funext i
  simp only [Equiv.symm_apply_apply, markerImage_eq]
  rfl

private theorem step_perm (t : Fin 9) (k : Key) :
    (step (anchorTurn t) k).1 = k.1 * (encode (generatorCornerAction (anchorTurn t))).1 := by
  let g := generatorCornerAction (anchorTurn t)
  have h := congrArg CornerAction.piece (decode_encode (anchorTurn_anchored t))
  change Equiv.Perm.decomposeFin.symm (0, (encode g).1) = g.piece at h
  have hc : (decode k).piece * g.piece =
      Equiv.Perm.decomposeFin.symm (0, k.1 * (encode g).1) := by
    rw [← h]
    apply Equiv.ext
    refine Fin.cases ?_ (fun i => ?_)
    · simp [decode]
    · simp [decode, Equiv.Perm.decomposeFin_symm_apply_succ]
  change (Equiv.Perm.decomposeFin ((decode k).piece * g.piece)).2 = _
  rw [hc, Equiv.apply_symm_apply]

private theorem markerImage_succ (t : Fin 9) (i : Fin 7) :
    (markerImage t i.succ).1.val - 1 = ((encode (generatorCornerAction (anchorTurn t))).1 i).val := by
  let g := generatorCornerAction (anchorTurn t)
  have h := congrArg CornerAction.piece (decode_encode (anchorTurn_anchored t))
  change Equiv.Perm.decomposeFin.symm (0, (encode g).1) = g.piece at h
  rw [markerImage_eq]
  change (g.piece i.succ).val - 1 = _
  rw [← h, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp [g]

def densePermStep (t : Fin 9) (p : Nat) : Nat :=
  let images := unrankImages 7 p
  rankImages 7 (Vector.ofFn fun i : Fin 7 => images[(markerImage t i.succ).1.val - 1]!)

theorem densePermStep_correct (t : Fin 9) (k : Key) :
    densePermStep t ((permIndex 7) k.1).val = ((permIndex 7) (step (anchorTurn t) k).1).val := by
  rw [step_perm]
  unfold densePermStep
  rw [unrankImages_perm, ← rankImages_perm 7 (k.1 * (encode (generatorCornerAction (anchorTurn t))).1)]
  apply congrArg (rankImages 7)
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  rw [markerImage_succ]
  simp

def inverseIndex : Vector (Fin 9) 9 := #v[2, 1, 0, 5, 4, 3, 8, 7, 6]

def inverseAnchor (t : Fin 9) : Fin 9 := inverseIndex[t.val]

private theorem inverseAnchor_spec (t : Fin 9) :
    (anchorTurn (inverseAnchor t) == inverseTurn (anchorTurn t)) = true := by
  fin_cases t <;> decide +kernel

theorem anchorTurn_inverseAnchor (t : Fin 9) :
    anchorTurn (inverseAnchor t) = inverseTurn (anchorTurn t) :=
  beq_iff_eq.mp (inverseAnchor_spec t)

theorem step_inverseAnchor (t : Fin 9) (k : Key) :
    step (anchorTurn t) (step (anchorTurn (inverseAnchor t)) k) = k := by
  let p := generatorCornerAction (anchorTurn (inverseAnchor t))
  let q := generatorCornerAction (anchorTurn t)
  have hpq (e : CornerSticker) : p.onSticker (q.onSticker e) = e := by
    apply (show Function.LeftInverse cornerCode cornerSticker from cornerCode_sticker).injective
    rw [show p = generatorCornerAction (inverseTurn (anchorTurn t)) by
      rw [← anchorTurn_inverseAnchor]]
    rw [generatorCornerAction_apply, show q = generatorCornerAction (anchorTurn t) from rfl,
      generatorCornerAction_apply, inverseTurn_action]
    exact (action (anchorTurn t)).symm_apply_apply _
  have he : ((decode k).comp p).comp q = decode k := by
    apply action_eq_of_markers
    intro i
    rw [CornerAction.comp_apply, CornerAction.comp_apply, hpq]
  have ha : Anchored ((decode k).comp p) :=
    anchored_comp (decode_anchored k) (anchorTurn_anchored (inverseAnchor t))
  exact (show encode ((decode (encode ((decode k).comp p))).comp q) = k by
    rw [decode_encode ha, he, encode_decode])

end Rubik.Cube.Odd.HTM.CornerAnchor
