module

public import Rubik.OddHTMJobCover
import Mathlib.Tactic

/-! Read the compact coset coordinates directly from the relabeled stickers.
A phase-one pattern database can use this decoder without the full permutation. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def readPhaseLabel (key : Array (Option Axis)) (offset : Nat) : Option Axis :=
  key[offset]?.getD none

theorem readPhaseLabel_one (p : PositionPerm) (s : Sticker 0) :
    readPhaseLabel (phaseOne p).toArray (referenceStickers.idxOf s) = phaseLabel (p.symm s) := by
  unfold readPhaseLabel phaseOne
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_idxOf (mem_referenceStickers s)]
  rfl

def phaseEdgeOffsets : Vector Nat 12 :=
  Vector.ofFn fun i => referenceStickers.idxOf (edgeSticker (i, 0))

def phaseCornerOffsets (orientation : CornerTwist) : Vector Nat 7 :=
  Vector.ofFn fun i => referenceStickers.idxOf (cornerSticker (i.castSucc, orientation))

def decodeEdgeMask (key : Array (Option Axis)) (flag : Option Axis → Bool) : EdgeMask :=
  Network.pack fun i => flag (readPhaseLabel key phaseEdgeOffsets[i.val])

def isMiddleLabel (label : Option Axis) : Bool := label == some .x || label == some .z
def isFlippedLabel (label : Option Axis) : Bool := label == none || label == some .z

def decodeTwist (onZero onOne : Option Axis) : CornerTwist :=
  if onZero == some .y then 0 else if onOne == some .y then 2 else 1

def decodeJobKey (key : PhaseKey) : CoverKey × TwistKey :=
  let labels := key.toArray
  let zero := phaseCornerOffsets 0
  let one := phaseCornerOffsets 1
  ((decodeEdgeMask labels isMiddleLabel, decodeEdgeMask labels isFlippedLabel),
    fun i => decodeTwist (readPhaseLabel labels zero[i.val]) (readPhaseLabel labels one[i.val]))

private theorem label_zero_flags (p : EdgePattern) (i : EdgeIndex) :
    (isMiddleLabel (p.label (i, 0)), isFlippedLabel (p.label (i, 0))) =
      ((p i).1 == .y, (p i).2 != 0) := by
  rcases he : p i with ⟨family, flip⟩
  cases family <;> fin_cases flip <;> simp [EdgePattern.label, he, isMiddleLabel, isFlippedLabel] <;> decide

private theorem twist_from_labels (b : CornerTwist) :
    decodeTwist (cornerPhaseLabel b) (cornerPhaseLabel (1 + b)) = b := by
  fin_cases b <;> rfl

theorem decodeJobKey_word (w : List Turn) :
    decodeJobKey (phaseOne (eval action w)) = jobKey w := by
  apply Prod.ext
  · apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      let ix : EdgeIndex := ⟨i, hi⟩
      change (decodeEdgeMask _ isMiddleLabel).getLsbD ix.val =
        (packFamily (wordEdgePattern w) .y).getLsbD ix.val
      rw [decodeEdgeMask, Network.getLsbD_pack, phaseEdgeOffsets, Vector.getElem_ofFn,
        readPhaseLabel_one, ← wordEdgePattern_label, packFamily_bit]
      exact congrArg Prod.fst (label_zero_flags (wordEdgePattern w) ix)
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      let ix : EdgeIndex := ⟨i, hi⟩
      change (decodeEdgeMask _ isFlippedLabel).getLsbD ix.val =
        (packFlips (wordEdgePattern w)).getLsbD ix.val
      rw [decodeEdgeMask, Network.getLsbD_pack, phaseEdgeOffsets, Vector.getElem_ofFn,
        readPhaseLabel_one, ← wordEdgePattern_label, packFlips_bit]
      exact congrArg Prod.snd (label_zero_flags (wordEdgePattern w) ix)
  · funext i
    change decodeTwist (readPhaseLabel _ (phaseCornerOffsets 0)[i.val])
      (readPhaseLabel _ (phaseCornerOffsets 1)[i.val]) = cornerTwistKey w i
    simp only [phaseCornerOffsets, Vector.getElem_ofFn, Fin.eta, readPhaseLabel_one]
    rw [← cornerPhaseLabel_occupants w (i.castSucc, 0),
      ← cornerPhaseLabel_occupants w (i.castSucc, 1)]
    change decodeTwist (cornerPhaseLabel (0 + cornerTwistKey w i))
      (cornerPhaseLabel (1 + cornerTwistKey w i)) = cornerTwistKey w i
    rw [zero_add, twist_from_labels]

end Rubik.Cube.Odd.HTM
