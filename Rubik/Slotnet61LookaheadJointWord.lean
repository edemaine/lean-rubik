module

public import Rubik.Slotnet61LookaheadJoint
import Mathlib.Tactic

/-! Replay joint route words on the coarse and palette masks used by the counter. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network PackedChoose

def unpackWord (stages bits : Nat) : List Bool :=
  (List.range stages).map bits.testBit

theorem unpackWord_length (stages bits : Nat) : (unpackWord stages bits).length = stages := by
  simp [unpackWord]

theorem unpackWord_bit (stages bits j : Nat) (hj : j < stages) :
    ((unpackWord stages bits)[j]?.getD false) = bits.testBit j := by
  simp [unpackWord, hj]

def firstMaskAt (x : Fin firstPacketSize) : Mask 24 8 :=
  unrank 24 8 (x.cast firstPacketSize_eq)

def inputFirstCode (k : FirstKey) : Fin 24 → Fin 3 :=
  (firstMaskAt k.2).scatter (fun j => if (paletteMask k.1.val).getLsbD j then 0 else 1)
    (fun _ => 2)

theorem inputFirstCode_eq (k : FirstKey) (r : RightColoring) :
    inputFirstCode k = firstCode ∘ (firstDomain (k, r)).val := by
  funext i
  rw [inputFirstCode, ← orderedWires_scatter (n := 8) (m := 16), Function.comp_apply, firstDomain_def,
    ordinalColoring_apply]
  unfold firstMaskAt
  cases orderedWires (n := 8) (m := 16) (unrank 24 8 (k.2.cast firstPacketSize_eq)) i with
  | inl j =>
    simp only [Sum.elim_inl, paletteOrdinal_apply]
    split <;> rfl
  | inr j => simp [firstCode_tail]

def checkedPrefix (k : FirstKey) (bits : Nat) : Bool :=
  (List.finRange 24).all fun i =>
    eval colorSwap (chosenSwaps firstPacketStages (unpackWord 31 bits)) (inputFirstCode k) i ==
      firstPacketTarget i

def FirstRoute.ofWord {k : FirstKey} (bits : Nat) (h : checkedPrefix k bits = true) :
    FirstRoute k where
  firstWord := unpackWord 31 bits
  length_eq := unpackWord_length _ _
  codes r := by
    rw [← eval_flags, ← inputFirstCode_eq]
    funext i
    exact beq_iff_eq.mp ((List.all_eq_true.mp h) i (List.mem_finRange i))

/-- The counter needs only the coarse flags on the sixteen residual wires. -/
def inputTailFlags (k : JointKey) : Fin 24 → Bool :=
  (firstMaskAt k.1.2).scatter (fun _ => false)
    ((unrankBits 16 8 k.2.val).getLsbD)

theorem inputTailFlags_eq (k : JointKey) (a : TailPalettes) :
    inputTailFlags k = secondFlag ∘ (jointDomain (k, a)).val := by
  have hflag : pack (secondFlag ∘ (tailDomain (k.2, a)).val) = unrankBits 16 8 k.2.val :=
    tailDomain_pack k.2 a
  funext i
  rw [inputTailFlags, ← orderedWires_scatter (n := 8) (m := 16), Function.comp_apply, jointDomain_apply,
    firstDomain_def, ordinalColoring_apply]
  unfold firstMaskAt
  cases orderedWires (n := 8) (m := 16) (unrank 24 8 (k.1.2.cast firstPacketSize_eq)) i with
  | inl j =>
    simp only [Sum.elim_inl, paletteOrdinal_apply]
    split <;> rfl
  | inr j =>
    simp only [Sum.elim_inr]
    exact (congrArg (fun b : BitVec 16 => b.getLsbD j.val) hflag).symm.trans (getLsbD_pack _ j)

def outputTailFlags (k : JointKey) (word : List Bool) : BitVec 16 :=
  pack (eval colorSwap (chosenSwaps firstPacketStages word) (inputTailFlags k) ∘ Fin.natAdd 8)

theorem outputTailFlags_eq (p : JointTable) (k : JointKey) :
    outputTailFlags k (p.first k).firstWord = unrankBits 16 8 (p.nextMask k).val := by
  let a : TailPalettes := (⟨0, by decide⟩, ⟨0, by decide⟩)
  have h : pack (secondFlag ∘ (tailDomain (p.nextMask k, p.palettes k a)).val) =
      unrankBits 16 8 (p.nextMask k).val := tailDomain_pack _ _
  rw [p.palettes_apply] at h
  rw [outputTailFlags, inputTailFlags_eq k a, eval_flags]
  exact h

/-- The finite data used by a joint route selector. The proposal list and
the scores may be generated offline. Replay guards the word sent to the cube. -/
structure JointChoices where
  splitters : Fin firstPacketSize → List Nat
  finish : BitVec 8 → Nat
  splitCost : Nat → Int
  finishCost : Nat → Int
  tailCost : BitVec 16 → Int

def JointChoices.completeWord (c : JointChoices) (k : FirstKey) (split : Nat) : Nat :=
  let swaps := chosenSwaps split24 (unpackWord 24 split)
  let first := eval colorSwap swaps (inputFirstCode k)
  let m := pack fun i : Fin 8 => first (Fin.castAdd 16 i) == 0
  split % 2 ^ 24 + 2 ^ 24 * c.finish m

def JointChoices.score (c : JointChoices) (k : JointKey) (split : Nat) : Int :=
  let bits := c.completeWord k.1 split
  c.splitCost split + c.finishCost (bits >>> 24) + c.tailCost (outputTailFlags k (unpackWord 31 bits))

/-- Break ties by choosing the earlier route. -/
def JointChoices.choose (c : JointChoices) (k : JointKey) : Option Nat :=
  match c.splitters k.1.2 with
  | [] => none
  | first :: rest =>
      let step (best : Nat × Int) (split : Nat) :=
        let cost := c.score k split
        if cost < best.2 then (split, cost) else best
      let winner := (rest.foldl step (first, c.score k first)).1
      some (c.completeWord k.1 winner)

/-- Use the existing independently checked first packet if the proposed word
fails replay. This branch is incorporated into the definition being counted. -/
def JointChoices.firstRoute (c : JointChoices) (backup : PacketTable) (k : JointKey) :
    FirstRoute k.1 :=
  match c.choose k with
  | none => backup.firstRoute k.1
  | some bits =>
      if h : checkedPrefix k.1 bits = true then FirstRoute.ofWord bits h
      else backup.firstRoute k.1

def JointChoices.table (c : JointChoices) (backup : PacketTable) : JointTable :=
  ⟨c.firstRoute backup, backup.second, backup.second_ok⟩

end Rubik.Cube.Slotnet61.Lookahead
