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

/-- The input lanes of one splitter proposal are the seventy first palettes. -/
def firstPaletteInput (x : Fin firstPacketSize) (flag : Fin 3 → Bool) : Nat :=
  encodePlanes paletteSize ((firstMaskAt x).scatter
    (fun index => (pack fun j : Fin paletteSize =>
      if (paletteMask j.val).getLsbD index then flag 0 else flag 1).toNat)
    (fun _ => if flag 2 then 2 ^ paletteSize - 1 else 0))

theorem readLane_firstPaletteInput (x : Fin firstPacketSize) (j : Fin paletteSize)
    (flag : Fin 3 → Bool) :
    readLane paletteSize j.val (firstPaletteInput x flag) = flag ∘ inputFirstCode (j, x) := by
  rw [firstPaletteInput, readLane_encodePlanes j.isLt]
  funext i
  simp only [Function.comp_apply, inputFirstCode, Mask.scatter]
  generalize (firstMaskAt x).groupIndex i = t
  obtain ⟨marked, pos⟩ := t
  cases marked
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases flag 2 <;> simp [Nat.testBit_two_pow_sub_one, j.isLt]
  · simp only [↓reduceIte, BitVec.testBit_toNat, getLsbD_pack, apply_ite]
    split <;> simp_all

def firstPaletteCheck (x : Fin firstPacketSize) (acts : List Nat) : Bool :=
  packetCheck firstPacketStages paletteSize firstFlags (firstPaletteInput x) firstPacketTarget acts

/-- Replay checks all first palettes together. The result is independent of the tail. -/
def FirstRoute.ofPalettePacket (x : Fin firstPacketSize) (acts : List Nat)
    (h : firstPaletteCheck x acts = true) (j : Fin paletteSize) : FirstRoute (j, x) where
  firstWord := laneWord acts j.val
  length_eq := by
    have hlen := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    rw [laneWord, List.length_map, hlen]
    decide
  codes r := by
    have hl (flag : Fin 3 → Bool) (hf : flag ∈ firstFlags) :=
      packetCheck_sound h j flag hf
    simp only [readLane_firstPaletteInput, inputFirstCode_eq (j, x) r, eval_flags] at hl
    have h₁ := hl (fun i : Fin 3 => i < 2) (by simp [firstFlags])
    have h₂ := hl (fun i : Fin 3 => i == 0) (by simp [firstFlags])
    have discr : ∀ a b : Fin 3, (decide (a < 2) : Bool) = decide (b < 2) →
        (a == 0) = (b == 0) → a = b := by decide
    funext i
    exact discr _ _ (congrFun h₁ i) (congrFun h₂ i)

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

theorem outputTailRank_eq (p : JointTable) (k : JointKey) :
    rankBits 16 8 (outputTailFlags k (p.first k).firstWord) = (p.nextMask k).val := by
  let j := (p.nextMask k).cast coarseSecondSize_eq
  rw [outputTailFlags_eq, show unrankBits 16 8 (p.nextMask k).val =
    (unrank 16 8 j).asBitVec from unrankBits_spec j, rankBits_asBitVec]
  exact congrArg Fin.val (rank_unrank j)

/-- Number each input wire by its position within the two coarse groups. -/
def inputWireNumber (x : Fin firstPacketSize) : Fin 24 → Nat :=
  (firstMaskAt x).scatter id (8 + ·)

theorem inputWireNumber_eq (x : Fin firstPacketSize) (i : Fin 24) :
    inputWireNumber x i = (orderedPerm (n := 8) (m := 16) (firstMaskAt x) i).val := by
  rw [inputWireNumber, ← orderedWires_scatter (n := 8) (m := 16),
    ← addCases_orderedPerm]
  generalize orderedPerm (n := 8) (m := 16) (firstMaskAt x) i = j
  refine Fin.addCases ?_ ?_ j <;> intro a <;> simp [Fin.addCases_right]

/-- A small wire-label replay suffices to identify the permutation of the tail. -/
def tailSwapCheck (key : FirstKey) (word : List Bool) (swaps : List (Fin 16 × Fin 16)) : Bool :=
  let input := inputWireNumber key.2
  let output := eval colorSwap (chosenSwaps firstPacketStages word) input
  let tailOrder := eval colorSwap swaps (fun i : Fin 16 => 8 + i.val)
  (List.finRange 16).all fun i => output (Fin.natAdd 8 i) == tailOrder i

theorem FirstRoute.tailSwapCheck_action {k : FirstKey} (p : FirstRoute k)
    (swaps : List (Fin 16 × Fin 16)) (h : tailSwapCheck k p.firstWord swaps = true)
    (r : RightColoring) :
    (p.remaining r).val = eval colorSwap swaps r.val := by
  funext i
  have hc := beq_iff_eq.mp ((List.all_eq_true.mp h) i (List.mem_finRange i))
  change eval colorSwap (chosenSwaps firstPacketStages p.firstWord)
    (inputWireNumber k.2) (Fin.natAdd 8 i) =
      eval colorSwap swaps (fun j : Fin 16 => 8 + j.val) i at hc
  simp only [colorSwap_word, Function.comp_apply, inputWireNumber_eq] at hc
  have hp : p.relative (Fin.natAdd 8 i) = Fin.natAdd 8 ((wirePermutation swaps).symm i) :=
    Fin.ext hc
  change p.afterFirst r (Fin.natAdd 8 i) = _
  rw [p.relative_action, Function.comp_apply, hp, colorSwap_word]
  exact @Fin.addCases_right 8 16 (fun _ => Color)
    (paletteOrdinal (by decide : (0 : Color) ≠ 1) k.1).val r.val _

theorem outputTailFlags_swaps (k : JointKey) (p : FirstRoute k.1)
    (swaps : List (Fin 16 × Fin 16)) (h : tailSwapCheck k.1 p.firstWord swaps = true) :
    outputTailFlags k p.firstWord = eval bitSwap swaps (unrankBits 16 8 k.2.val) := by
  let a : TailPalettes := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let r := tailDomain (k.2, a)
  have hm : pack (secondFlag ∘ r.val) = unrankBits 16 8 k.2.val := tailDomain_pack k.2 a
  rw [outputTailFlags, inputTailFlags_eq k a, eval_flags]
  change pack (secondFlag ∘ (p.remaining r).val) = _
  rw [p.tailSwapCheck_action swaps h, packing_commutes, hm]

/-- The finite data used by a joint route selector. The proposal list and
the scores may be generated offline. Replay guards the word sent to the cube. -/
structure JointChoices where
  splitters : Fin firstPacketSize → List Nat
  finish : BitVec 8 → Nat
  splitCost : Nat → Int
  finishCost : Nat → Int
  tailCost : BitVec 16 → Int

def JointChoices.completeWord (c : JointChoices) (k : FirstKey) (split : Nat) : Nat :=
  let swaps := chosenSwaps refinedSplit24 (unpackWord 24 split)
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
