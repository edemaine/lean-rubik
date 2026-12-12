module

public import Rubik.Slotnet61LookaheadGroupedTailPlanes
public import Rubik.Slotnet61LookaheadTable
public import Rubik.Slotnet61LookaheadFinisherCircuit
import Mathlib.Tactic

/-! The shared split determines the input to two independent eight-wire finishers. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.GroupedTail

open Network PackedChoose TwoOptionNetwork Grouped

def sideFirst (side : Bool) : Color := if side then 4 else 2
def sideSecond (side : Bool) : Color := if side then 5 else 3

def sideColor (side bit : Bool) : Color :=
  if bit then sideFirst side else sideSecond side

def sideFinish (side : Bool) : List (SwapOptions 8) :=
  refinedFinish (if side then 2 else 1)

def sideTarget : Nat :=
  targetPlanes secondPacketSize fun i : Fin 8 => decide (i.val < 4)

def Bank.acts (b : Bank) (left right : List Nat) : List Nat :=
  b.prefix ++ left ++ right

private theorem input_color (j z : Fin paletteSize) (x : Cut) (i : Fin 16) :
    (secondDomain (j, lane z x)).val i =
      (splitInput x i).elim
        (fun t => sideColor false ((paletteMask j.val).getLsbD t.val))
        (fun t => sideColor true ((paletteMask z.val).getLsbD t.val)) := by
  rw [lane, secondDomain_def, ordinalColoring_apply]
  change (splitInput x i).elim _ _ = _
  cases splitInput x i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, paletteOrdinal_apply, sideColor, sideFirst, sideSecond,
      Bool.false_eq_true, ite_false, ite_true]

private theorem sideWire_mark (side : Bool) (i : Fin 8) :
    (decide ((sideWire side i).val < 8) : Bool) = !side := by
  cases side <;> simp [sideWire, i.isLt]

private theorem replay_wire {b : Bank} (hb : b.Prepared) (j z : Fin paletteSize) (x : Cut)
    (side : Bool) (i : Fin 8) :
    let sw := chosenSwaps refinedSplit16 (laneWord b.prefix (lane z x).val)
    let q := (secondDomain (j, lane z x)).val
    ∃ t : Fin 8, eval colorSwap sw q (sideWire side i) =
      sideColor side ((paletteMask (sidePalette side j z).val).getLsbD t.val) ∧
      ∀ k : Fin 3, (b.label (b.choose (lane z x).val) k (sideWire side i)).testBit x.val =
        t.val.testBit k.val := by
  let s := b.choose (lane z x).val
  let sw := chosenSwaps refinedSplit16 (laneWord (b.split s) x.val)
  let source := (wirePermutation sw).symm (sideWire side i)
  rw [b.laneWord_prefix hb z x]
  have hm := congrFun (congrArg (readLane coarseSecondSize x.val (n := 16)) (hb.marked_eq s))
    (sideWire side i)
  rw [marked, markedTarget, readLane_runPacked x.isLt, cutPlanes_lane, readLane_targetPlanes x.isLt,
    colorSwap_word, Function.comp_apply, sideWire_mark] at hm
  change (splitInput x source).elim (fun _ => true) (fun _ => false) = !side at hm
  have ht (k : Fin 3) := congrFun
    (congrArg (readLane coarseSecondSize x.val (n := 16)) (hb.labels_eq s k)) (sideWire side i)
  simp only [tagged, readLane_runPacked x.isLt, cutPlanes_lane, readLane_encodePlanes x.isLt,
    colorSwap_word, Function.comp_apply] at ht
  change ∃ t : Fin 8, eval colorSwap sw (secondDomain (j, lane z x)).val (sideWire side i) =
    sideColor side ((paletteMask (sidePalette side j z).val).getLsbD t.val) ∧ _
  rw [colorSwap_word, Function.comp_apply]
  change ∃ t, (secondDomain (j, lane z x)).val source = _ ∧ _
  change ∀ k : Fin 3, (splitInput x source).elim (fun t => t.val.testBit k.val)
    (fun t => t.val.testBit k.val) = (b.label s k (sideWire side i)).testBit x.val at ht
  rw [input_color]
  cases side
  · cases hs : splitInput x source with
    | inl t => exact ⟨t, rfl, fun k => by simpa only [hs, Sum.elim_inl] using (ht k).symm⟩
    | inr t => simp [hs] at hm
  · cases hs : splitInput x source with
    | inl t => simp [hs] at hm
    | inr t => exact ⟨t, rfl, fun k => by simpa only [hs, Sum.elim_inr] using (ht k).symm⟩

/-- Reflecting the left palette complements the left finisher input.
The right input is independent of the left palette by definition. -/
theorem Bank.input_opposite (b : Bank) (j : Fin paletteSize) (y : Fin secondPacketSize) :
    readLane (n := 8) secondPacketSize y.val (b.finisherInput false (Finisher.opposite j)) =
      Bool.not ∘ readLane secondPacketSize y.val (b.finisherInput false j) := by
  obtain ⟨⟨z, x⟩, rfl⟩ := secondLanes.surjective y
  rw [show secondLanes (z, x) = lane z x from rfl]
  funext i
  rw [Function.comp_apply, b.finisherInput_lane, b.finisherInput_lane]
  exact Finisher.opposite_bit j _

private theorem finish_side {b : Bank} (hb : b.Prepared) (j z : Fin paletteSize)
    (x : Cut) (side : Bool) (bits : List Nat)
    (hfinish : Finisher.Sorts secondPacketSize (sideFinish side) bits (b.finisherInput side j)) :
    let sw := chosenSwaps refinedSplit16 (laneWord b.prefix (lane z x).val)
    let q := (secondDomain (j, lane z x)).val
    let a := eval colorSwap sw q ∘ sideWire side
    eval colorSwap (chosenSwaps (sideFinish side) (laneWord bits (lane z x).val)) a =
      pairTarget (sideFirst side) (sideSecond side) := by
  dsimp only
  let a := eval colorSwap
    (chosenSwaps refinedSplit16 (laneWord b.prefix (lane z x).val)) (secondDomain (j, lane z x)).val ∘
    sideWire side
  let f := fun c : Color => c == sideFirst side
  let u := chosenSwaps (sideFinish side) (laneWord bits (lane z x).val)
  have hflag : readLane secondPacketSize (lane z x).val (b.finisherInput side j) = f ∘ a := by
    funext i
    obtain ⟨t, he, hl⟩ := replay_wire hb j z x side i
    rw [b.finisherInput_lane]
    dsimp only
    rw [hl 0, hl 1, hl 2]
    change (paletteMask (sidePalette side j z).val).getLsbD
      (slot (t.val.testBit 0) (t.val.testBit 1) (t.val.testBit 2)).val = f (a i)
    rw [slot_testBit]
    change _ = f (eval colorSwap _ _ (sideWire side i))
    rw [he]
    generalize (paletteMask (sidePalette side j z).val).getLsbD t.val = bit
    cases side <;> cases bit <;> decide
  have hh := hfinish (lane z x)
  rw [hflag, eval_flags] at hh
  change eval colorSwap u a = _
  funext i
  let k := (wirePermutation u).symm i
  obtain ⟨t, he, _⟩ := replay_wire hb j z x side k
  have ha : (eval colorSwap u a) i = sideColor side ((paletteMask (sidePalette side j z).val).getLsbD t.val) := by
    rw [colorSwap_word]
    exact he
  have h := congrFun hh i
  change f (eval colorSwap u a i) = decide (i.val < 4) at h
  rw [ha] at h ⊢
  exact (by decide : ∀ (s v : Bool) (i : Fin 8),
    (sideColor s v == sideFirst s) = decide (i.val < 4) →
      sideColor s v = pairTarget (sideFirst s) (sideSecond s) i)
    side _ i h

private theorem stages_eq :
    colorStages secondPacketStages =
      colorStages refinedSplit16 ++
        (colorStages (refinedFinish 1)).map (fun s bit => onLeft (m := 8) (s bit)) ++
        (colorStages (refinedFinish 2)).map (fun s bit => onRight (n := 8) (s bit)) := by
  change colorStages (refinedSplit16 ++ (refinedFinish 1).map (liftOptions (Fin.castAdd 8)) ++
    (refinedFinish 2).map (liftOptions (Fin.natAdd 8))) = _
  simp only [show ∀ (a b : List (SwapOptions 16)),
    colorStages (a ++ b) = colorStages a ++ colorStages b from fun _ _ => List.map_append,
    colorStages_lift_left, colorStages_lift_right]

theorem Bank.valid {b : Bank} (hb : b.Prepared) (j : Fin paletteSize) {left right : List Nat}
    (hl : left.length = 7) (hr : right.length = 7)
    (hleft : Finisher.Sorts secondPacketSize (sideFinish false) left (b.finisherInput false j))
    (hright : Finisher.Sorts secondPacketSize (sideFinish true) right (b.finisherInput true j)) :
    SecondPacketValid j (b.acts left right) := by
  refine ⟨by simp [Bank.acts, b.prefix_length, hl, hr], ?_⟩
  intro y
  obtain ⟨⟨z, x⟩, rfl⟩ := secondLanes.surjective y
  let t := (lane z x).val
  let p := laneWord b.prefix t
  let l := laneWord left t
  let r := laneWord right t
  let q := (secondDomain (j, lane z x)).val
  let separated := eval colorSwap (chosenSwaps refinedSplit16 p) q
  let a := separated ∘ Fin.castAdd 8
  let c : Fin 8 → Color := separated ∘ Fin.natAdd 8
  have ha := finish_side hb j z x false left hleft
  have hc := finish_side hb j z x true right hright
  change eval colorSwap (chosenSwaps (refinedFinish 1) l) a = pairTarget 2 3 at ha
  change eval colorSwap (chosenSwaps (refinedFinish 2) r) c = pairTarget 4 5 at hc
  have hp : p.length = (colorStages refinedSplit16).length := by
    rw [show (colorStages refinedSplit16).length = 16 by decide]
    simp [p, laneWord, b.prefix_length]
  have hlen : l.length =
      ((colorStages (refinedFinish 1)).map (fun s bit => onLeft (m := 8) (s bit))).length := by
    rw [show ((colorStages (refinedFinish 1)).map (fun s bit => onLeft (m := 8) (s bit))).length = 7 by decide]
    simp [l, laneWord, hl]
  change eval colorSwap (chosenSwaps secondPacketStages (laneWord (b.acts left right) t)) q = _
  rw [show laneWord (b.acts left right) t = p ++ l ++ r by
    simp only [Bank.acts, laneWord, List.map_append, p, l, r],
    ← evalOptions_colorStages, stages_eq, List.append_assoc, List.append_assoc,
    evalOptions_append _ _ _ _ hp,
    Equiv.Perm.mul_apply, evalOptions_colorStages refinedSplit16 p,
    evalOptions_append _ _ _ _ hlen, Equiv.Perm.mul_apply]
  change evalOptions _ r (evalOptions _ l separated) = _
  rw [show separated = (groups 8 8 Color).symm (a, c) from
      ((groups 8 8 Color).symm_apply_apply separated).symm, evalOptions_left, evalOptions_right,
    evalOptions_colorStages, evalOptions_colorStages, ha, hc]
  rfl

/-- Force the recovered branch plane before counting its residue classes. -/
def strictBranchCount (width bits : Nat) (flip : Bool) : Nat :=
  Rubik.PackedDigits.forceNat bits fun value => packetBranchCount width value flip

theorem strictBranchCount_eq (width bits : Nat) (flip : Bool) :
    strictBranchCount width bits flip = packetBranchCount width bits flip :=
  Rubik.PackedDigits.forceNat_eq _ _

end Rubik.Cube.Slotnet61.Lookahead.GroupedTail
