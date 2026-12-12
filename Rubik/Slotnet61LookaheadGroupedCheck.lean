module

public import Rubik.Slotnet61LookaheadGroupedPlanes
public import Rubik.Slotnet61LookaheadTable
public import Rubik.Slotnet61LookaheadWireReplay
import Mathlib.Tactic

/-! Check separation with one replay of each splitter's group indicator.
For each palette, replay the color bit needed by the eight-wire finisher. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Grouped

open Network PackedChoose TwoOptionNetwork

def Bank.acts (b : Bank) (j : Fin paletteSize) (tail : List Nat) : List Nat :=
  b.prefix j ++ tail

def finisherTarget : Nat :=
  targetPlanes firstPacketSize fun i : Fin 8 => decide (i.val < 4)

/-- Run the selected splitter on the bits for color zero. The finisher only needs
the first eight output wires. -/
def Bank.finisherInput (b : Bank) (j : Fin paletteSize) : Nat :=
  withPlanes (n := 24) (fun wire =>
    withScatterRow (fun k => (paletteMask j.val).getLsbD k) (fun _ => false) wire.val 8 24
      (fun count => count (Fin.last 8))) fun initial =>
    withRunPlanes refinedSplit24 (b.prefix j) initial fun out =>
      encodePlanes (n := 8) firstPacketSize (fun i => out (i.castAdd 16))

private theorem Bank.finisherInput_lane (b : Bank) (j : Fin paletteSize)
    (x : Fin firstPacketSize) (r : RightColoring) :
    readLane firstPacketSize x.val (b.finisherInput j) =
      (fun c => firstCode c == 0) ∘
        eval colorSwap (chosenSwaps refinedSplit24 (laneWord (b.prefix j) x.val))
          (firstDomain ((j, x), r)).val ∘ Fin.castAdd 16 := by
  simp only [Bank.finisherInput, withPlanes_eq, withScatterRow_eq, withRunPlanes_eq,
    readLane_encodePlanes x.isLt, Fin.val_last]
  let initial : Fin 24 → Nat := fun i =>
    scatterPlane (fun k => (paletteMask j.val).getLsbD k) (fun _ => false) 24 8 i.val
  have flags : (fun k => if (paletteMask j.val).getLsbD k then ((0 : Fin 3) == 0)
      else ((1 : Fin 3) == 0)) = fun k => (paletteMask j.val).getLsbD k := by
    funext k
    cases (paletteMask j.val).getLsbD k <;> rfl
  have h : (fun i => (initial i).testBit x.val) =
      (fun c => firstCode c == 0) ∘ (firstDomain ((j, x), r)).val := by
    simpa only [firstInitial, readLane_encodePlanes x.isLt, Prod.fst, Prod.snd, flags, Function.comp_def,
      show ((2 : Fin 3) == 0) = false from rfl, initial] using
      readLane_firstInitial (j, x) r (· == 0)
  have replay := testBit_runPlanes refinedSplit24 (b.prefix j) initial x.val
  rw [h, eval_flags] at replay
  exact congrArg (· ∘ Fin.castAdd 16) replay

private theorem marker_target (i : Fin 24) :
    (decide (firstPacketTarget i < 2) : Bool) = decide (i.val < 8) :=
  (by decide : ∀ j : Fin 24, (decide (firstPacketTarget j < 2) : Bool) = decide (j.val < 8)) i

private theorem replay_parts {b : Bank} (hb : b.Prepared) (j : Fin paletteSize)
    (x : Fin firstPacketSize) (r : RightColoring) :
    let swaps := chosenSwaps refinedSplit24 (laneWord (b.prefix j) x.val)
    let out := eval colorSwap swaps (firstDomain ((j, x), r)).val
    (∀ i : Fin 8, firstCode (out (i.castAdd 16)) < 2) ∧
      (∀ i : Fin 16, firstCode (out (i.natAdd 8)) = 2) := by
  let s := b.choose j x
  let swaps := chosenSwaps refinedSplit24 (laneWord (b.split s) x.val)
  let source := (wirePermutation swaps).symm
  rw [b.laneWord_prefix hb j x]
  simp only [colorSwap_word]
  have marker (i : Fin 24) :
      (splitInput x (source i)).elim (fun _ => true) (fun _ => false) = decide (i.val < 8) := by
    have h := congrFun (congrArg (readLane firstPacketSize x.val (n := 24)) (hb.marked s)) i
    rw [readLane_runPacked x.isLt, markedInput_lane, markedOutput, readLane_targetPlanes x.isLt,
      colorSwap_word, Function.comp_apply, Function.comp_apply, marker_target] at h
    exact h
  have head (i : Fin 8) : ∃ k, splitInput x (source (i.castAdd 16)) = .inl k := by
    have h := marker (i.castAdd 16)
    rw [show (decide ((i.castAdd 16).val < 8) : Bool) = true from decide_eq_true i.isLt] at h
    cases hh : splitInput x (source (i.castAdd 16)) with
    | inl k => exact ⟨k, rfl⟩
    | inr k => simp [hh] at h
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨k, hk⟩ := head i
    change firstCode ((firstDomain ((j, x), r)).val (source (i.castAdd 16))) < 2
    rw [splitInput_palette, hk]
    simp only [Sum.elim_inl]
    split <;> decide
  · intro i
    have h := marker (i.natAdd 8)
    have hi : ¬ (i.natAdd 8).val < 8 := by simp
    rw [decide_eq_false hi] at h
    change firstCode ((firstDomain ((j, x), r)).val (source (i.natAdd 8))) = 2
    rw [splitInput_palette]
    cases hh : splitInput x (source (i.natAdd 8)) with
    | inl k => simp [hh] at h
    | inr k => rfl

/-- When complementary palettes share a splitter, each of the first
eight wires changes color. The other sixteen never enter the finisher. -/
theorem Bank.input_opposite {b : Bank} (hb : b.Prepared) (j : Fin paletteSize)
    (hs : b.prefix (Finisher.opposite j) = b.prefix j) (x : Fin firstPacketSize) :
    readLane (n := 8) firstPacketSize x.val (b.finisherInput (Finisher.opposite j)) =
      Bool.not ∘ readLane firstPacketSize x.val (b.finisherInput j) := by
  rw [b.finisherInput_lane _ x referenceTail, b.finisherInput_lane j x referenceTail, hs]
  funext i
  have h := (replay_parts hb j x referenceTail).1 i
  simp only [Function.comp_apply, colorSwap_word, splitInput_palette] at h ⊢
  generalize splitInput x _ = src at h ⊢
  cases src with
  | inr k => simp only [Sum.elim_inr] at h; exact absurd h (by decide)
  | inl k =>
    simp only [Sum.elim_inl, Finisher.opposite_bit]
    cases (paletteMask j.val).getLsbD k.val <;> decide

/-- A finisher sorts the first group and leaves the rest of the split intact. -/
theorem Bank.valid {b : Bank} (hb : b.Prepared) (j : Fin paletteSize) {tail : List Nat}
    (hlen : tail.length = 7)
    (hfinish : Finisher.Sorts firstPacketSize (refinedFinish 0) tail (b.finisherInput j)) :
    FirstPacketValid j (b.acts j tail) := by
  refine ⟨by simp [Bank.acts, b.prefix_length, hlen], ?_⟩
  intro x r
  let front := laneWord (b.prefix j) x.val
  let back := laneWord tail x.val
  let q := (firstDomain ((j, x), r)).val
  let out := eval colorSwap (chosenSwaps refinedSplit24 front) q
  let left := out ∘ Fin.castAdd 16
  let right : Fin 16 → Color := out ∘ Fin.natAdd 8
  let final := eval colorSwap (chosenSwaps (refinedFinish 0) back) left
  obtain ⟨head, rest⟩ := replay_parts hb j x r
  have hfinishLane : (fun c => firstCode c == 0) ∘ final = fun i => decide (i.val < 4) := by
    have h := hfinish x
    rw [b.finisherInput_lane j x r, eval_flags] at h
    exact h
  have hfinal (i : Fin 8) : firstCode (final i) < 2 := by
    rw [show final = eval colorSwap (chosenSwaps (refinedFinish 0) back) left from rfl, colorSwap_word]
    exact head _
  have hword :
      eval colorSwap (chosenSwaps firstPacketStages (front ++ back)) q =
        (groups 8 16 Color).symm (final, right) := by
    rw [← evalOptions_colorStages]
    change evalOptions (colorStages (refinedSplit24 ++ liftSwaps (Fin.castAdd 16) (refinedFinish 0)))
      (front ++ back) q = _
    rw [show colorStages (refinedSplit24 ++ liftSwaps (Fin.castAdd 16) (refinedFinish 0)) =
      colorStages refinedSplit24 ++ colorStages ((refinedFinish 0).map (liftOptions (Fin.castAdd 16))) from
      List.map_append,
      evalOptions_append, Equiv.Perm.mul_apply, evalOptions_colorStages refinedSplit24 front,
      colorStages_lift_left]
    · change evalOptions _ back out = _
      rw [show out = (groups 8 16 Color).symm (left, right) from
        ((groups 8 16 Color).symm_apply_apply out).symm, evalOptions_left, evalOptions_colorStages]
    · rw [show (colorStages refinedSplit24).length = 24 by decide]
      simp [front, laneWord, b.prefix_length]
  rw [show laneWord (b.acts j tail) x.val = front ++ back from List.map_append, hword]
  funext i
  refine Fin.addCases (n := 16) (m := 8)
    (motive := fun i => (firstCode ∘ (groups 8 16 Color).symm (final, right)) i =
      firstPacketTarget i) ?_ ?_ i
  · intro i
    change firstCode (Fin.addCases final right (i.castAdd 16)) = _
    rw [Fin.addCases_left]
    have h := congrFun hfinishLane i
    change (firstCode (final i) == 0) = decide (i.val < 4) at h
    have hd : ∀ (c : Fin 3) (k : Fin 8), c < 2 → (c == 0) = decide (k.val < 4) →
        c = firstPacketTarget (k.castAdd 16) := by decide
    exact hd _ _ (hfinal i) h
  · intro i
    change firstCode (Fin.addCases final right (i.natAdd 8)) = _
    rw [Fin.addCases_right]
    exact (rest i).trans ((by decide : ∀ i : Fin 16, firstPacketTarget (i.natAdd 8) = 2) i).symm

end Rubik.Cube.Slotnet61.Lookahead.Grouped
