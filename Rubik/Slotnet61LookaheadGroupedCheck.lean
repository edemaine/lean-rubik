module

public import Rubik.Slotnet61LookaheadGroupedPlanes
public import Rubik.Slotnet61LookaheadTable
import Mathlib.Tactic

/-! Validity of a grouped certificate follows from the splitter labels and
an eight-wire replay of each palette's finisher. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Grouped

open Network PackedChoose TwoOptionNetwork

def Bank.acts (b : Bank) (j : Fin paletteSize) (tail : List Nat) : List Nat :=
  b.prefix j ++ tail

def finisherTarget : Nat :=
  targetPlanes firstPacketSize fun i : Fin 8 => decide (i.val < 4)

private theorem marker_target (i : Fin 24) :
    (decide (firstPacketTarget i < 2) : Bool) = decide (i.val < 8) :=
  (by decide : ∀ j : Fin 24, (decide (firstPacketTarget j < 2) : Bool) = decide (j.val < 8)) i

private theorem replay_parts {b : Bank} (hb : b.Prepared) (j : Fin paletteSize)
    (x : Fin firstPacketSize) (r : RightColoring) :
    let swaps := chosenSwaps split24 (laneWord (b.prefix j) x.val)
    let out := eval colorSwap swaps (firstDomain ((j, x), r)).val
    (∀ i : Fin 8, firstCode (out (i.castAdd 16)) < 2) ∧
      (∀ i : Fin 16, firstCode (out (i.natAdd 8)) = 2) ∧
      readLane firstPacketSize x.val (b.finisherInput j) =
        (fun c => firstCode c == 0) ∘ out ∘ Fin.castAdd 16 := by
  let s := b.choose j x
  let swaps := chosenSwaps split24 (laneWord (b.split s) x.val)
  let source := (wirePermutation swaps).symm
  rw [b.laneWord_prefix hb j x]
  simp only [colorSwap_word]
  have marker (i : Fin 24) :
      (splitInput x (source i)).elim (fun _ => true) (fun _ => false) = decide (i.val < 8) := by
    have h := congrFun (congrArg (readLane firstPacketSize x.val (n := 24)) (hb.marked s)) i
    rw [readLane_runPacked x.isLt, markedInput_lane, markedOutput, readLane_targetPlanes x.isLt,
      colorSwap_word, Function.comp_apply, Function.comp_apply, marker_target] at h
    exact h
  have label (i : Fin 8) (k : Fin 3) :
      readLane firstPacketSize x.val (b.selectedLabel j k) i =
        (splitInput x (source (i.castAdd 16))).elim (fun t => t.val.testBit k.val) (fun _ => false) := by
    rw [b.selectedLabel_lane, ← hb.labels_eq s k, headPlane_lane x.isLt,
      readLane_runPacked x.isLt, taggedInput_lane, colorSwap_word, Function.comp_apply]
    rfl
  have head (i : Fin 8) : ∃ k, splitInput x (source (i.castAdd 16)) = .inl k := by
    have h := marker (i.castAdd 16)
    rw [show (decide ((i.castAdd 16).val < 8) : Bool) = true from decide_eq_true i.isLt] at h
    cases hh : splitInput x (source (i.castAdd 16)) with
    | inl k => exact ⟨k, rfl⟩
    | inr k => simp [hh] at h
  refine ⟨?_, ?_, ?_⟩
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
  · funext i
    obtain ⟨k, hk⟩ := head i
    have tags (t : Fin 3) : (b.selectedLabel j t).testBit (i.val * firstPacketSize + x.val) =
        k.val.testBit t.val := by
      simpa only [readLane, hk, Sum.elim_inl] using label i t
    change readLane firstPacketSize x.val (b.finisherInput j) i =
      (firstCode ((firstDomain ((j, x), r)).val (source (i.castAdd 16))) == 0)
    simp only [splitInput_palette, hk, Sum.elim_inl, Bank.finisherInput, readLane, select8_bit, tags]
    rw [show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl, slot_testBit]
    have hi : i.val * firstPacketSize + x.val < 8 * firstPacketSize :=
      (Nat.add_lt_add_left x.isLt _).trans_le
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)
    cases (paletteMask j.val).getLsbD k.val
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_testBit]
      decide
    · exact stripe_bit hi true

/-- A finisher only permutes the first group. The splitter's labels determine
its input for every palette, even when several palettes use the same route. -/
theorem Bank.valid {b : Bank} (hb : b.Prepared) (j : Fin paletteSize) {tail : List Nat}
    (hlen : tail.length = 7)
    (hfinish : runPacked firstPacketSize (finish 0) tail (b.finisherInput j) = finisherTarget) :
    FirstPacketValid j (b.acts j tail) := by
  refine ⟨by simp [Bank.acts, b.prefix_length, hlen], ?_⟩
  intro x r
  let front := laneWord (b.prefix j) x.val
  let back := laneWord tail x.val
  let q := (firstDomain ((j, x), r)).val
  let out := eval colorSwap (chosenSwaps split24 front) q
  let left := out ∘ Fin.castAdd 16
  let right : Fin 16 → Color := out ∘ Fin.natAdd 8
  let final := eval colorSwap (chosenSwaps (finish 0) back) left
  obtain ⟨head, rest, input⟩ := replay_parts hb j x r
  have hfinishLane : (fun c => firstCode c == 0) ∘ final = fun i => decide (i.val < 4) := by
    have h := congrArg (readLane firstPacketSize x.val (n := 8)) hfinish
    rw [readLane_runPacked x.isLt, input, finisherTarget, readLane_targetPlanes x.isLt, eval_flags] at h
    exact h
  have hfinal (i : Fin 8) : firstCode (final i) < 2 := by
    rw [show final = eval colorSwap (chosenSwaps (finish 0) back) left from rfl, colorSwap_word]
    exact head _
  have hword :
      eval colorSwap (chosenSwaps firstPacketStages (front ++ back)) q =
        (groups 8 16 Color).symm (final, right) := by
    rw [← evalOptions_colorStages]
    change evalOptions (colorStages (split24 ++ liftSwaps (Fin.castAdd 16) (finish 0)))
      (front ++ back) q = _
    rw [show colorStages (split24 ++ liftSwaps (Fin.castAdd 16) (finish 0)) =
      colorStages split24 ++ colorStages ((finish 0).map (liftOptions (Fin.castAdd 16))) from
      List.map_append,
      evalOptions_append, Equiv.Perm.mul_apply, evalOptions_colorStages split24 front,
      colorStages_lift_left]
    · change evalOptions _ back out = _
      rw [show out = (groups 8 16 Color).symm (left, right) from
        ((groups 8 16 Color).symm_apply_apply out).symm, evalOptions_left, evalOptions_colorStages]
    · rw [show (colorStages split24).length = 24 by decide]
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
