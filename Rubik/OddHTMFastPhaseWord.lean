module

public import Rubik.OddHTMPhaseSolution
public import Rubik.OddHTMRoutedPhaseRawFastRoute
import Mathlib.Tactic

/-! Replay phase-two words on the twenty marked cubies with three bits per image. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

open Network CosetBitmap PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private structure MarkBlock where
  size : Nat
  start : Nat
  marks : Vector (Fin 54) size

private def phaseMarkBlock (b : Fin 3) : MarkBlock :=
  (#v[⟨8, 0, phaseCornerMarks⟩, ⟨8, 8, phaseEdgeMarks⟩, ⟨4, 16, phaseSliceMarks⟩] :
    Vector MarkBlock 3)[b.val]

private theorem phaseMarkBlock_size (b : Fin 3) : (phaseMarkBlock b).size ≤ 8 := by
  fin_cases b <;> decide

private theorem phaseMarkBlock_positive (b : Fin 3) : 0 < (phaseMarkBlock b).size := by
  fin_cases b <;> decide

private theorem phaseMarkBlock_end (b : Fin 3) :
    (phaseMarkBlock b).start + (phaseMarkBlock b).size ≤ 20 := by
  fin_cases b <;> decide

def compactPhaseRoutes : Vector (List BitRouteStage) 18 := #v[
  [],
  [⟨9, 0x7000⟩, ⟨3, 0x1c01c0000038000⟩],
  [],
  [],
  [⟨9, 0x7⟩, ⟨3, 0x7007000000038⟩],
  [],
  [⟨3, 0x1c0⟩, ⟨12, 0xe00⟩, ⟨3, 0x1c0000⟩, ⟨9, 0x1c0000000⟩, ⟨12, 0xe00000000⟩, ⟨6, 0x38000000000⟩],
  [⟨15, 0x1c0⟩, ⟨9, 0xe00⟩, ⟨3, 0x1c0000000⟩, ⟨6, 0x38000000000⟩],
  [⟨12, 0x1c0⟩, ⟨9, 0xe00⟩, ⟨3, 0x1c0000⟩, ⟨15, 0x1c0000000⟩, ⟨6, 0xe00000000⟩, ⟨6, 0x38000000000⟩],
  [⟨3, 0x7⟩, ⟨12, 0x38⟩, ⟨3, 0x7000⟩, ⟨12, 0x7000000⟩, ⟨15, 0x38000000⟩, ⟨6, 0x7000000000⟩],
  [⟨15, 0x7⟩, ⟨9, 0x38⟩, ⟨3, 0x7000000⟩, ⟨6, 0x7000000000⟩],
  [⟨12, 0x7⟩, ⟨9, 0x38⟩, ⟨3, 0x7000⟩, ⟨18, 0x7000000⟩, ⟨9, 0x38000000⟩, ⟨6, 0x7000000000⟩],
  [],
  [⟨18, 0x38⟩, ⟨6, 0x38000038000e00⟩],
  [],
  [],
  [⟨18, 0x7⟩, ⟨6, 0x70000070001c0⟩],
  []
]

private def compactPhasePulls : Vector Nat 18 := #v[
  0x688fac688fac688, 0x4c8dec688977688, 0x688fac688fac688,
  0x688fac688fac688, 0x681fa5688fac053, 0x688fac688fac688,
  0x68859cf48cacec8, 0x688bbc4c84ecdc8, 0x688794bc87ec588,
  0x688e296b4fa06a9, 0x688f2e681f816a5, 0x688e686a6f8d684,
  0x688fac688fac688, 0x298fac29839cab8, 0x688fac688fac688,
  0x688fac688fac688, 0x60afac60ae2a70e, 0x688fac688fac688
]

def compactPhaseRoute (t : Fin 18) : List BitRouteStage := compactPhaseRoutes[t.val]

private def phaseBitStart (b : Fin 3) (i : Fin (phaseMarkBlock b).size) : Nat :=
  3 * ((phaseMarkBlock b).start + i.val)

private def compactPhasePull (t : Fin 18) (b : Fin 3) (i : Fin (phaseMarkBlock b).size) :
    Fin (phaseMarkBlock b).size :=
  ⟨(compactPhasePulls[t.val] >>> phaseBitStart b i) % (phaseMarkBlock b).size,
    Nat.mod_lt _ (phaseMarkBlock_positive b)⟩

private def checkCompactMove (t : Fin 18) : Bool :=
  (compactPhaseRoute t).all (fun stage => stage.valid && decide (stage.lower <<< stage.distance < 2 ^ 60)) &&
    (List.finRange 3).all fun b =>
      (List.finRange (phaseMarkBlock b).size).all fun i =>
        let dest := compactPhasePull t b i
        (packedMoveAt t (phaseMarkBlock b).marks[i.val] == (phaseMarkBlock b).marks[dest.val]) &&
          (List.finRange 3).all fun j =>
            routeIndex (compactPhaseRoute t) (phaseBitStart b i + j.val) == phaseBitStart b dest + j.val

private theorem checkCompactMove_true (t : Fin 18) (valid : phaseTurnCodes.testBit t.val = true) :
    checkCompactMove t = true := by
  have checked : (phaseTurnCodes.testBit t.val && checkCompactMove t) = phaseTurnCodes.testBit t.val := by
    fin_cases t <;> decide +kernel
  simpa only [valid, Bool.true_and] using checked

private def MarkBits (bits : Nat) (images : Images) : Prop :=
  ∀ (b : Fin 3) (i : Fin (phaseMarkBlock b).size),
    let entries := (phaseMarkBlock b).marks.toList
    let mark := images[((phaseMarkBlock b).marks[i.val]).val]
    mark ∈ entries ∧ ∀ j : Fin 3, bits.testBit (phaseBitStart b i + j.val) = (entries.idxOf mark).testBit j.val

def compactPhaseIdentity : Nat := 0x688fac688fac688

private theorem compactPhaseIdentity_spec : MarkBits compactPhaseIdentity identity := by
  unfold MarkBits
  decide +kernel

def compactPhaseImages : Nat → Nat → Nat
  | 0, _ => compactPhaseIdentity
  | length + 1, word =>
    applyLaneRoute (compactPhaseRoute (Fin.ofNat 18 (word % 32))) (compactPhaseImages length (word / 32))

private theorem compactPhaseImages_spec {length word : Nat} (valid : checkPhaseWord length word = true) :
    MarkBits (compactPhaseImages length word) (wordImages (decodeWord length word)) := by
  induction length generalizing word with
  | zero => exact compactPhaseIdentity_spec
  | succ length ih =>
    let t := Fin.ofNat 18 (word % 32)
    obtain ⟨member, tail⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨stages, checked⟩ := Bool.and_eq_true_iff.mp (checkCompactMove_true t member)
    have stage (s : BitRouteStage) (used : s ∈ compactPhaseRoute t) :=
      Bool.and_eq_true_iff.mp (List.all_eq_true.mp stages s used)
    intro b i
    let dest := compactPhasePull t b i
    have atMark := List.all_eq_true.mp (List.all_eq_true.mp checked b (List.mem_finRange b)) i (List.mem_finRange i)
    obtain ⟨move, routes⟩ := Bool.and_eq_true_iff.mp atMark
    have sameImage :
        (wordImages (t :: decodeWord length (word / 32)))[((phaseMarkBlock b).marks[i.val]).val] =
          (wordImages (decodeWord length (word / 32)))[((phaseMarkBlock b).marks[dest.val]).val] := by
      simp only [wordImages, compose, Vector.getElem_ofFn, ← packedMoveAt_eq, beq_iff_eq.mp move, dest]
    change _ ∧ _
    rw [decodeWord, sameImage]
    obtain ⟨inBlock, bits⟩ := ih tail b dest
    refine ⟨inBlock, fun j => ?_⟩
    change (applyLaneRoute (compactPhaseRoute t) (compactPhaseImages length (word / 32))).testBit
      (phaseBitStart b i + j.val) = _
    have inRange : phaseBitStart b i + j.val < 60 := by
      unfold phaseBitStart
      have := phaseMarkBlock_end b
      have := i.isLt
      have := j.isLt
      omega
    rw [applySingleRowRoute_eq (by decide : 0 < 60) _
      (fun s hs => of_decide_eq_true (stage s hs).2) _]
    have swap := applyRowsRoute_testBit 60 1 (compactPhaseRoute t) (fun s hs => (stage s hs).1)
      (fun s hs => of_decide_eq_true (stage s hs).2) (compactPhaseImages length (word / 32))
      0 (phaseBitStart b i + j.val) (by decide) inRange
    simp only [Nat.mul_zero, Nat.zero_add] at swap
    rw [swap, beq_iff_eq.mp (List.all_eq_true.mp routes j (List.mem_finRange j))]
    exact bits j

def compactPhaseImage (bits index : Nat) : Nat :=
  (bits >>> (3 * index)) % 2 ^ 3

private theorem MarkBits.image_eq {bits : Nat} {images : Images} (h : MarkBits bits images)
    (b : Fin 3) (i : Fin (phaseMarkBlock b).size) :
    compactPhaseImage bits ((phaseMarkBlock b).start + i.val) =
      (phaseMarkBlock b).marks.toList.idxOf images[((phaseMarkBlock b).marks[i.val]).val] := by
  obtain ⟨used, marked⟩ := h b i
  have bound : (phaseMarkBlock b).marks.toList.idxOf images[((phaseMarkBlock b).marks[i.val]).val] < 8 := by
    have size := List.idxOf_lt_length_of_mem used
    rw [Vector.length_toList] at size
    exact lt_of_lt_of_le size (phaseMarkBlock_size b)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases fit : j < 3
  · simpa only [compactPhaseImage, phaseBitStart, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      decide_eq_true fit, Bool.true_and, Nat.add_comm] using marked ⟨j, fit⟩
  · have hb : 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 3 ≤ j)
    simp only [compactPhaseImage, Nat.testBit_mod_two_pow, decide_eq_false fit, Bool.false_and,
      Nat.testBit_lt_two_pow (bound.trans_le hb)]

def compactPhaseRanks (bits : Nat) : Nat × Nat × Nat :=
  (rankImages 8 (Vector.ofFn fun i => compactPhaseImage bits i.val),
   rankImages 8 (Vector.ofFn fun i => compactPhaseImage bits (8 + i.val)),
   middleLane (compactPhaseImage bits 16) (compactPhaseImage bits 17))

private theorem compactPhaseRanks_eq {length word : Nat} (valid : checkPhaseWord length word = true) :
    compactPhaseRanks (compactPhaseImages length word) = packedPhaseRanks (routedWordImages length word) := by
  have projection (b : Fin 3) (i : Fin (phaseMarkBlock b).size) :
      compactPhaseImage (compactPhaseImages length word) ((phaseMarkBlock b).start + i.val) =
        packedMarkRank (phaseMarkBlock b).marks (routedWordImages length word) i := by
    rw [packedMarkRank, (routedWordImages_spec length word).image_eq]
    exact (compactPhaseImages_spec valid).image_eq b i
  have hc (i : Fin 8) := projection 0 i
  have he (i : Fin 8) := projection 1 i
  have hm (i : Fin 4) := projection 2 i
  change
    (rankImages 8 (Vector.ofFn fun i : Fin 8 => compactPhaseImage (compactPhaseImages length word) (0 + i.val)),
     rankImages 8 (Vector.ofFn fun i : Fin 8 => compactPhaseImage (compactPhaseImages length word) (8 + i.val)),
     middleLane (compactPhaseImage (compactPhaseImages length word) (16 + (0 : Fin 4).val))
       (compactPhaseImage (compactPhaseImages length word) (16 + (1 : Fin 4).val))) = _
  exact Prod.ext (congrArg (rankImages 8) (congrArg Vector.ofFn (funext hc)))
    (Prod.ext (congrArg (rankImages 8) (congrArg Vector.ofFn (funext he)))
      (congrArg₂ middleLane (hm 0) (hm 1)))

def checkCompactPhaseSolution (length word : Nat) (position : DensePhaseTwo) : Bool :=
  checkPhaseWord length word &&
    (compactPhaseRanks (compactPhaseImages length word) == (position.1.val, position.2.1.val, position.2.2.val))

theorem checkCompactPhaseSolution_eq (length word : Nat) (position : DensePhaseTwo) :
    checkCompactPhaseSolution length word position = checkPhaseSolution length word position := by
  unfold checkCompactPhaseSolution checkPhaseSolution
  by_cases valid : checkPhaseWord length word = true
  · simp only [valid, Bool.true_and, compactPhaseRanks_eq valid]
  · simp only [Bool.eq_false_iff.mpr valid, Bool.false_and]

end Rubik.Cube.Odd.HTM.WordCertificate
