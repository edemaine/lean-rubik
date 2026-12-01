module

public import Rubik.Slotnet61LookaheadPlanes
import Mathlib.Tactic

/-! Store all the wire planes in a single natural number. A switch exchanges
two contiguous blocks of bits at once. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network PackedBitPerm

def wireBlock (width wire : Nat) : Nat :=
  ((1 <<< width) - 1) <<< (wire * width)

theorem wireBlock_testBit (width wire i : Nat) :
    (wireBlock width wire).testBit i =
      decide (wire * width ≤ i ∧ i < (wire + 1) * width) := by
  unfold wireBlock
  rw [Nat.testBit_shiftLeft, show (1 : Nat) <<< width = 2 ^ width by simp [Nat.shiftLeft_eq],
    Nat.testBit_two_pow_sub_one]
  simp only [Nat.add_mul, Nat.one_mul]
  by_cases h : wire * width ≤ i
  · have he : i - wire * width < width ↔ i < wire * width + width := by omega
    simp [h, he]
  · simp [h]

theorem wireBlock_lane {width i : Nat} (hi : i < width) (a b : Nat) :
    (wireBlock width a).testBit (b * width + i) = decide (a = b) := by
  rw [wireBlock_testBit]
  rcases lt_trichotomy a b with hab | rfl | hab
  · have h : (a + 1) * width ≤ b * width := Nat.mul_le_mul_right width hab
    simp [ne_of_lt hab, not_lt_of_ge (h.trans (Nat.le_add_right _ _))]
  · simp [Nat.add_mul, hi]
  · have h : (b + 1) * width ≤ a * width := Nat.mul_le_mul_right width hab
    simp only [Nat.add_mul, Nat.one_mul] at h
    simp [ne_of_gt hab, show ¬ (a * width ≤ b * width + i) by omega]

def orderedBlockSwap (width low high bits : Nat) : Nat :=
  (Layer.apply ⟨(high - low) * width, wireBlock width low⟩ bits)

theorem orderedBlockSwap_testBit {width low high i : Nat} (hl : low < high) (hi : i < width)
    (wire bits : Nat) :
    (orderedBlockSwap width low high bits).testBit (wire * width + i) =
      bits.testBit ((if wire = low then high else if wire = high then low else wire) * width + i) := by
  let layer : Layer := ⟨(high - low) * width, wireBlock width low⟩
  have he : low * width + layer.distance = high * width := by
    dsimp [layer]
    rw [← Nat.add_mul, Nat.add_sub_of_le hl.le]
  have hv : layer.valid := by
    unfold Layer.valid
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    change ((wireBlock width low).testBit j &&
      (wireBlock width low <<< layer.distance).testBit j) = false
    have hrestore : wireBlock width low <<< layer.distance = wireBlock width high := by
      unfold wireBlock
      rw [← Nat.shiftLeft_add, he]
    rw [hrestore, wireBlock_testBit, wireBlock_testBit]
    have h : (low + 1) * width ≤ high * width := Nat.mul_le_mul_right width hl
    by_cases hlow : low * width ≤ j ∧ j < (low + 1) * width
    · simp [hlow, show ¬ (high * width ≤ j ∧ j < (high + 1) * width) by omega]
    · simp [hlow]
  change (layer.apply bits).testBit (wire * width + i) = _
  rw [Layer.testBit_apply _ hv]
  congr 1
  unfold Layer.source
  change (if (wireBlock width low).testBit (wire * width + i) then wire * width + i + layer.distance
    else if (wire * width + i ≥ layer.distance) && (wireBlock width low).testBit
        (wire * width + i - layer.distance) then wire * width + i - layer.distance
    else wire * width + i) = _
  rw [wireBlock_lane hi]
  by_cases hlow : wire = low
  · subst wire
    simp only [decide_true, ite_true]
    omega
  · simp only [hlow, Ne.symm hlow, decide_false, Bool.false_eq_true, ite_false]
    by_cases hhigh : wire = high
    · subst wire
      have hindex : high * width + i - layer.distance = low * width + i := by omega
      simp [show layer.distance ≤ high * width + i by omega, hindex, wireBlock_lane hi]
    · simp only [hhigh, ite_false]
      split
      · rename_i hit
        simp only [Bool.and_eq_true, decide_eq_true_eq, wireBlock_testBit] at hit
        have hin : high * width ≤ wire * width + i ∧
            wire * width + i < (high + 1) * width := by
          rw [Nat.add_mul, Nat.one_mul]
          rw [Nat.add_mul, Nat.one_mul] at hit
          omega
        have hb := (wireBlock_lane hi high wire).symm
        rw [wireBlock_testBit, decide_eq_true hin] at hb
        exact False.elim (hhigh (eq_comm.mp (decide_eq_true_eq.mp hb)))
      · rfl

def blockSwap (width a b bits : Nat) : Nat :=
  if a < b then orderedBlockSwap width a b bits
  else if b < a then orderedBlockSwap width b a bits
  else bits

theorem blockSwap_testBit {n width i : Nat} (hi : i < width) (a b wire : Fin n) (bits : Nat) :
    (blockSwap width a.val b.val bits).testBit (wire.val * width + i) =
      bits.testBit ((Equiv.swap a b wire).val * width + i) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · change a.val < b.val at hab
    unfold blockSwap
    rw [ite_eq_left hab, orderedBlockSwap_testBit hab hi]
    by_cases ha : wire = a
    · subst wire; simp
    · by_cases hb : wire = b
      · subst wire; simp [ne_of_gt hab]
      · simp [Equiv.swap_apply_of_ne_of_ne ha hb,
          show wire.val ≠ a.val from fun h => ha (Fin.ext h),
          show wire.val ≠ b.val from fun h => hb (Fin.ext h)]
  · simp [blockSwap]
  · change b.val < a.val at hba
    unfold blockSwap
    rw [ite_eq_right (not_lt_of_ge hba.le), ite_eq_left hba,
      orderedBlockSwap_testBit hba hi, Equiv.swap_comm a b]
    by_cases hb : wire = b
    · subst wire; simp
    · by_cases ha : wire = a
      · subst wire; simp [ne_of_gt hba]
      · simp [Equiv.swap_apply_of_ne_of_ne hb ha,
          show wire.val ≠ b.val from fun h => hb (Fin.ext h),
          show wire.val ≠ a.val from fun h => ha (Fin.ext h)]

def readLane {n : Nat} (width i bits : Nat) : Fin n → Bool :=
  fun wire => bits.testBit (wire.val * width + i)

def playBlocks {n : Nat} (width : Nat) (swaps : List (Fin n × Fin n)) (bits : Nat) : Nat :=
  swaps.foldl (fun pat ab => blockSwap width ab.1.val ab.2.val pat) bits

theorem readLane_playBlocks {n width i : Nat} (hi : i < width)
    (swaps : List (Fin n × Fin n)) (bits : Nat) :
    readLane width i (playBlocks width swaps bits) = eval colorSwap swaps (readLane width i bits) := by
  induction swaps generalizing bits with
  | nil => rfl
  | cons ab swaps ih =>
    simp only [playBlocks, List.foldl_cons, eval_cons, Equiv.Perm.mul_apply]
    rw [show swaps.foldl _ (blockSwap width ab.1.val ab.2.val bits) =
        playBlocks width swaps (blockSwap width ab.1.val ab.2.val bits) from rfl, ih]
    congr 1
    funext wire
    exact blockSwap_testBit hi ab.1 ab.2 wire bits

def placeBlock (width wire data : Nat) : Nat :=
  (data <<< (wire * width)) &&& wireBlock width wire

theorem placeBlock_testBit {width i : Nat} (hi : i < width) (a b data : Nat) :
    (placeBlock width a data).testBit (b * width + i) =
      if a = b then data.testBit i else false := by
  simp only [placeBlock, Nat.testBit_and, wireBlock_lane hi]
  by_cases h : a = b
  · subst b
    simp [Nat.testBit_shiftLeft]
  · simp [h]

def repeatBlock (width data : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => repeatBlock width data n ||| placeBlock width n data

theorem repeatBlock_testBit {width i : Nat} (hi : i < width) (data wire n : Nat) :
    (repeatBlock width data n).testBit (wire * width + i) =
      if wire < n then data.testBit i else false := by
  induction n with
  | zero => simp [repeatBlock]
  | succ n ih =>
    simp only [repeatBlock, Nat.testBit_or, ih, placeBlock_testBit hi]
    rcases lt_trichotomy wire n with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h, ne_of_gt h]
    · simp
    · have hn : ¬ wire < n + 1 := by omega
      simp only [not_lt_of_ge h.le, hn, ne_of_lt h, ite_false, Bool.false_or]

def applyPackedStage {n : Nat} (width : Nat) (stage : SwapOptions n) (act bits : Nat) : Nat :=
  selectPlane (repeatBlock width act n) (playBlocks width (stage false) bits)
    (playBlocks width (stage true) bits)

theorem readLane_applyPackedStage {n width i : Nat} (hi : i < width) (stage : SwapOptions n)
    (act bits : Nat) :
    readLane width i (applyPackedStage width stage act bits) =
      eval colorSwap (stage (act.testBit i)) (readLane width i bits) := by
  funext wire
  change (applyPackedStage width stage act bits).testBit (wire.val * width + i) = _
  simp only [applyPackedStage, testBit_selectPlane, repeatBlock_testBit hi, ite_eq_left wire.isLt]
  change (if act.testBit i then readLane width i (playBlocks width (stage true) bits) wire
      else readLane width i (playBlocks width (stage false) bits) wire) = _
  rw [readLane_playBlocks hi, readLane_playBlocks hi]
  cases act.testBit i <;> rfl

def runPacked {n : Nat} (width : Nat) : List (SwapOptions n) → List Nat → Nat → Nat
  | s :: ss, a :: acts, bits => runPacked width ss acts (applyPackedStage width s a bits)
  | _, _, bits => bits

theorem readLane_runPacked {n width i : Nat} (hi : i < width)
    (stages : List (SwapOptions n)) (acts : List Nat) (bits : Nat) :
    readLane (n := n) width i (runPacked width stages acts bits) =
      eval colorSwap (chosenSwaps stages (acts.map fun b => b.testBit i))
        (readLane (n := n) width i bits) := by
  induction stages generalizing acts bits with
  | nil => rfl
  | cons stage stages ih =>
    cases acts with
    | nil => rfl
    | cons act acts => rw [runPacked, ih, List.map_cons, eval_chosenSwaps_cons, readLane_applyPackedStage hi]

end Rubik.Cube.Slotnet61.Lookahead
