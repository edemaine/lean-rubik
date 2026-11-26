module

public import Rubik.OddHTMFastRoutedWord
import Mathlib.Tactic

/-! Compute all sticker labels in parallel in the low bits of the six-bit lanes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

set_option exponentiation.threshold 512

/-- Truth table for sticker labels, expressed as conjunctions of input literals. -/
def labelLowCircuit {α : Type} (meet join : α → α → α) (input : Fin 6 → α × α) : α :=
  let term0 := meet (meet (meet ((input 2).1) ((input 3).1)) ((input 4).2)) ((input 5).2)
  let term1 := meet (meet (meet (meet ((input 1).1) ((input 2).1)) ((input 4).1)) ((input 5).1)) ((input 3).2)
  let term2 := meet (meet (meet (meet ((input 1).1) ((input 5).1)) ((input 2).2)) ((input 3).2)) ((input 4).2)
  let term3 := meet (meet (meet (meet ((input 2).1) ((input 5).1)) ((input 1).2)) ((input 3).2)) ((input 4).2)
  let term4 := meet (meet (meet (meet ((input 0).1) ((input 1).2)) ((input 2).2)) ((input 3).2)) ((input 4).2)
  let term5 := meet (meet (meet (meet ((input 0).2) ((input 1).2)) ((input 2).2)) ((input 3).2)) ((input 5).2)
  join (join (join term0 term1) (join term2 term3)) (join term4 term5)

def labelHighCircuit {α : Type} (meet join : α → α → α) (input : Fin 6 → α × α) : α :=
  let term0 := meet (meet (meet ((input 0).1) ((input 1).1)) ((input 2).1)) ((input 3).2)
  let term1 := meet (meet (meet ((input 0).1) ((input 1).1)) ((input 3).2)) ((input 4).2)
  let term2 := meet (meet (meet ((input 0).1) ((input 2).1)) ((input 3).2)) ((input 4).2)
  let term3 := meet (meet (meet (meet ((input 0).1) ((input 1).1)) ((input 2).1)) ((input 4).1)) ((input 5).2)
  let term4 := meet (meet (meet (meet ((input 0).1) ((input 1).1)) ((input 2).1)) ((input 5).1)) ((input 4).2)
  let term5 := meet (meet (meet (meet ((input 0).1) ((input 3).1)) ((input 4).1)) ((input 5).1)) ((input 1).2)
  let term6 := meet (meet (meet (meet ((input 0).1) ((input 3).1)) ((input 4).1)) ((input 5).1)) ((input 2).2)
  let term7 := meet (meet (meet (meet ((input 1).1) ((input 2).1)) ((input 4).1)) ((input 5).1)) ((input 0).2)
  let term8 := meet (meet (meet ((input 1).1) ((input 0).2)) ((input 2).2)) ((input 5).2)
  let term9 := meet (meet (meet (meet ((input 0).1) ((input 3).1)) ((input 5).1)) ((input 1).2)) ((input 2).2)
  let term10 := meet (meet (meet (meet ((input 0).1) ((input 4).1)) ((input 5).1)) ((input 1).2)) ((input 2).2)
  let term11 := meet (meet (meet (meet ((input 3).1) ((input 4).1)) ((input 5).1)) ((input 1).2)) ((input 2).2)
  let term12 := meet (meet (meet ((input 0).2) ((input 2).2)) ((input 3).2)) ((input 5).2)
  let term13 := meet (meet (meet ((input 0).2) ((input 2).2)) ((input 4).2)) ((input 5).2)
  let term14 := meet (meet (meet ((input 2).2) ((input 3).2)) ((input 4).2)) ((input 5).2)
  let term15 := meet (meet (meet (meet ((input 1).1) ((input 3).1)) ((input 0).2)) ((input 4).2)) ((input 5).2)
  let term16 := meet (meet (meet (meet ((input 2).1) ((input 4).1)) ((input 0).2)) ((input 1).2)) ((input 3).2)
  let term17 := meet (meet (meet (meet ((input 2).1) ((input 4).1)) ((input 0).2)) ((input 1).2)) ((input 5).2)
  let term18 := meet (meet (meet (meet (meet ((input 2).1) ((input 3).1)) ((input 5).1)) ((input 0).2)) ((input 1).2)) ((input 4).2)
  join (join (join (join (join term0 term1) (join term2 term3)) (join (join term4 term5) (join term6 term7))) (join (join (join term8 term9) (join term10 term11)) (join (join term12 term13) (join term14 term15)))) (join (join term16 term17) term18)

def stickerLaneLowBits : Nat := 0x41041041041041041041041041041041041041041041041041041041041041041041041041041041

def phaseLabelLowReference : Nat := 0x41041040000000000000000000000001041041000000000000000041

def phaseLabelHighReference : Nat := 0x1000040040001000040040040040000040001001000040001001001001000001001040040041041

def stickerBitPlane (bits : Nat) (k : Fin 6) : Nat × Nat :=
  let plane := (bits >>> k.val) &&& stickerLaneLowBits
  (plane, stickerLaneLowBits ^^^ plane)

def phaseLabelLowPlane (bits : Nat) : Nat :=
  labelLowCircuit (· &&& ·) (· ||| ·) (stickerBitPlane bits) &&& stickerLaneLowBits

def phaseLabelHighPlane (bits : Nat) : Nat :=
  labelHighCircuit (· &&& ·) (· ||| ·) (stickerBitPlane bits) &&& stickerLaneLowBits

def checkPhaseLabelsByPlanes (bits : Nat) : Bool :=
  (phaseLabelLowPlane bits == phaseLabelLowReference) &&
    (phaseLabelHighPlane bits == phaseLabelHighReference)

private theorem stickerLaneLowBits_at (i : Fin 54) :
    stickerLaneLowBits.testBit (6 * i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem phaseLabelReference_at (i : Fin 54) :
    phaseLabelLowReference.testBit (6 * i.val) = (packedPhaseLabel i).testBit 0 ∧
    phaseLabelHighReference.testBit (6 * i.val) = (packedPhaseLabel i).testBit 1 := by
  fin_cases i <;> decide +kernel

private theorem phaseLabelStored_offLane (j : Nat) (off : ¬ (j < 324 ∧ j % 6 = 0)) :
    stickerLaneLowBits.testBit j = false ∧
      phaseLabelLowReference.testBit j = false ∧ phaseLabelHighReference.testBit j = false := by
  by_cases fit : j < 324
  · have checked : ∀ i : Fin 324, i.val % 6 ≠ 0 →
          stickerLaneLowBits.testBit i.val = false ∧ phaseLabelLowReference.testBit i.val = false ∧
          phaseLabelHighReference.testBit i.val = false := by decide +kernel
    exact checked ⟨j, fit⟩ fun aligned => off ⟨fit, aligned⟩
  · have bound : 2 ^ 324 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega)
    exact ⟨Nat.testBit_lt_two_pow ((by decide : stickerLaneLowBits < 2 ^ 324).trans_le bound),
      Nat.testBit_lt_two_pow ((by decide : phaseLabelLowReference < 2 ^ 324).trans_le bound),
      Nat.testBit_lt_two_pow ((by decide : phaseLabelHighReference < 2 ^ 324).trans_le bound)⟩

private def labelInputBits (index : Fin 64) (k : Fin 6) : Bool × Bool :=
  (index.val.testBit k.val, !index.val.testBit k.val)

private theorem labelCircuitAt (index : Fin 64) :
    labelLowCircuit (· && ·) (· || ·) (labelInputBits index) =
        (packedPhaseLabel (Fin.ofNat 54 index.val)).testBit 0 ∧
      labelHighCircuit (· && ·) (· || ·) (labelInputBits index) =
        (packedPhaseLabel (Fin.ofNat 54 index.val)).testBit 1 := by
  fin_cases index <;> decide +kernel

private def stickerIndex (bits : Nat) (i : Fin 54) : Fin 64 :=
  ⟨(bits >>> (6 * i.val)) % 2 ^ 6, Nat.mod_lt _ (by decide)⟩

private theorem stickerIndex_image (bits : Nat) (i : Fin 54) :
    Fin.ofNat 54 (stickerIndex bits i).val = imageAt bits i := by
  simp only [stickerIndex, imageAt, Nat.shiftRight_eq_div_pow]
  rw [pow_mul]
  rfl

private theorem stickerBitPlane_at (bits : Nat) (k : Fin 6) (i : Fin 54) :
    ((stickerBitPlane bits k).1.testBit (6 * i.val),
      (stickerBitPlane bits k).2.testBit (6 * i.val)) = labelInputBits (stickerIndex bits i) k := by
  have fit := decide_eq_true k.isLt
  simp only [stickerBitPlane, labelInputBits, stickerIndex, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, stickerLaneLowBits_at, fit,
    Bool.true_and, Bool.and_true, Bool.true_xor, Nat.add_comm (6 * i.val)]

private theorem phaseLabelPlane_at (bits : Nat) (i : Fin 54) :
    (phaseLabelLowPlane bits).testBit (6 * i.val) = (packedPhaseLabel (imageAt bits i)).testBit 0 ∧
      (phaseLabelHighPlane bits).testBit (6 * i.val) = (packedPhaseLabel (imageAt bits i)).testBit 1 := by
  have circuit := labelCircuitAt (stickerIndex bits i)
  rw [stickerIndex_image] at circuit
  have low (k : Fin 6) : (stickerBitPlane bits k).1.testBit (6 * i.val) =
      (labelInputBits (stickerIndex bits i) k).1 := congrArg Prod.fst (stickerBitPlane_at bits k i)
  have high (k : Fin 6) : (stickerBitPlane bits k).2.testBit (6 * i.val) =
      (labelInputBits (stickerIndex bits i) k).2 := congrArg Prod.snd (stickerBitPlane_at bits k i)
  constructor
  · simpa only [phaseLabelLowPlane, labelLowCircuit, Nat.testBit_and, Nat.testBit_or,
      stickerLaneLowBits_at, Bool.and_true, low, high] using circuit.1
  · simpa only [phaseLabelHighPlane, labelHighCircuit, Nat.testBit_and, Nat.testBit_or,
      stickerLaneLowBits_at, Bool.and_true, low, high] using circuit.2

private theorem packedPhaseLabel_eq_of_testBit {a b : Fin 54}
    (low : (packedPhaseLabel a).testBit 0 = (packedPhaseLabel b).testBit 0)
    (high : (packedPhaseLabel a).testBit 1 = (packedPhaseLabel b).testBit 1) :
    packedPhaseLabel a = packedPhaseLabel b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rcases k with _ | k
  · exact low
  rcases k with _ | k
  · exact high
  have bound : 4 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega : 2 ≤ k + 2)
  have small (i : Fin 54) : packedPhaseLabel i < 4 := Nat.mod_lt _ (by decide)
  rw [Nat.testBit_lt_two_pow ((small a).trans_le bound),
    Nat.testBit_lt_two_pow ((small b).trans_le bound)]

theorem checkPhaseLabelsByPlanes_eq (bits : Nat) :
    checkPhaseLabelsByPlanes bits = checkPhaseLabels bits := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkPhaseLabelsByPlanes, checkPhaseLabels, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨lo, hi⟩ i _
    obtain ⟨actualLow, actualHigh⟩ := phaseLabelPlane_at bits i
    obtain ⟨expectedLow, expectedHigh⟩ := phaseLabelReference_at i
    rw [lo] at actualLow
    rw [hi] at actualHigh
    exact packedPhaseLabel_eq_of_testBit (actualLow.symm.trans expectedLow) (actualHigh.symm.trans expectedHigh)
  · intro checked
    have atLane (i : Fin 54) : (phaseLabelLowPlane bits).testBit (6 * i.val) =
          phaseLabelLowReference.testBit (6 * i.val) ∧
        (phaseLabelHighPlane bits).testBit (6 * i.val) = phaseLabelHighReference.testBit (6 * i.val) := by
      obtain ⟨actualLow, actualHigh⟩ := phaseLabelPlane_at bits i
      obtain ⟨expectedLow, expectedHigh⟩ := phaseLabelReference_at i
      have good := checked i (List.mem_finRange i)
      rw [good] at actualLow actualHigh
      exact ⟨actualLow.trans expectedLow.symm, actualHigh.trans expectedHigh.symm⟩
    have atBit (j : Nat) : (phaseLabelLowPlane bits).testBit j = phaseLabelLowReference.testBit j ∧
        (phaseLabelHighPlane bits).testBit j = phaseLabelHighReference.testBit j := by
      by_cases aligned : j < 324 ∧ j % 6 = 0
      · let i : Fin 54 := ⟨j / 6, by omega⟩
        have equal : 6 * i.val = j := by dsimp [i]; omega
        simpa only [equal] using atLane i
      · obtain ⟨mask, lo, hi⟩ := phaseLabelStored_offLane j aligned
        constructor <;> simp only [phaseLabelLowPlane, phaseLabelHighPlane, Nat.testBit_and,
          mask, lo, hi, Bool.and_false]
    exact ⟨Nat.eq_of_testBit_eq fun j => (atBit j).1, Nat.eq_of_testBit_eq fun j => (atBit j).2⟩

end Rubik.Cube.Odd.HTM.WordCertificate

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

/-- Validate a recorded repair with packed word replay and parallel sticker labels. -/
def CosetSolutionWord.checkBitPlanes (undoBase : List (Fin 18)) (budget : Nat)
    (word : CosetSolutionWord) : Bool :=
  let ending := fastRoutedWordImages undoBase.length (encodeWord undoBase)
  let images := replayPackedPrefix word.length word.code ending
  decide (word.length ≤ budget) && checkPhaseLabelsByPlanes images &&
    (packedPhaseRanks images == (word.position.1.val, word.position.2.1.val, word.position.2.2.val))

theorem CosetSolutionWord.checkBitPlanes_eq (undoBase : List (Fin 18)) (budget : Nat) :
    CosetSolutionWord.checkBitPlanes undoBase budget = CosetSolutionWord.check undoBase budget := by
  rw [← CosetSolutionWord.checkFast_eq]
  funext word
  simp only [CosetSolutionWord.checkBitPlanes, CosetSolutionWord.checkFast, checkPhaseLabelsByPlanes_eq]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
