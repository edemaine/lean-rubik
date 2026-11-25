module

public import Rubik.OddHTMKernelCosetRows
import Mathlib.Tactic

/-! A recorded word from the solved cube certifies a single coset position. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

/-- Undo the representative after the recorded word and check the resulting
subgroup coordinate. -/
def checkCosetSolutionWord (undoBase : List (Fin 18)) (budget length code : Nat)
    (position : DensePhaseTwo) : Bool :=
  let relative := decodeWord length code ++ undoBase
  let images := routedWordImages relative.length (encodeWord relative)
  decide (length ≤ budget) && checkPhaseLabels images &&
    (packedPhaseRanks images == (position.1.val, position.2.1.val, position.2.2.val))

theorem checkCosetSolutionWord_sound {base : PositionPerm} {undoBase : List (Fin 18)}
    {budget length code : Nat} {position : DensePhaseTwo}
    (undoBase_correct : eval action (undoBase.map turnAt) = base⁻¹)
    (checked : checkCosetSolutionWord undoBase budget length code position = true) :
    CosetRowSound base budget (pairedOfLegacy position).1
      (2 ^ bitIndex (pairedOfLegacy position).2.1 (pairedOfLegacy position).2.2) := by
  let word := decodeWord length code
  let relative := word ++ undoBase
  let images := routedWordImages relative.length (encodeWord relative)
  change (decide (length ≤ budget) && checkPhaseLabels images &&
    (packedPhaseRanks images == (position.1.val, position.2.1.val, position.2.2.val))) = true at checked
  obtain ⟨⟨fit, labels⟩, ranks⟩ := (Bool.and_eq_true_iff.mp checked).imp
    Bool.and_eq_true_iff.mp beq_iff_eq.mp
  have packed : ImageBits images (wordImages relative) := by
    have h := routedWordImages_spec relative.length (encodeWord relative)
    rwa [decodeWord_encode] at h
  have matched := word_matches relative
  let q : preservedPhase := ⟨eval action (relative.map turnAt), word_mem_cubeGroup _,
    checkPhaseLabels_sound packed matched labels⟩
  have hq : rowCoords q = position := by
    have h := (packedPhaseRanks_eq (g := q) packed matched).symm.trans ranks
    exact Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Prod.ext (Fin.ext (congrArg (fun x : Nat × Nat × Nat => x.2.1) h))
        (Fin.ext (congrArg (fun x : Nat × Nat × Nat => x.2.2) h)))
  have positionWord : base * q.val = eval action (word.map turnAt) := by
    change base * eval action ((word ++ undoBase).map turnAt) = _
    rw [List.map_append, eval_append, undoBase_correct, ← mul_assoc, mul_inv_cancel, one_mul]
  have solved : SolvedBy budget (base * q.val) := by
    refine ⟨undo inverseTurn (word.map turnAt), ?_, ?_⟩
    · simpa only [undo_length, List.length_map, word, decodeWord_length] using of_decide_eq_true fit
    · rw [positionWord, eval_undo action inverseTurn inverseTurn_action, inv_mul_cancel]
  have hit : CosetHit base budget (q⁻¹).val :=
    ⟨(q⁻¹).property.2, by simpa only [Subgroup.coe_inv, inv_inv] using solved⟩
  have marked := CosetRowSound.singleton hit
  rwa [← pairedOfLegacy_rowCoords, hq] at marked

structure CosetSolutionWord where
  position : DensePhaseTwo
  length : Nat
  code : Nat

def CosetSolutionWord.check (undoBase : List (Fin 18)) (budget : Nat) (w : CosetSolutionWord) : Bool :=
  checkCosetSolutionWord undoBase budget w.length w.code w.position

def CosetSolutionWord.rows (words : List CosetSolutionWord) (corner : Fin 40320) : Nat :=
  rowBits corner (words.map fun w => pairedOfLegacy w.position)

theorem CosetSolutionWord.rows_sound {base : PositionPerm} {undoBase : List (Fin 18)} {budget : Nat}
    {words : List CosetSolutionWord} (undoBase_correct : eval action (undoBase.map turnAt) = base⁻¹)
    (checked : words.all (CosetSolutionWord.check undoBase budget) = true) (corner : Fin 40320) :
    CosetRowSound base budget corner (CosetSolutionWord.rows words corner) := by
  unfold CosetSolutionWord.rows
  induction words with
  | nil =>
    intro g hc marked
    simp [rowBits] at marked
  | cons w rest ih =>
    have ⟨hw, ht⟩ := Bool.and_eq_true_iff.mp checked
    have tail := ih ht
    simp only [List.map_cons, rowBits]
    split
    · rename_i hc
      exact (hc ▸ checkCosetSolutionWord_sound undoBase_correct hw).or tail
    · exact tail

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
