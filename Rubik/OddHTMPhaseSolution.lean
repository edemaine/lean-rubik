module

public import Rubik.OddHTMRoutedWord
public import Rubik.OddHTMVectorRank
public import Rubik.OddHTMRowBitmap
import Mathlib.Tactic

/-! Connect an offline phase-two word to the bitmap coordinate it solves. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

open CosetBitmap

def phaseCornerMarks : Vector (Fin 54) 8 := #v[20, 23, 28, 31, 41, 44, 49, 52]
def phaseEdgeMarks : Vector (Fin 54) 8 := #v[3, 5, 8, 10, 18, 26, 39, 47]
def phaseSliceMarks : Vector (Fin 54) 4 := #v[13, 15, 34, 36]

private theorem cornerMarks_spec (i : Fin 8) :
    stickerAt phaseCornerMarks[i.val] = (phaseCornerIndex.symm i).val := by
  fin_cases i <;> decide +kernel

private theorem edgeMarks_spec (i : Fin 8) :
    stickerAt phaseEdgeMarks[i.val] = (phaseEdgeIndex.symm i).val := by
  fin_cases i <;> decide +kernel

private theorem sliceMarks_spec (i : Fin 4) :
    stickerAt phaseSliceMarks[i.val] = (phaseMiddleIndex.symm i).val := by
  fin_cases i <;> decide +kernel

def packedMarkRank {n : Nat} (marks : Vector (Fin 54) n) (code : Nat) (i : Fin n) : Nat :=
  marks.toList.idxOf (imageAt code marks[i.val])

private theorem packedMarkRank_eq {n arity : Nat} {axis : Axis}
    (markIndex : Mark arity axis ≃ Fin n) (marks : Vector (Fin 54) n)
    (hmarks : ∀ i : Fin n, stickerAt marks[i.val] = (markIndex.symm i).val)
    (hn : marks.toList.Nodup) {code : Nat} {images : Images} {g : preservedPhase}
    (hb : ImageBits code images) (hg : Matches images g.val) (i : Fin n) :
    packedMarkRank marks code i = (markIndex.permCongr (markedPermutation g arity axis) i).val := by
  let j := markIndex.permCongr (markedPermutation g arity axis) i
  have him : imageAt code marks[i.val] = marks[j.val] := by
    apply stickerAt_injective
    rw [hb.image_eq, hg, hmarks, hmarks]
    dsimp [j, Equiv.permCongr_apply]
    rw [Equiv.symm_apply_apply]
    rfl
  rw [packedMarkRank, him]
  have hj : j.val < marks.toList.length := by simp
  simpa only [Vector.getElem_toList] using hn.idxOf_getElem (i := j.val) hj

def middleLane (a b : Nat) : Nat :=
  3 * a + if b < a then b else b - 1

private theorem middleIndex_val (p : Fin 2 ↪ Fin 4) :
    (middleIndex p).val = middleLane (p 0).val (p 1).val := by
  have hne := embedding_pair_ne p
  change ((finSuccAboveEquiv (p 0)).symm ⟨p 1, hne⟩).val +
    3 * (p 0).val = middleLane (p 0).val (p 1).val
  generalize p 0 = a at hne ⊢
  generalize p 1 = b at hne ⊢
  fin_cases a <;> fin_cases b <;> first | contradiction | rfl

def packedPhaseRanks (code : Nat) : Nat × Nat × Nat :=
  (rankImages 8 (Vector.ofFn (packedMarkRank phaseCornerMarks code)),
   rankImages 8 (Vector.ofFn (packedMarkRank phaseEdgeMarks code)),
   middleLane (packedMarkRank phaseSliceMarks code 0) (packedMarkRank phaseSliceMarks code 1))

theorem packedPhaseRanks_eq {code : Nat} {images : Images} {g : preservedPhase}
    (hb : ImageBits code images) (hg : Matches images g.val) :
    packedPhaseRanks code = ((rowCoords g).1.val, (rowCoords g).2.1.val, (rowCoords g).2.2.val) := by
  have hc := packedMarkRank_eq phaseCornerIndex phaseCornerMarks cornerMarks_spec
    (by decide +kernel) hb hg
  have he := packedMarkRank_eq phaseEdgeIndex phaseEdgeMarks edgeMarks_spec
    (by decide +kernel) hb hg
  have hm := packedMarkRank_eq phaseMiddleIndex phaseSliceMarks sliceMarks_spec
    (by decide +kernel) hb hg
  simp only [packedPhaseRanks, funext hc, funext he, hm, rankImages_perm]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  let p : Fin 2 ↪ Fin 4 :=
    (Equiv.embeddingCongr (.refl _) phaseMiddleIndex) (middleImages g)
  change _ = (middleIndex p).val
  rw [middleIndex_val]
  congr 2

/-- The bit mask records exactly the turns that preserve phase two. -/
def phaseTurnCodes : Nat := 0x12fd2

private theorem phaseTurnCodes_spec (t : Fin 18) :
    phaseTurnCodes.testBit t.val = decide (turnAt t ∈ phaseTwoMoves) := by
  fin_cases t <;> decide +kernel

def checkPhaseWord : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, code =>
    phaseTurnCodes.testBit (Fin.ofNat 18 (code % 32)).val && checkPhaseWord n (code / 32)

private theorem checkPhaseWord_sound {n code : Nat} (h : checkPhaseWord n code = true) :
    eval action ((decodeWord n code).map turnAt) ∈ phaseTwoGroup := by
  induction n generalizing code with
  | zero => exact one_mem _
  | succ n ih =>
    simp only [checkPhaseWord, phaseTurnCodes_spec, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [decodeWord, List.map_cons, eval_cons]
    exact mul_mem (ih h.2) (Subgroup.subset_closure (List.mem_map_of_mem h.1))

/-- The certificate records a word from the solved cube to the claimed coordinate. -/
def checkPhaseSolution (turns code : Nat) (q : DensePhaseTwo) : Bool :=
  checkPhaseWord turns code &&
    (packedPhaseRanks (routedWordImages turns code) == (q.1.val, q.2.1.val, q.2.2.val))

theorem checkPhaseSolution_sound {turns code : Nat} {q : DensePhaseTwo}
    (h : checkPhaseSolution turns code q = true) {g : preservedPhase} (hg : rowCoords g = q) :
    SolvedBy turns g.val := by
  obtain ⟨hm, hc⟩ := Bool.and_eq_true_iff.mp h
  let w := (decodeWord turns code).map turnAt
  let p : preservedPhase := ⟨eval action w, WordCertificate.phaseTwoGroup_eq ▸ checkPhaseWord_sound hm⟩
  have hr := packedPhaseRanks_eq (routedWordImages_spec turns code) (g := p) (word_matches _)
  rw [beq_iff_eq.mp hc, ← hg] at hr
  have hrow : rowCoords p = rowCoords g :=
    Prod.ext (Fin.ext (congrArg Prod.fst hr).symm)
      (Prod.ext (Fin.ext (congrArg (fun x : Nat × Nat × Nat => x.2.1) hr).symm)
        (Fin.ext (congrArg (fun x : Nat × Nat × Nat => x.2.2) hr).symm))
  have heq : p = g := (densePhaseTwo.injective.comp phaseCoordinates_bijective.1) hrow
  subst g
  refine ⟨undo inverseTurn w, ?_, ?_⟩
  · simp only [undo_length, w, List.length_map, decodeWord_length, le_refl]
  · exact (eval_undo action inverseTurn inverseTurn_action w).symm ▸ inv_mul_cancel (eval action w)

end Rubik.Cube.Odd.HTM.WordCertificate
