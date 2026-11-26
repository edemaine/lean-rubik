module

public import Rubik.OddHTMFastRoutedWord

/-! Check a column's corner and outer-edge ranks once, then compare the
corresponding sticker images for each of its twelve solution words. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

structure CosetProjectedSolutionColumn where
  column : CosetSolutionColumn
  cornerImages : Vector (Fin 54) 8
  edgeImages : Vector (Fin 54) 8

def projectionRank (marks expected : Vector (Fin 54) 8) : Nat :=
  rankImages 8 (Vector.ofFn fun i => marks.toList.idxOf expected[i.val])

def projectionMatches (marks expected : Vector (Fin 54) 8) (bits : Nat) : Bool :=
  (List.finRange 8).all fun i => imageAt bits marks[i.val] == expected[i.val]

private theorem projectionRank_eq {marks expected : Vector (Fin 54) 8} {bits : Nat}
    (matched : projectionMatches marks expected bits = true) :
    rankImages 8 (Vector.ofFn (packedMarkRank marks bits)) = projectionRank marks expected := by
  have h (i : Fin 8) : imageAt bits marks[i.val] = expected[i.val] :=
    beq_iff_eq.mp (List.all_eq_true.mp matched i (List.mem_finRange i))
  unfold projectionRank
  apply congrArg (fun images : Fin 8 → Nat => rankImages 8 (Vector.ofFn images))
  funext i
  simp only [packedMarkRank, h]

def CosetProjectedSolutionColumn.check (undoBase : List (Fin 18)) (budget : Nat)
    (saved : CosetProjectedSolutionColumn) : Bool :=
  let column := saved.column
  let ending := fastRoutedWordImages undoBase.length (encodeWord undoBase)
  (projectionRank phaseCornerMarks saved.cornerImages == column.corner.val) &&
    (projectionRank phaseEdgeMarks saved.edgeImages == column.edge.val) &&
    (List.finRange 12).all fun m =>
      let word := column.word m
      let images := replayPackedPrefix word.length word.code ending
      decide (word.length ≤ budget) && checkPhaseLabels images &&
        projectionMatches phaseCornerMarks saved.cornerImages images &&
        projectionMatches phaseEdgeMarks saved.edgeImages images &&
        (middleLane (packedMarkRank phaseSliceMarks images 0) (packedMarkRank phaseSliceMarks images 1) == m.val)

theorem CosetProjectedSolutionColumn.sound {undoBase : List (Fin 18)} {budget : Nat}
    {saved : CosetProjectedSolutionColumn} (checked : saved.check undoBase budget = true) :
    saved.column.check undoBase budget = true := by
  simp only [CosetProjectedSolutionColumn.check, Bool.and_eq_true] at checked
  obtain ⟨⟨corners, edges⟩, all⟩ := checked
  rw [← CosetSolutionColumn.checkFast_eq]
  apply List.all_eq_true.mpr
  intro m member
  have h := List.all_eq_true.mp all m member
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨fit, labels⟩, cornerImage⟩, edgeImage⟩, middle⟩ := h
  simp only [CosetSolutionWord.checkFast, Bool.and_eq_true]
  refine ⟨⟨fit, labels⟩, beq_iff_eq.mpr ?_⟩
  exact Prod.ext ((projectionRank_eq cornerImage).trans (beq_iff_eq.mp corners))
    (Prod.ext ((projectionRank_eq edgeImage).trans (beq_iff_eq.mp edges)) (beq_iff_eq.mp middle))

theorem cosetProjectedSolutionColumns_checked {undoBase : List (Fin 18)} {budget : Nat}
    {saved : List CosetProjectedSolutionColumn}
    (checked : saved.all (CosetProjectedSolutionColumn.check undoBase budget) = true) :
    (saved.map CosetProjectedSolutionColumn.column).all (CosetSolutionColumn.check undoBase budget) = true := by
  rw [List.all_map]
  exact List.all_eq_true.mpr fun row mem => CosetProjectedSolutionColumn.sound (List.all_eq_true.mp checked row mem)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
