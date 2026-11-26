module

public import Rubik.OddHTMKernelCosetSolutionColumns
public import Rubik.OddHTMFastPhaseWord
import Mathlib.Tactic

/-! Twelve compact subgroup words certify a column for reuse in coset covers. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate PairedPhaseTwo CosetBitmap

structure SubgroupSolutionColumn where
  column : CosetSolutionColumn
  images : Nat

private theorem compactPhaseImage_mod (bits : Nat) {i : Nat} (hi : i < 16) :
    compactPhaseImage (bits % 2 ^ 48) i = compactPhaseImage bits i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 3
  · have inside : 3 * i + j < 48 := by omega
    simp only [compactPhaseImage, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      decide_eq_true hj, decide_eq_true inside, Bool.true_and]
  · simp only [compactPhaseImage, Nat.testBit_mod_two_pow, decide_eq_false hj, Bool.false_and]

def SubgroupSolutionColumn.outerRanks (bits : Nat) : Nat × Nat :=
  let ranks := compactPhaseRanks bits
  (ranks.1, ranks.2.1)

private theorem SubgroupSolutionColumn.outerRanks_mod (bits : Nat) :
    SubgroupSolutionColumn.outerRanks (bits % 2 ^ 48) = SubgroupSolutionColumn.outerRanks bits := by
  unfold SubgroupSolutionColumn.outerRanks compactPhaseRanks
  apply Prod.ext
  · exact congrArg (rankImages 8) (congrArg Vector.ofFn (funext fun i : Fin 8 =>
      compactPhaseImage_mod bits (i.isLt.trans (by decide))))
  · exact congrArg (rankImages 8) (congrArg Vector.ofFn (funext fun i : Fin 8 =>
      compactPhaseImage_mod bits (by have := i.isLt; omega)))

def SubgroupSolutionColumn.check (radius : Nat) (saved : SubgroupSolutionColumn) : Bool :=
  let column := saved.column
  (SubgroupSolutionColumn.outerRanks saved.images == (column.corner.val, column.edge.val)) &&
    (List.finRange 12).all fun m =>
      let word := column.word m
      let images := compactPhaseImages word.length word.code
      decide (word.length ≤ radius) && checkPhaseWord word.length word.code &&
        (images % 2 ^ 48 == saved.images) &&
        (middleLane (compactPhaseImage images 16) (compactPhaseImage images 17) == m.val)

theorem SubgroupSolutionColumn.sound {radius : Nat} {saved : SubgroupSolutionColumn}
    (checked : saved.check radius = true) :
    RawColumnSound radius saved.column.corner (2 ^ saved.column.edge.val) := by
  intro g hc marked
  let m := (rowCoords g).2.2
  let word := saved.column.word m
  let bits := compactPhaseImages word.length word.code
  have he : rawEdgeRank g = saved.column.edge := by
    have eq : saved.column.edge.val = (rawEdgeRank g).val :=
      of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using marked)
    exact Fin.ext eq.symm
  have coords : rowCoords g = word.position :=
    Prod.ext hc (Prod.ext he rfl)
  obtain ⟨ranks, lanes⟩ := Bool.and_eq_true_iff.mp checked
  have lane := List.all_eq_true.mp lanes m (List.mem_finRange m)
  obtain ⟨⟨⟨fit, phase⟩, outer⟩, middle⟩ :=
    (Bool.and_eq_true_iff.mp lane).imp
      (fun h => (Bool.and_eq_true_iff.mp h).imp Bool.and_eq_true_iff.mp id) id
  have outerEq : SubgroupSolutionColumn.outerRanks bits = (saved.column.corner.val, saved.column.edge.val) := by
    rw [← SubgroupSolutionColumn.outerRanks_mod bits, beq_iff_eq.mp outer]
    exact beq_iff_eq.mp ranks
  have compact : checkCompactPhaseSolution word.length word.code word.position = true := by
    apply Bool.and_eq_true_iff.mpr
    have corner : (compactPhaseRanks bits).1 = saved.column.corner.val := congrArg Prod.fst outerEq
    have edge : (compactPhaseRanks bits).2.1 = saved.column.edge.val := congrArg Prod.snd outerEq
    exact ⟨phase, beq_iff_eq.mpr (Prod.ext corner (Prod.ext edge (beq_iff_eq.mp middle)))⟩
  rw [checkCompactPhaseSolution_eq] at compact
  have solved := solvedBy_mono (checkPhaseSolution_sound compact coords) (of_decide_eq_true fit)
  exact ⟨g.property.2, by simpa only [one_mul, Subgroup.coe_inv] using solvedBy_inverse solved⟩

def savedSubgroupSolutionColumns (columns : List SubgroupSolutionColumn) (corner : Fin 40320) : Nat :=
  rawColumnHoleMask ((columns.filter fun saved => saved.column.corner == corner).map fun saved => saved.column.edge)

theorem savedSubgroupSolutionColumns_sound {radius : Nat} {columns : List SubgroupSolutionColumn}
    (checked : columns.all (SubgroupSolutionColumn.check radius) = true) (corner : Fin 40320) :
    RawColumnSound radius corner (savedSubgroupSolutionColumns columns corner) := by
  intro g hc marked
  obtain ⟨saved, member, edge⟩ := List.mem_map.mp ((rawColumnHoleMask_marked _ _).mp marked)
  obtain ⟨used, same⟩ := List.mem_filter.mp member
  have h := SubgroupSolutionColumn.sound (List.all_eq_true.mp checked saved used)
  exact h g (hc.trans (beq_iff_eq.mp same).symm) (by rw [edge, Nat.testBit_two_pow]; simp)

theorem RawColumnSound.or {radius : Nat} {corner : Fin 40320} {left right : Nat}
    (first : RawColumnSound radius corner left) (second : RawColumnSound radius corner right) :
    RawColumnSound radius corner (left ||| right) := by
  intro g hc marked
  rw [Nat.testBit_or, Bool.or_eq_true] at marked
  exact marked.elim (first g hc) (second g hc)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
