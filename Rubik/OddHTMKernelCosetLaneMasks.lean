module

public import Rubik.OddHTMKernelCosetRawLanes
public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Check the physical lanes left uncovered by a raw column bitmap. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo CosetBitmap WordCertificate

set_option maxRecDepth 8192

private theorem allowedRawEdgeRanks_marked (g : preservedPhase) :
    (allowedRawEdgeRanks (PairedPhaseTwo.coords g).1 (PairedPhaseTwo.coords g).2.2).testBit
      (rawEdgeRank g).val = true := by
  have c : phaseEvenRankMask8.testBit (PairedPhaseTwo.coords g).1.val = even (corners g) := by
    rw [phaseEvenRankMask8_correct]
    exact evenRankMask_testBit 8 (corners g)
  have m : phaseEvenRankMask4.testBit (PairedPhaseTwo.coords g).2.2.val = even (middle g) := by
    rw [phaseEvenRankMask4_correct]
    exact evenRankMask_testBit 4 (middle g)
  have e : phaseEvenRankMask8.testBit (rawEdgeRank g).val = even (edges g) := by
    rw [phaseEvenRankMask8_correct]
    exact evenRankMask_testBit 8 (edges g)
  have flip (a b d : Bool) (h : d = (a == b)) : (a == d) = b := by
    cases a <;> cases b <;> cases d <;> simp_all
  unfold allowedRawEdgeRanks
  rw [c, m, flip _ _ _ (middle_even g)]
  cases parity : even (edges g)
  · simp only [Bool.false_eq_true, ite_false, Nat.testBit_xor, e, parity, Bool.xor_false, rawFullColumns,
      Nat.testBit_two_pow_sub_one, decide_eq_true (rawEdgeRank g).isLt]
  · simp only [ite_true, e, parity]

theorem RawCosetLaneSound.or {base : PositionPerm} {budget : Nat} {corner : Fin 40320}
    {a b : Fin 24 → Nat} (ha : RawCosetLaneSound base budget corner a)
    (hb : RawCosetLaneSound base budget corner b) :
    RawCosetLaneSound base budget corner (fun m => a m ||| b m) := by
  intro g hc marked
  rw [Nat.testBit_or, Bool.or_eq_true] at marked
  exact marked.elim (ha g hc) (hb g hc)

theorem RawCosetColumnSound.with_lane_masks {base : PositionPerm} {budget columns : Nat} {corner : Fin 40320}
    {lanes : Fin 24 → Nat} (wide : RawCosetColumnSound base budget corner columns)
    (sparse : RawCosetLaneSound base budget corner lanes)
    (coverage : checkRawColumnsInLanes corner (rawFullColumns ^^^ columns) (Vector.ofFn lanes) = true) :
    CosetRowSound base budget corner physicalBits := by
  intro g hc _
  let e := rawEdgeRank g
  let lane := (PairedPhaseTwo.coords g).2.2
  by_cases wideHit : columns.testBit e.val = true
  · exact wide g hc wideHit
  have notWide : columns.testBit e.val = false := Bool.eq_false_iff.mpr wideHit
  have room : (rawFullColumns ^^^ columns).testBit e.val = true := by
    simp only [Nat.testBit_xor, rawFullColumns, Nat.testBit_two_pow_sub_one,
      decide_eq_true e.isLt, notWide, Bool.xor_false]
  have enabled : (allowedRawEdgeRanks corner lane).testBit e.val = true := by
    rw [← hc]
    exact allowedRawEdgeRanks_marked g
  have verified := List.all_eq_true.mp coverage lane (List.mem_finRange lane)
  have bit := congrArg (fun n : Nat => n.testBit e.val) (beq_iff_eq.mp verified)
  simp only [Nat.testBit_and, room, enabled, Bool.true_and, Vector.getElem_ofFn, Fin.eta] at bit
  exact sparse g hc bit

def CosetSolutionWord.rawLaneBits (corner : Fin 40320) (lane : Fin 24) : List CosetSolutionWord → Nat
  | [] => 0
  | w :: rest =>
    if w.position.1 = corner ∧ (pairedOfLegacy w.position).2.2 = lane then
      2 ^ w.position.2.1.val ||| CosetSolutionWord.rawLaneBits corner lane rest
    else CosetSolutionWord.rawLaneBits corner lane rest

theorem CosetSolutionWord.rawLaneBits_sound {base : PositionPerm} {undoBase : List (Fin 18)}
    {budget : Nat} {words : List CosetSolutionWord}
    (undo : eval action (undoBase.map turnAt) = base⁻¹)
    (checked : words.all (CosetSolutionWord.check undoBase budget) = true) (corner : Fin 40320) :
    RawCosetLaneSound base budget corner (fun lane => CosetSolutionWord.rawLaneBits corner lane words) := by
  induction words with
  | nil =>
    intro g hc marked
    simp [CosetSolutionWord.rawLaneBits] at marked
  | cons w rest ih =>
    obtain ⟨first, tail⟩ := Bool.and_eq_true_iff.mp checked
    intro g hc marked
    change (CosetSolutionWord.rawLaneBits corner (PairedPhaseTwo.coords g).2.2 (w :: rest)).testBit
      (rawEdgeRank g).val = true at marked
    unfold CosetSolutionWord.rawLaneBits at marked
    split at marked
    · rename_i position
      rw [Nat.testBit_or, Bool.or_eq_true] at marked
      rcases marked with atPoint | later
      · have rawEq : w.position.2.1 = rawEdgeRank g := by
          apply Fin.ext
          simp only [Nat.testBit_two_pow, beq_iff_eq, decide_eq_true_eq] at atPoint
          omega
        have edgeEq : (pairedOfLegacy w.position).2.1 = (PairedPhaseTwo.coords g).2.1 := by
          rw [← pairedOfLegacy_rowCoords g]
          apply Fin.ext
          change w.position.2.1.val / 2 = (rowCoords g).2.1.val / 2
          exact congrArg (fun edge : Fin 40320 => edge.val / 2) rawEq
        apply checkCosetSolutionWord_sound undo first g (hc.trans position.1.symm)
        rw [← edgeEq, ← position.2, Nat.testBit_two_pow]
        simp
      · exact ih tail g hc later
    · exact ih tail g hc marked


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
