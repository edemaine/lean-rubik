module

public import Rubik.OddHTMKernelCosetLanes
import Mathlib.Tactic

/-! Reuse a translated edge column whenever every middle-edge lane contains it. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

def packColumnBits (bits : Nat) : Nat :=
  packSavedLanes (Vector.replicate 24 bits)

private theorem packColumnBits_testBit (bits : Nat) (e : Fin 20160) (m : Fin 24) :
    (packColumnBits bits).testBit (bitIndex e m) = bits.testBit e.val := by
  have h := congrArg (fun n : Nat => n.testBit e.val)
    (laneAt_packSavedLanes (Vector.replicate 24 bits) m)
  simpa only [packColumnBits, laneAt, savedLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    decide_eq_true e.isLt, Bool.true_and, Vector.getElem_replicate, bitIndex] using h

def checkColumnSubset (bits : Nat) (lanes : SavedLanes) : Bool :=
  let marked := bits % 2 ^ 20160
  (List.finRange 24).all fun m => (marked &&& savedLane lanes m) == marked

theorem RowSound.column_subset {radius : Nat} {corner : Fin 40320} {lanes : SavedLanes} {bits : Nat}
    (row : RowSound radius corner (packSavedLanes lanes)) (checked : checkColumnSubset bits lanes = true) :
    RowSound radius corner (packColumnBits bits) := by
  intro g hc marked
  let q := PairedPhaseTwo.coords g
  change (packColumnBits bits).testBit (bitIndex q.2.1 q.2.2) = true at marked
  rw [packColumnBits_testBit] at marked
  have mask := List.all_eq_true.mp checked q.2.2 (List.mem_finRange q.2.2)
  have equality : (bits % 2 ^ 20160 &&& savedLane lanes q.2.2) = bits % 2 ^ 20160 :=
    beq_iff_eq.mp mask
  have bit := congrArg (fun n : Nat => n.testBit q.2.1.val) equality
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, decide_eq_true q.2.1.isLt,
    Bool.true_and, marked] at bit
  apply row g hc
  change (packSavedLanes lanes).testBit (bitIndex q.2.1 q.2.2) = true
  rw [← show (laneAt (packSavedLanes lanes) q.2.2).testBit q.2.1.val =
      (packSavedLanes lanes).testBit (bitIndex q.2.1 q.2.2) by
    simp only [laneAt, bitIndex, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      decide_eq_true q.2.1.isLt, Bool.true_and]]
  rwa [laneAt_packSavedLanes]

def RowPull.moveColumns (pull : RowPull) (bits : Nat) : Nat :=
  let lane := bits % 2 ^ 20160
  if lane = 0 then 0 else applyLaneRoute pull.edge lane % 2 ^ 20160

private theorem RowPull.apply_column_testBit {a : preservedPhase} {pull : RowPull} (valid : pull.Valid a)
    (bits : Nat) (e : Fin 20160) (m : Fin 24) :
    (pull.apply (packColumnBits bits)).testBit (bitIndex e m) =
      (pull.moveColumns bits).testBit e.val := by
  rw [← pull.applyByLane_eq valid]
  unfold RowPull.applyByLane bitIndex
  rw [packRows_testBit _ _ _ _ e.isLt]
  have hm : m.val < ((List.finRange 24).map (pull.moveLane (packColumnBits bits))).length := by simp
  rw [List.getElem?_eq_getElem hm, Option.getD_some, List.getElem_map, List.getElem_finRange]
  simp only [RowPull.moveLane, RowPull.moveColumns, packColumnBits, laneAt_packSavedLanes,
    savedLane, Vector.getElem_replicate]

def columnUnion : List (RowPull × Nat) → Nat
  | [] => 0
  | source :: rest => source.1.moveColumns source.2 ||| columnUnion rest

private theorem columnUnion_testBit (edge : Nat) (sources : List (RowPull × Nat)) :
    (columnUnion sources).testBit edge = true ↔
      ∃ s ∈ sources, (s.1.moveColumns s.2).testBit edge = true := by
  induction sources with
  | nil => simp [columnUnion]
  | cons source rest ih =>
    rw [columnUnion, Nat.testBit_or, Bool.or_eq_true, ih]
    simp only [List.mem_cons]
    aesop

theorem CosetRowSound.of_translated_columns {base : PositionPerm} {budget : Nat} {corner : Fin 40320}
    {sources : List (RowPull × Nat)}
    (valid : ∀ s ∈ sources, TranslatedRowSound base budget corner (s.1, packColumnBits s.2)) :
    CosetRowSound base budget corner (packColumnBits (columnUnion sources)) := by
  intro g hc marked
  let q := PairedPhaseTwo.coords g
  change (packColumnBits (columnUnion sources)).testBit (bitIndex q.2.1 q.2.2) = true at marked
  rw [packColumnBits_testBit, columnUnion_testBit] at marked
  obtain ⟨s, used, hit⟩ := marked
  obtain ⟨_, _, _, entry, route, row, fits⟩ := valid s used
  apply ((row.translated entry route).mono fits) g hc
  change (s.1.apply (packColumnBits s.2)).testBit (bitIndex q.2.1 q.2.2) = true
  rwa [RowPull.apply_column_testBit route]

theorem CosetRowSound.columns_and_remainder {base : PositionPerm} {budget bits : Nat} {c : Fin 40320}
    (columns : CosetRowSound base budget c (packColumnBits bits))
    (remaining : CosetRowSound base budget c (physicalBits ^^^ packColumnBits bits)) :
    CosetRowSound base budget c physicalBits := by
  intro g hc marked
  let q := PairedPhaseTwo.coords g
  by_cases covered : (packColumnBits bits).testBit (bitIndex q.2.1 q.2.2) = true
  · exact columns g hc covered
  · apply remaining g hc
    change (physicalBits ^^^ packColumnBits bits).testBit (bitIndex q.2.1 q.2.2) = true
    rw [Nat.testBit_xor, physicalBits_marked, Bool.eq_false_iff.mpr covered]
    rfl

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
