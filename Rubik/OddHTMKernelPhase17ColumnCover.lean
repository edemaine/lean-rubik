module

public import Rubik.OddHTMKernelPhase17CoverChecked
public import Rubik.OddHTMKernelCosetSolutionWords
public import Rubik.OddHTMKernelRawCosetColumnCover
public import Rubik.OddHTMPhaseSolution
import Mathlib.Tactic

/-! Cover a seventeen-turn subgroup row by full outer-edge columns and saved word witnesses. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap KernelCover WordCertificate

def checkPhase17RepairWord (word : CosetSolutionWord) : Bool :=
  decide (word.length ≤ 17) && checkPhaseSolution word.length word.code word.position

theorem checkPhase17RepairWord_sound {word : CosetSolutionWord} {g : preservedPhase}
    (checked : checkPhase17RepairWord word = true) (position : rowCoords g = word.position) :
    CosetHit 1 17 g.val := by
  obtain ⟨bound, action⟩ := Bool.and_eq_true_iff.mp checked
  have solved := solvedBy_mono (checkPhaseSolution_sound action position) (of_decide_eq_true bound)
  exact ⟨g.property.2, by simpa only [one_mul] using solvedBy_inverse solved⟩

def checkPhase17ColumnHoles (corner : Fin 40320) (edges : List (Fin 40320))
    (known exceptional : List DensePhaseTwo) : Bool :=
  edges.all fun e => (List.finRange 12).all fun m =>
    known.contains (corner, e, m) || exceptional.contains (corner, e, m)

theorem phase17ColumnHoles_sound {corner : Fin 40320} {edges : List (Fin 40320)}
    {known exceptional : List DensePhaseTwo} {words : List CosetSolutionWord}
    (positions : known = words.map CosetSolutionWord.position)
    (wordsChecked : words.all checkPhase17RepairWord = true)
    (exceptionalChecked : ∀ q ∈ exceptional, q ∈ radius17Exceptions)
    (holesChecked : checkPhase17ColumnHoles corner edges known exceptional = true)
    (g : preservedPhase) (hc : (PairedPhaseTwo.coords g).1 = corner) (he : rawEdgeRank g ∈ edges)
    (missing : rowCoords g ∉ radius17Exceptions) : CosetHit 1 17 g.val := by
  let q := rowCoords g
  have row : q = (corner, rawEdgeRank g, q.2.2) :=
    Prod.ext hc (Prod.ext rfl rfl)
  have reached := List.all_eq_true.mp (List.all_eq_true.mp holesChecked _ he)
    q.2.2 (List.mem_finRange q.2.2)
  rw [← row] at reached
  rcases Bool.or_eq_true_iff.mp reached with repaired | excepted
  · have mem := List.contains_iff_mem.mp repaired
    rw [positions] at mem
    obtain ⟨word, hw, hwq⟩ := List.mem_map.mp mem
    exact checkPhase17RepairWord_sound (List.all_eq_true.mp wordsChecked word hw) hwq.symm
  · exact (missing (exceptionalChecked q (List.contains_iff_mem.mp excepted))).elim

structure Phase17ColumnRepair where
  corner : Fin 40320
  edges : List (Fin 40320)
  words : List CosetSolutionWord
  exceptions : List (Fin 40320 × Fin 40320 × UInt16)

def Phase17ColumnRepair.exceptionPositions (repair : Phase17ColumnRepair) : List DensePhaseTwo :=
  repair.exceptions.flatMap fun (c, e, mask) =>
    ((List.finRange 12).filter fun m => mask.toNat.testBit m.val).map fun m => (c, e, m)

def Phase17ColumnRepair.check (repair : Phase17ColumnRepair) : Bool :=
  repair.words.all checkPhase17RepairWord &&
    repair.exceptions.all radius17ExceptionRows.contains &&
    checkPhase17ColumnHoles repair.corner repair.edges
      (repair.words.map CosetSolutionWord.position) repair.exceptionPositions

theorem Phase17ColumnRepair.sound {repair : Phase17ColumnRepair}
    (checked : repair.check = true) (g : preservedPhase)
    (hc : (PairedPhaseTwo.coords g).1 = repair.corner) (he : rawEdgeRank g ∈ repair.edges)
    (missing : rowCoords g ∉ radius17Exceptions) : CosetHit 1 17 g.val := by
  obtain ⟨both, holes⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨words, exceptions⟩ := Bool.and_eq_true_iff.mp both
  apply phase17ColumnHoles_sound rfl words _ holes g hc he missing
  intro q hq
  obtain ⟨row, hr, hq⟩ := List.mem_flatMap.mp hq
  exact List.mem_flatMap.mpr
    ⟨row, List.contains_iff_mem.mp (List.all_eq_true.mp exceptions row hr), hq⟩

def phase17RepairEdges (repairs : List Phase17ColumnRepair) (corner : Fin 40320) :
    List (Fin 40320) :=
  ((repairs.find? fun repair => repair.corner == corner).map Phase17ColumnRepair.edges).getD []

theorem phase17RepairEdges_sound {repairs : List Phase17ColumnRepair}
    (checked : repairs.all Phase17ColumnRepair.check = true)
    (g : preservedPhase) {corner : Fin 40320} (hc : (PairedPhaseTwo.coords g).1 = corner)
    (he : rawEdgeRank g ∈ phase17RepairEdges repairs corner)
    (missing : rowCoords g ∉ radius17Exceptions) : CosetHit 1 17 g.val := by
  unfold phase17RepairEdges at he
  cases found : repairs.find? (fun repair => repair.corner == corner) with
  | none => simp [found] at he
  | some repair =>
    have same := beq_iff_eq.mp (List.find?_some
      (p := fun repair : Phase17ColumnRepair => repair.corner == corner) found)
    exact Phase17ColumnRepair.sound (List.all_eq_true.mp checked _ (List.mem_of_find?_eq_some found))
      g (hc.trans same.symm) (by simpa only [found, Option.map_some, Option.getD_some] using he) missing

theorem RemainingRowSound.of_rawColumns {corner : Fin 40320} {columns : Nat}
    {edges : List (Fin 40320)} (shared : RawColumnSound 17 corner columns)
    (repaired : ∀ g : preservedPhase, (PairedPhaseTwo.coords g).1 = corner →
      rawEdgeRank g ∈ edges → rowCoords g ∉ radius17Exceptions → CosetHit 1 17 g.val)
    (covered : columns ||| rawColumnHoleMask edges = rawFullColumns) :
    RemainingRowSound corner := by
  intro g hc missing
  let e := rawEdgeRank g
  have h := congrArg (fun n : Nat => n.testBit e.val) covered
  rw [Nat.testBit_or, rawFullColumns, Nat.testBit_two_pow_sub_one, decide_eq_true e.isLt] at h
  rcases Bool.or_eq_true_iff.mp h with sharedColumn | hole
  · exact shared g hc sharedColumn
  · exact repaired g hc ((rawColumnHoleMask_marked edges e).mp hole) missing

theorem phase17Ball_of_representative_rows
    (rows : ∀ i : Fin 1672, RemainingRowSound (phase17PathCorner phase17PathCodes i)) :
    Phase17BallSound := by
  intro g missing
  let c := (PairedPhaseTwo.coords g).1
  let b : Fin 80 := ⟨c.val / 504, by have := c.isLt; omega⟩
  let i : Fin 504 := ⟨c.val % 504, Nat.mod_lt _ (by decide)⟩
  have h : c = phase18BlockCorner b i := Fin.ext (by
    change c.val = 504 * (c.val / 504) + c.val % 504
    omega)
  obtain ⟨data, ok⟩ := phase17Blocks_checked b
  have orbit := checkOrbitCorner_sound (List.all_eq_true.mp ok i (List.mem_finRange i))
  have covered := RemainingRowSound.orbit (phase18BlockAxial data i) (phase18BlockInverse data i)
    (phase17Exceptions_closed_axial _) phase17Exceptions_closed_inv
    (orbit.symm ▸ rows (phase18BlockPath data i))
  exact covered g h missing

theorem phase17Ball_of_raw_columns {columns : Fin 40320 → Nat}
    {repairs : List Phase17ColumnRepair} {routes : Fin 1672 → Fin 16 × Bool × Fin 40320}
    (replay : ∀ c, RawColumnSound 17 c (columns c))
    (repaired : repairs.all Phase17ColumnRepair.check = true)
    (checked : ∀ i, checkOrbitCorner (routes i).1 (routes i).2.1
      (phase17PathCorner phase17PathCodes i) (routes i).2.2 = true)
    (cover : ∀ i, let c := (routes i).2.2
      columns c ||| rawColumnHoleMask (phase17RepairEdges repairs c) = rawFullColumns) :
    Phase17BallSound := by
  apply phase17Ball_of_representative_rows
  intro i
  have row : RemainingRowSound (routes i).2.2 :=
    RemainingRowSound.of_rawColumns (replay _)
      (fun g hc he => phase17RepairEdges_sound repaired g hc he) (cover i)
  exact RemainingRowSound.orbit (routes i).1 (routes i).2.1 (phase17Exceptions_closed_axial _)
    phase17Exceptions_closed_inv ((checkOrbitCorner_sound (checked i)).symm ▸ row)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
