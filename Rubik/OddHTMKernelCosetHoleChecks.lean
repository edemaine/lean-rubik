module

public import Rubik.OddHTMKernelRawCosetColumnCover
public import Rubik.OddHTMKernelCosetRows
import Mathlib.Tactic

/-! Check a saved row at individual holes in a full-column cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo CosetBitmap

structure CosetColumnHole (n : Nat) where
  edge : Fin 40320
  sources : Vector (Option (Fin n)) 12

def checkCosetColumnHoleAt {n : Nat} (points : Nat) (marks : Fin n → DensePhaseTwo → Bool)
    (corner : Fin 40320) (hole : CosetColumnHole n) (lane : Fin 12) : Bool :=
  let point := (corner, hole.edge, lane)
  let q := pairedOfLegacy point
  points.testBit (bitIndex q.2.1 q.2.2) ||
    (hole.sources[lane.val]).any fun i => marks i point

def checkCosetColumnHoles {n : Nat} (points : Nat) (marks : Fin n → DensePhaseTwo → Bool)
    (corner : Fin 40320) (holes : List (CosetColumnHole n)) : Bool :=
  holes.all fun hole => (List.finRange 12).all (checkCosetColumnHoleAt points marks corner hole)

theorem RawCosetColumnSound.with_checked_holes {n budget columns points : Nat} {base : PositionPerm}
    {corner : Fin 40320} {marks : Fin n → DensePhaseTwo → Bool} {holes : List (CosetColumnHole n)}
    (shared : RawCosetColumnSound base budget corner columns)
    (initial : CosetRowSound base budget corner points)
    (valid : ∀ i (g : preservedPhase), (PairedPhaseTwo.coords g).1 = corner →
      marks i (rowCoords g) = true → CosetHit base budget (g⁻¹).val)
    (complete : columns ||| rawColumnHoleMask (holes.map CosetColumnHole.edge) = rawFullColumns)
    (checked : checkCosetColumnHoles points marks corner holes = true) :
    CosetRowSound base budget corner physicalBits := by
  intro g hc _
  let edge := rawEdgeRank g
  have covered := congrArg (fun bits : Nat => bits.testBit edge.val) complete
  rw [Nat.testBit_or, rawFullColumns, Nat.testBit_two_pow_sub_one, decide_eq_true edge.isLt] at covered
  rcases Bool.or_eq_true_iff.mp covered with byColumn | byHole
  · exact shared g hc byColumn
  obtain ⟨hole, member, atEdge⟩ := List.mem_map.mp ((rawColumnHoleMask_marked _ edge).mp byHole)
  let lane := (rowCoords g).2.2
  have checkedLane := List.all_eq_true.mp (List.all_eq_true.mp checked hole member) lane (List.mem_finRange lane)
  have coordinate : (corner, hole.edge, lane) = rowCoords g :=
    Prod.ext hc.symm (Prod.ext atEdge rfl)
  dsimp only [checkCosetColumnHoleAt] at checkedLane
  rw [coordinate, pairedOfLegacy_rowCoords] at checkedLane
  rcases Bool.or_eq_true_iff.mp checkedLane with byPoint | bySource
  · exact initial g hc byPoint
  cases chosen : hole.sources[lane.val] with
  | none =>
    rw [chosen] at bySource
    cases bySource
  | some i =>
    rw [chosen] at bySource
    exact valid i g hc bySource


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
