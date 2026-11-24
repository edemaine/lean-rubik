module

public import Rubik.OddHTMPhaseTwoBound
public import Rubik.OddHTMRowInsert
public meta import Rubik.OddHTMPhaseTwoBound
public meta import Rubik.OddHTMRowInsert
public meta import Rubik.OddHTMRowParallel
public meta import Rubik.OddHTMRowBitmap
public meta import RubikKernel.RowBitmap
public meta import RubikKernel.RowParallel
import Mathlib.Tactic

/-! A phase-two bitmap can certify a radius bound outside a supplied
list of coordinates. Accepting extra exceptions is sound. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

def fillExceptions (bytes : ByteArray) (exceptions : List DensePhaseTwo) : ByteArray :=
  exceptions.foldl (fun acc q => insert acc (rowBitIndex q)) bytes

theorem marked_fillExceptions_of_not_mem (bytes : ByteArray) (exceptions : List DensePhaseTwo)
    {q : DensePhaseTwo} (hq : q ∉ exceptions) :
    rowMarked (fillExceptions bytes exceptions) q = rowMarked bytes q := by
  induction exceptions generalizing bytes with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons, not_or] at hq
    change rowMarked (fillExceptions (insert bytes (rowBitIndex a)) rest) q = _
    rw [ih _ hq.2, rowMarked_eq_marked, marked_insert, rowMarked_eq_marked bytes q]
    have hne : rowBitIndex a ≠ rowBitIndex q :=
      fun h => hq.1 (rowBitIndex_injective h).symm
    simp only [hne, false_and, decide_false, Bool.or_false]

def checkPhaseTwoExcept (radius : Nat) (exceptions : List DensePhaseTwo) : Bool :=
  let seed := rowSingleton (rowCoords (1 : preservedPhase))
  let covered := parallelRowPasses phaseTwoRowPulls seed radius
  fullRows (fillExceptions covered exceptions)

theorem checkPhaseTwoExcept_sound {radius : Nat} {exceptions : List DensePhaseTwo}
    (h : checkPhaseTwoExcept radius exceptions = true) (g : preservedPhase)
    (hg : rowCoords g ∉ exceptions) : CosetHit 1 radius g.val := by
  have hhit : CosetHit 1 0 (1 : preservedPhase).val := by
    refine cosetHit_iff.mpr ⟨(1 : preservedPhase).property.2, [], by simp, ?_⟩
    simp
  let seed := rowSingleton (rowCoords (1 : preservedPhase))
  let covered := parallelRowPasses phaseTwoRowPulls seed radius
  have hs : RowSound 1 (0 + radius) covered :=
    parallelRowPasses_sound (rowSingleton_sound 1 0 (1 : preservedPhase) hhit) radius
  rw [Nat.zero_add] at hs
  apply hs g
  rw [← marked_fillExceptions_of_not_mem covered exceptions hg]
  let q := rowCoords g
  change fullRows (fillExceptions covered exceptions) = true at h
  change (readRow (fillExceptions covered exceptions) (rowIndex q.1.val q.2.1.val)).toNat.testBit q.2.2.val = true
  rw [readRow_fullRows h (rowIndex_lt _ _), show (4095 : UInt16).toNat = 2 ^ 12 - 1 by decide,
    Nat.testBit_two_pow_sub_one]
  exact decide_eq_true q.2.2.isLt

end Rubik.Cube.Odd.HTM.CosetBitmap
