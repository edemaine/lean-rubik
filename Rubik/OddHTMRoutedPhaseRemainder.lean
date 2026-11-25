module

public import Rubik.OddHTMRoutedPhaseComplete
import Mathlib.Tactic

/-! Specify the exact rows still needed for the phase-two bound. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def remainingRow (corner : Fin 40320) : Nat :=
  physicalBits &&& (physicalBits ^^^ exceptionBits corner)

theorem checkCompleteRow_remaining (corner : Fin 40320) :
    checkCompleteRow corner (remainingRow corner) = true := by
  unfold checkCompleteRow remainingRow
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases physicalBits.testBit i <;> cases (exceptionBits corner).testBit i <;> rfl

theorem RowSound.remaining {radius : Nat} {corner : Fin 40320}
    (row : RowSound radius corner physicalBits) : RowSound radius corner (remainingRow corner) := by
  intro g hc _
  exact row g hc (physicalBits_marked (PairedPhaseTwo.coords g).2.1 (PairedPhaseTwo.coords g).2.2)

theorem phaseTwo_solvedBy_eighteen_of_remainder
    (rows : ∀ c, RowSound 17 c (remainingRow c)) (g : preservedPhase) : SolvedBy 18 g.val :=
  phaseTwo_solvedBy_eighteen_of_rows remainingRow rows checkCompleteRow_remaining g

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
