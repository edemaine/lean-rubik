module

public import Rubik.OddHTMRoutedPhaseMoves
import Mathlib.Tactic

/-! Start the saved-row replay at the identity and certify the first layer. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

def firstPoints : Vector Coordinates 10 := #v[
  (20, 0, 1), (15840, 3, 6), (217, 230, 0), (672, 62, 0), (553, 326, 0),
  (7926, 11886, 0), (27360, 2526, 0), (22326, 16206, 0), (4368, 720, 4), (30480, 5040, 12)
]

def initialRow (c : Fin 40320) : Nat := if c = 0 then 1 else 0

private theorem identity_coords : PairedPhaseTwo.coords (1 : preservedPhase) = (0, 0, 0) := by
  decide +kernel

theorem initialRow_sound (c : Fin 40320) : RowSound 0 c (initialRow c) := by
  by_cases hc : c = 0
  · subst c
    simpa only [initialRow, identity_coords, ite_true, bitIndex, Fin.val_zero,
      Nat.mul_zero, Nat.zero_add, Nat.pow_zero] using RowSound.singleton
  · simpa only [initialRow, hc, ite_false] using RowSound.zero 0 c

private theorem firstPredecessor (i : Fin 10) :
    recordedMoves[i.val].pull.corner (firstPoints[i.val]).1 = 0 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem firstBits (i : Fin 10) :
    recordedMoves[i.val].pull.apply 1 = 2 ^ bitIndex (firstPoints[i.val]).2.1 (firstPoints[i.val]).2.2 := by
  fin_cases i <;> decide +kernel

private theorem firstPoint_sound (i : Fin 10) :
    RowSound 1 (firstPoints[i.val]).1 (2 ^ bitIndex (firstPoints[i.val]).2.1 (firstPoints[i.val]).2.2) := by
  have hs := initialRow_sound (recordedMoves[i.val].pull.corner (firstPoints[i.val]).1)
  rw [firstPredecessor i] at hs
  have he : RowSound 0 (recordedMoves[i.val].pull.corner (firstPoints[i.val]).1) 1 :=
    (firstPredecessor i).symm ▸ (show RowSound 0 0 1 from hs)
  simpa only [firstBits] using RowPull.sound (recordedPulls_valid i) he

def firstLayer (c : Fin 40320) : Nat :=
  (List.finRange 10).foldl (fun bits i =>
    let q := firstPoints[i.val]
    if q.1 = c then bits ||| 2 ^ bitIndex q.2.1 q.2.2 else bits) (initialRow c)

theorem firstLayer_sound (c : Fin 40320) : RowSound 1 c (firstLayer c) := by
  unfold firstLayer
  apply List.foldlRecOn (motive := RowSound 1 c)
  · exact (initialRow_sound c).mono (by decide)
  · intro row hr i _
    dsimp only
    split
    · rename_i he
      exact hr.or (he ▸ firstPoint_sound i)
    · exact hr

/-- One saved row and the moves needed to check it against the preceding layer. -/
structure RecordedRow where
  corner : Fin 40320
  bits : Nat
  moves : List (Fin 10)

def RecordedRow.sources (r : RecordedRow) (prior : Fin 40320 → Nat) : List (RowPull × Nat) :=
  r.moves.map fun i =>
    let pull := recordedMoves[i.val].pull
    (pull, prior (pull.corner r.corner))

def RecordedRow.check (r : RecordedRow) (prior : Fin 40320 → Nat) : Bool :=
  checkRow r.bits (prior r.corner) (r.sources prior)

theorem RecordedRow.sound {r : RecordedRow} {prior : Fin 40320 → Nat} {radius : Nat}
    (sound : ∀ c, RowSound radius c (prior c)) (checked : r.check prior = true) :
    RowSound (radius + 1) r.corner r.bits := by
  apply checkRow_sound (sound r.corner) _ checked
  intro source hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  exact ⟨recordedTurn i, recordedTurn_mem i, recordedPulls_valid i, sound _⟩

def savedLayer (rows : List RecordedRow) (c : Fin 40320) : Nat :=
  rows.foldl (fun bits row => if row.corner = c then bits ||| row.bits else bits) 0

theorem savedLayer_sound {radius : Nat} {rows : List RecordedRow}
    (h : ∀ r ∈ rows, RowSound radius r.corner r.bits) (c : Fin 40320) :
    RowSound radius c (savedLayer rows c) := by
  unfold savedLayer
  apply List.foldlRecOn (motive := RowSound radius c)
  · exact RowSound.zero _ _
  · intro bits hb row hr
    split
    · rename_i he
      exact hb.or (he ▸ h row hr)
    · exact hb

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
