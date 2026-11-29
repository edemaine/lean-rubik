module

public import Rubik.Slotnet59RowEncoding
import Mathlib.Tactic

/-! The 735,471 first-mask rows are stored in short chunks to keep each
kernel traversal within its recursion limit. Padding rows are ignored. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

def rowCount : Nat := 735471

def rowChunkSize : Nat := 1024

def rowChunks : Nat := 719

abbrev RowSet := Array (Array Nat)

/-- A missing chunk or row represents a row with no reachable positions. -/
def getRow (rows : RowSet) (i : Nat) : Nat :=
  (((rows[i / rowChunkSize]?).getD #[])[i % rowChunkSize]?).getD 0

def buildRows (row : Nat → Nat) : RowSet :=
  Array.ofFn fun j : Fin rowChunks =>
    Array.ofFn fun k : Fin rowChunkSize =>
      row (j.val * rowChunkSize + k.val)

theorem getRow_buildRows (row : Nat → Nat) (i : Nat) (hi : i < rowCount) :
    getRow (buildRows row) i = row i := by
  have hj : i / rowChunkSize < rowChunks := by
    unfold rowChunkSize rowChunks rowCount at *
    omega
  have hk := Nat.mod_lt i (by decide : 0 < rowChunkSize)
  simp only [getRow, buildRows, Array.getElem?_ofFn, hj, hk, dite_eq_left, Option.getD_some]
  rw [Nat.mul_comm, Nat.div_add_mod]

def emptyRows : RowSet := Array.replicate rowChunks (Array.replicate rowChunkSize 0)

theorem getRow_emptyRows (i : Nat) (hi : i < rowCount) : getRow emptyRows i = 0 := by
  have hj : i / rowChunkSize < rowChunks := by
    unfold rowChunkSize rowChunks rowCount at *
    omega
  have hk := Nat.mod_lt i (by decide : 0 < rowChunkSize)
  simp [getRow, emptyRows, hj, hk]

/-- Add bits to one row. Out-of-bounds indices contribute no new bits. -/
def orRow (rows : RowSet) (i bits : Nat) : RowSet :=
  let j := i / rowChunkSize
  let k := i % rowChunkSize
  let chunk := (rows[j]?).getD #[]
  rows.setIfInBounds j (chunk.setIfInBounds k (getRow rows i ||| bits))

theorem orRow_sound (rows : RowSet) (i bits j k : Nat)
    (reach : (getRow (orRow rows i bits) j).testBit k = true) :
    (getRow rows j).testBit k = true ∨ i = j ∧ bits.testBit k = true := by
  unfold getRow orRow at reach
  dsimp only at reach
  rw [Array.getElem?_setIfInBounds] at reach
  by_cases hchunk : i / rowChunkSize = j / rowChunkSize
  · rw [ite_eq_left hchunk, hchunk] at reach
    split at reach
    · simp only [Option.getD_some, Array.getElem?_setIfInBounds] at reach
      by_cases hlocal : i % rowChunkSize = j % rowChunkSize
      · have he : i = j := by
          calc
            i = rowChunkSize * (i / rowChunkSize) + i % rowChunkSize :=
              (Nat.div_add_mod _ _).symm
            _ = rowChunkSize * (j / rowChunkSize) + j % rowChunkSize := by rw [hchunk, hlocal]
            _ = j := Nat.div_add_mod _ _
        rw [ite_eq_left hlocal, he] at reach
        split at reach
        · simp only [Option.getD_some, Nat.testBit_or, Bool.or_eq_true] at reach
          exact reach.elim Or.inl (fun h => Or.inr ⟨he, h⟩)
        · simp at reach
      · rw [ite_eq_right hlocal] at reach
        exact Or.inl reach
    · simp at reach
  · rw [ite_eq_right hchunk] at reach
    exact Or.inl reach

end Rubik.Cube.Slotnet59
