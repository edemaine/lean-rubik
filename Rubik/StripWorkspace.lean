module

public import Rubik.StripEmission
public import Rubik.SortedCenterPlan
import Mathlib.Tactic

/-! The interface between the sorted record buffer and the physical move word. -/

@[expose] public section

namespace Rubik.Cube

open Cslib.WordRAM

def readStripRecords (base n : ℕ) (mem : ℕ → ℕ) : List ℕ :=
  List.ofFn fun i : Fin n => mem (base + i.val)

theorem readStripRecords_eq {base : ℕ} {records : List ℕ} {mem : ℕ → ℕ}
    (h : Block.HoldsList base records mem) :
    readStripRecords base records.length mem = records := by
  apply List.ext_getElem
  · simp [readStripRecords]
  · intro i hl hr
    simpa [readStripRecords] using h.get i hr

def stripMovesFromMemory {m h : ℕ} (stage : RectangleStage (centerGrid m faceIndex))
    (rows : Fin h ↪ Fin m) (base : ℕ) (mem : ℕ → ℕ) : List (Move m) :=
  StripEmission.emit stage rows (readStripRecords base m mem)

/-- A certified sorted record buffer supplies exactly the requested rectangle
action and the strip's move budget, without needing to re-evaluate the masks. -/
theorem stripMovesFromMemory_spec {m h : ℕ} (stage : RectangleStage (centerGrid m faceIndex))
    (rows : Fin h ↪ Fin m) (hit : Fin h → Fin m → Bool)
    (base : ℕ) (mem : ℕ → ℕ) (records : List ℕ)
    (hm : Block.HoldsList base records mem)
    (hp : records.Perm (stripRecords hit)) (hs : records.Pairwise (· ≤ ·)) :
    (stripMovesFromMemory stage rows base mem).length ≤
        (stage.fixed + stage.rowCost * h) * 2 ^ h + stage.columnCost * m ∧
    ∀ (q : State m) (i j : Fin m),
      (centerGrid m faceIndex).cell (execute (stripMovesFromMemory stage rows base mem) q) i j =
        if ∃ a, rows a = i ∧ hit a j = true then
          stage.action ((centerGrid m faceIndex).cell q i j)
        else (centerGrid m faceIndex).cell q i j := by
  have hlen : records.length = m := by simpa [stripRecords] using hp.length_eq
  have hread := readStripRecords_eq hm
  rw [hlen] at hread
  simp only [stripMovesFromMemory, hread]
  exact ⟨StripEmission.emit_sorted_length_le stage rows hit records hp hs,
    fun q i j => StripEmission.execute_emit stage rows hit records hp q i j⟩

namespace Permnet61StripRAM

/-- The writable mask and sorting buffers use at most this many words for
any strip whose height is bounded by the binary logarithm of the grid side. -/
theorem workspace_le (l : Layout) (h : l.rows ≤ Nat.log2 (l.cols + 1)) :
    l.workspace ≤ l.cols * (Nat.log2 (l.cols + 1) + 2) := by
  unfold Layout.workspace Layout.count
  rw [Nat.mul_add, Nat.mul_comm l.cols (Nat.log2 _), Nat.mul_comm l.cols 2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right l.cols h) _

/-- Route and sort all 61 stages within a fixed multiple of the number of
center orbits, using the same buffers for each stage. -/
theorem allStagesCost_le (l : Layout) (hw : 0 < l.rows) (hwm : l.rows ≤ l.cols)
    (hlog : Nat.log 2 (l.cols + 1) + 1 ≤ 4 * l.rows)
    (hbits : l.keyBits = stripWordWidth l.cols l.rows) :
    61 * ((l.cols / l.rows + 1) * l.cost) ≤ 90646 * l.cols ^ 2 := by
  have hh := Nat.mul_le_mul_left 61 (stageCost_le l hw hwm hlog hbits)
  simpa only [← Nat.mul_assoc] using hh

end Permnet61StripRAM

end Rubik.Cube
