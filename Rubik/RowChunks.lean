module

public import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic

/-! Split a row list into consecutive blocks with a given maximum length. -/

@[expose] public section

namespace Rubik.RowChunks

variable {A : Type*}

def takeBlocks (width : ℕ) : ℕ → List A → List (List A)
  | 0, _ => []
  | count + 1, rows => rows.take width :: takeBlocks width count (rows.drop width)

def chunks (width : ℕ) (rows : List A) : List (List A) :=
  takeBlocks width (rows.length / width + 1) rows

private theorem takeBlocks_flatten (width count : ℕ) (rows : List A) :
    (takeBlocks width count rows).flatten = rows.take (count * width) := by
  induction count generalizing rows with
  | zero => simp [takeBlocks]
  | succ count ih =>
    rw [takeBlocks, List.flatten_cons, ih, ← List.take_add, Nat.succ_mul, Nat.add_comm]

theorem chunks_flatten (width : ℕ) (hw : 0 < width) (rows : List A) :
    (chunks width rows).flatten = rows := by
  rw [chunks, takeBlocks_flatten, List.take_of_length_le]
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (rows.length / width) width]
  have hdiv := Nat.mod_add_div rows.length width
  have hm := Nat.mod_lt rows.length hw
  omega

private theorem takeBlocks_length (width count : ℕ) (rows : List A) :
    (takeBlocks width count rows).length = count := by
  induction count generalizing rows with
  | zero => rfl
  | succ count ih => simp [takeBlocks, ih]

theorem chunks_length (width : ℕ) (rows : List A) :
    (chunks width rows).length = rows.length / width + 1 :=
  takeBlocks_length _ _ _

private theorem takeBlocks_get (width count : ℕ) (rows : List A) (k : ℕ)
    (hk : k < (takeBlocks width count rows).length) :
    (takeBlocks width count rows)[k] = (rows.drop (k * width)).take width := by
  induction count generalizing rows k with
  | zero => simp [takeBlocks] at hk
  | succ count ih =>
    cases k with
    | zero => simp [takeBlocks]
    | succ k =>
      simp only [takeBlocks, List.getElem_cons_succ]
      rw [ih (rows.drop width) k, List.drop_drop, Nat.succ_mul]
      congr 2
      omega

theorem chunks_get (width : ℕ) (rows : List A) (k : ℕ) (hk : k < (chunks width rows).length) :
    (chunks width rows)[k] = (rows.drop (k * width)).take width :=
  takeBlocks_get width _ rows k hk

private theorem mem_takeBlocks (width count : ℕ) (rows block : List A)
    (hb : block ∈ takeBlocks width count rows) :
    block.Sublist rows ∧ block.length ≤ width := by
  induction count generalizing rows with
  | zero => simp [takeBlocks] at hb
  | succ count ih =>
    rcases List.mem_cons.mp hb with h | h
    · subst block
      exact ⟨List.take_sublist _ _, List.length_take_le _ _⟩
    · obtain ⟨hsub, hlen⟩ := ih _ h
      exact ⟨hsub.trans (List.drop_sublist _ _), hlen⟩

theorem mem_chunks (width : ℕ) (rows block : List A) (hb : block ∈ chunks width rows) :
    block.Sublist rows ∧ block.length ≤ width :=
  mem_takeBlocks _ _ _ _ hb

end Rubik.RowChunks
