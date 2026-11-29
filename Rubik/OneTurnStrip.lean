module

public import Rubik.Word
public import Rubik.Asymptotics
import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! Compile the closed row walk of a one-column-turn strip. The recursion
visits both settings of each row, undoing its switch when it returns. -/

@[expose] public section

namespace Rubik.OneTurnStrip

variable {R C M G : Type*}

/-- Dispatch each column in the subtree matching its choices on the rows. -/
def columnWord (inv : M → M) (switch : R → List M) (turn : C → M)
    (choice : C → R → Bool) : List R → List C → List M
  | [], cols => cols.map turn
  | row :: rows, cols =>
    columnWord inv switch turn choice rows (cols.filter fun col => !choice col row) ++
      switch row ++
      columnWord inv switch turn choice rows (cols.filter fun col => choice col row) ++
      undo inv (switch row)

/-- Apply the baseline row states before walking and reset them at the end. -/
def stripWord (inv : M → M) (setup : List M) (switch : R → List M)
    (turn : C → M) (choice : C → R → Bool) (rows : List R) (cols : List C) : List M :=
  setup ++ columnWord inv switch turn choice rows cols ++ undo inv setup

/-- Switches on the path to the visit for this column. -/
def selectedSwitches (switch : R → List M) (choice : C → R → Bool) (col : C)
    (rows : List R) : List M :=
  rows.flatMap fun row => if choice col row then switch row else []

/-- Exactly one column letter per column, plus the cost of the closed row walk. -/
theorem columnWord_length_add_le (inv : M → M) (switch : R → List M)
    (turn : C → M) (choice : C → R → Bool) (rows : List R) (cols : List C)
    (K : ℕ) (hK : ∀ row ∈ rows, (switch row).length ≤ K) :
    (columnWord inv switch turn choice rows cols).length + 2 * K ≤
      cols.length + (2 * K) * 2 ^ rows.length := by
  induction rows generalizing cols with
  | nil => simp [columnWord]
  | cons row rows ih =>
    have htail (r : R) (hr : r ∈ rows) := hK r (List.mem_cons_of_mem _ hr)
    have hzero := ih (cols.filter fun c => !choice c row) htail
    have hone := ih (cols.filter fun c => choice c row) htail
    have hrow := hK row List.mem_cons_self
    have hcols := List.length_eq_length_filter_add (l := cols) (fun c => choice c row)
    simp only [columnWord, List.length_append, List.length_cons, undo_length,
      pow_succ, Nat.mul_two, Nat.mul_add]
    omega

theorem stripWord_length_le (inv : M → M) (setup : List M) (switch : R → List M)
    (turn : C → M) (choice : C → R → Bool) (rows : List R) (cols : List C)
    (K : ℕ) (hK : ∀ row ∈ rows, (switch row).length ≤ K) :
    (stripWord inv setup switch turn choice rows cols).length ≤
      cols.length + 2 * setup.length + (2 * K) * 2 ^ rows.length := by
  have h := columnWord_length_add_le inv switch turn choice rows cols K hK
  simp only [stripWord, List.length_append, undo_length]
  omega

private theorem eval_columns [Group G] [DecidableEq C] (move : M → G) (turn : C → M)
    (col : C) (cols : List C) (hn : cols.Nodup)
    (hother : ∀ c ∈ cols, c ≠ col → move (turn c) = 1) :
    eval move (cols.map turn) = if col ∈ cols then move (turn col) else 1 := by
  induction cols with
  | nil => simp
  | cons c cols ih =>
    have ht := ih (List.nodup_cons.mp hn).2
      (fun c hc => hother c (List.mem_cons_of_mem _ hc))
    by_cases hc : c = col
    · subst c
      have hm := (List.nodup_cons.mp hn).1
      simp [eval_cons, ht, hm]
    · simp [eval_cons, ht, hother c List.mem_cons_self hc, Ne.symm hc]

/-- In a projection where only this column acts, it sees exactly its chosen
row switches, followed by their inverse after the column turn. -/
theorem eval_columnWord [Group G] [DecidableEq C] (move : M → G) (inv : M → M)
    (hinv : ∀ m, move (inv m) = (move m)⁻¹) (switch : R → List M)
    (turn : C → M) (choice : C → R → Bool) (col : C) (rows : List R) (cols : List C)
    (hn : cols.Nodup) (hother : ∀ c ∈ cols, c ≠ col → move (turn c) = 1) :
    eval move (columnWord inv switch turn choice rows cols) =
      if col ∈ cols then
        (eval move (selectedSwitches switch choice col rows))⁻¹ * move (turn col) *
          eval move (selectedSwitches switch choice col rows)
      else 1 := by
  induction rows generalizing cols with
  | nil => simpa [columnWord, selectedSwitches] using eval_columns move turn col cols hn hother
  | cons row rows ih =>
    rw [columnWord]
    simp only [eval_append, eval_undo _ _ hinv]
    rw [ih _ (hn.filter _) (fun c hc => hother c (List.mem_of_mem_filter hc)),
      ih _ (hn.filter _) (fun c hc => hother c (List.mem_of_mem_filter hc))]
    by_cases hmem : col ∈ cols <;> cases hc : choice col row <;>
      simp [List.mem_filter, hmem, hc, selectedSwitches, mul_assoc]

theorem eval_stripWord [Group G] [DecidableEq C] (move : M → G) (inv : M → M)
    (hinv : ∀ m, move (inv m) = (move m)⁻¹) (setup : List M) (switch : R → List M)
    (turn : C → M) (choice : C → R → Bool) (col : C) (rows : List R) (cols : List C)
    (hn : cols.Nodup) (hother : ∀ c ∈ cols, c ≠ col → move (turn c) = 1) :
    eval move (stripWord inv setup switch turn choice rows cols) =
      if col ∈ cols then
        let state := eval move (setup ++ selectedSwitches switch choice col rows)
        state⁻¹ * move (turn col) * state
      else 1 := by
  simp only [stripWord, eval_append, eval_undo _ _ hinv, eval_columnWord move inv hinv
    switch turn choice col rows cols hn hother]
  split <;> group

end Rubik.OneTurnStrip
