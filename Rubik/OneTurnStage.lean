module

public import Rubik.Physical61Data
public import Rubik.BatchCertificate
import Mathlib.Tactic

/-! The two physical options of a one-column-turn stage. -/

@[expose] public section

namespace Rubik.Cube

structure OneTurnStage where
  column : Move 2
  baseline : List (Move 2)
  switch : List (Move 2)
  cyclesOff : List (List (Fin 24))
  cyclesOn : List (List (Fin 24))

namespace OneTurnStage

/-- Successive transpositions with the first point realize a cycle in execution order. -/
def cycleSwaps : List (Fin 24) → List (Fin 24 × Fin 24)
  | [] => []
  | first :: rest => rest.map fun point => (first, point)

def wirePerm (t : OneTurnStage) (selected : Bool) : Equiv.Perm (Fin 24) :=
  Network.wirePermutation ((if selected then t.cyclesOn else t.cyclesOff).flatMap cycleSwaps)

def rowState (t : OneTurnStage) (selected : Bool) : List (Move 2) :=
  if selected then t.baseline ++ t.switch else t.baseline

def word (t : OneTurnStage) (selected : Bool) : List (Move 2) :=
  let state := t.rowState selected
  state ++ [t.column] ++ undo inverse state

/-- Compare both options with the appendix. Its Speffz order places the
column depth first and the row depth second. -/
def checkSelected (t : OneTurnStage) : Bool :=
  [false, true].all fun selected =>
    let action := eval permutation (batchWord [1] [2] (t.word selected))
    (List.finRange 24).all fun i =>
      (action (speffz (m := 2) 2 1 i)).val ==
        (speffz (m := 2) 2 1 (t.wirePerm selected i)).val

theorem reference_action (t : OneTurnStage) (h : t.checkSelected = true)
    (selected : Bool) (i : Fin 24) :
    eval permutation (batchWord [1] [2] (t.word selected)) (speffz 2 1 i) =
      speffz (m := 2) 2 1 (t.wirePerm selected i) := by
  have hselected : selected ∈ [false, true] := by cases selected <;> simp
  exact Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h selected hselected) i (List.mem_finRange i)))

private theorem mapSpeffz_columnRow {m : ℕ} (d e : Fin (m + 1)) (i : Fin 24) :
    mapSticker (instantiateDepth d e) rfl (speffz (m := 2) 2 1 i) = speffz e d i := by
  fin_cases i <;> rfl

/-- The finite check also certifies an isolated row and column at arbitrary distinct depths. -/
theorem selected_action {m : ℕ} (t : OneTurnStage) (h : t.checkSelected = true)
    {d e : Fin (m + 1)} (hd : d ≠ 0) (he : e ≠ 0) (hne : d ≠ e)
    (selected : Bool) (i : Fin 24) :
    eval permutation (batchWord [d] [e] (t.word selected)) (speffz e d i) =
      speffz e d (t.wirePerm selected i) := by
  have hrow : restrictDepths d e [d] = [1] := by
    simp [restrictDepths, instantiateDepth, hne.symm]
  have hcol : restrictDepths d e [e] = [2] := by
    simp [restrictDepths, instantiateDepth, hne]
  have hrel := mapSticker_batchWord hd he hne [d] [e]
    (by simp) (by simp) (by simpa using hd.symm) (by simpa using he.symm)
    (t.word selected) (speffz 2 1 i)
  rw [hrow, hcol, t.reference_action h, mapSpeffz_columnRow, mapSpeffz_columnRow] at hrel
  exact hrel.symm

end OneTurnStage

end Rubik.Cube
