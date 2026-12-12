module

public import Rubik.Slotnet61LookaheadGridRAM
public import Rubik.Slotnet61GridSetup
public import Rubik.Slotnet61GridIncidenceScan
import Mathlib.Tactic

/-! Instantiate the geometry routines with the fixed lookahead parameters. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Geometry

open Cslib.WordRAM

/-- A constant table of width multipliers. The dimension-dependent
widths are products of these entries and the computed width unit. -/
def widthTable : List (ℕ × ℕ) :=
  (List.finRange 61).map fun i => (i.val, (defaultParameters i).width)

def maxWidthFactor : ℕ := rowsPerBit * defaultBits

theorem widthTable_bounds :
    ∀ e ∈ widthTable, e.1 ≤ maxWidthFactor ∧ 0 < e.2 ∧ e.2 ≤ maxWidthFactor := by
  have h : ∀ i : Fin 61, i.val ≤ maxWidthFactor ∧
      0 < (defaultParameters i).width ∧ (defaultParameters i).width ≤ maxWidthFactor := by decide
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact h i

theorem widthTable_spec (u : ℕ) (i : Fin 61) :
    GridShape.widthFactorOf i.val widthTable * u = (GridRAM.parameters u).width i := by
  have h : ∀ j : Fin 61, GridShape.widthFactorOf j.val widthTable = (defaultParameters j).width := by
    decide
  rw [h]
  rfl

def gridSetup : Code .standard 64 := GridSetup.codeFor widthTable

theorem gridSetup_time : GridSetup.timeCoeff widthTable = 73361 := by decide

/-- The incidence scan tests membership in the sparse stage list with
a single bit of this fixed word. -/
def selectionMask : ℕ := (selectionStages.map fun i => 2 ^ i.val).sum

theorem selectionMask_spec (i : Fin 61) :
    i ∈ selectionStages ↔ selectionMask.testBit i.val = true := by
  have h : ∀ j : Fin 61,
      (decide ((defaultParameters j).limit < (defaultParameters j).width)) =
        selectionMask.testBit j.val := by decide
  rw [mem_selectionStages]
  change (defaultParameters i).limit < (defaultParameters i).width ↔ _
  rw [← h, decide_eq_true_eq]

theorem selectionMask_lt : selectionMask < 2 ^ 61 := by decide

theorem selectionStages_filter :
    ((List.finRange 61).filter fun i => decide (i ∈ selectionStages)) = selectionStages := by decide

def scan : Code .standard 24 := GridIncidenceScan.codeFor selectionMask

theorem scan_exec {w base out : ℕ} (l : GridStep.Layout) (hd : l.active ≤ l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth) (j : Fin l.side) (x : Data 24) (hw : 61 ≤ w) :
    let cfg := GridRAM.parameters l.unit
    let jobs := GridJobs.jobsFor hd cfg.width l.superWidth
    GridIncidenceScan.Registers x l j base jobs.length →
    x.regs GridIncidenceScan.index = 0 → x.regs GridIncidenceScan.dest = out →
    Fits w (l.side + l.superWidth) →
    base + jobs.length * GridIncidenceFields.stride ≤ out → Fits w (out + 488 * l.side) →
    (∀ k : Fin jobs.length, Block.HoldsList (base + k.val * GridIncidenceFields.stride)
      ((GridHeaders.fieldsFor cfg l (jobs.get k)).map Prod.snd) x.mem) →
    let ws := GridIncidenceScan.recordsFor selectionStages hd cfg.width l.superWidth j
    ∃ y, ExecWithin w scan x y (23792 * (l.side + 1)) ∧
      y.regs GridIncidenceScan.dest = out + ws.length ∧ Block.HoldsList out ws y.mem ∧
      ∀ a, a < out ∨ out + ws.length ≤ a → y.mem a = x.mem a :=
  GridIncidenceScan.execFor (GridRAM.parameters l.unit) selectionStages selectionMask_spec
    (selectionMask_lt.trans_le (Nat.pow_le_pow_right (by decide) hw)) selectionStages_filter l hd
    (fun i => width_positive i hu) hW j x

end Rubik.Cube.Slotnet61.Lookahead.Geometry
