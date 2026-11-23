module

public import Rubik.Grid
import Mathlib.Tactic

/-! Simultaneous execution of a universal sequence (Lemma 5). -/

@[expose] public section

namespace Rubik.RectangleStage

variable {m : ℕ} {M Q C : Type*} {grid : Grid M Q C (Fin m) (Fin m)}

/-- Execute the selected stages on one orbit. The mask is indexed by stage number. -/
def executeSelected : List (RectangleStage grid) → (ℕ → Bool) → C → C
  | [], _, q => q
  | stage :: stages, select, q =>
    executeSelected stages (fun t => select (t + 1)) (if select 0 then stage.action q else q)

/-- Apply a mask for each orbit, handling each stage in turn on the whole grid. -/
noncomputable def plan (w : ℕ) :
    List (RectangleStage grid) → (ℕ → Fin m → Fin m → Bool) → List M
  | [], _ => []
  | stage :: stages, masks =>
    stage.stageWord (masks 0) w ++ plan w stages (fun t => masks (t + 1))

theorem execute_plan (stages : List (RectangleStage grid)) (w : ℕ)
    (masks : ℕ → Fin m → Fin m → Bool) (q : Q) (i j : Fin m) :
    grid.cell (grid.execute (plan w stages masks) q) i j =
      executeSelected stages (fun t => masks t i j) (grid.cell q i j) := by
  induction stages generalizing masks q with
  | nil => simp [plan, grid.execute_nil, executeSelected]
  | cons stage stages ih =>
    simp only [plan, grid.execute_append, ih, execute_stageWord, executeSelected]

theorem plan_length_le (stages : List (RectangleStage grid)) (w : ℕ) (hw : 0 < w)
    (masks : ℕ → Fin m → Fin m → Bool) (fixed rowCost columnCost : ℕ)
    (hcost : ∀ s ∈ stages,
      s.fixed ≤ fixed ∧ s.rowCost ≤ rowCost ∧ s.columnCost ≤ columnCost) :
    (plan w stages masks).length ≤
      stages.length * ((m / w + 1) * (columnCost * m + (fixed + rowCost * w) * 2 ^ w)) := by
  induction stages generalizing masks with
  | nil => simp [plan]
  | cons stage stages ih =>
    have ⟨hf, hr, hc⟩ := hcost stage (by simp)
    have h₁ := stage.stageWord_length_le (masks 0) w hw
    have h₁' : (stage.stageWord (masks 0) w).length ≤
        (m / w + 1) * (columnCost * m + (fixed + rowCost * w) * 2 ^ w) :=
      h₁.trans (by gcongr)
    have h₂ := ih (fun t => masks (t + 1)) (fun s hs => hcost s (by simp [hs]))
    simpa only [plan, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      using Nat.add_le_add h₁' h₂

/-- The finite version of Lemma 5, stated for any puzzle with certified rectangle
actions. Each orbit can select its own subsequence of the universal schedule. -/
theorem solve_of_universal (stages : List (RectangleStage grid)) (w : ℕ) (hw : 0 < w)
    (q : Q) (target : Fin m → Fin m → C)
    (hselect : ∀ i j, ∃ mask : ℕ → Bool, executeSelected stages mask (grid.cell q i j) = target i j)
    (fixed rowCost columnCost : ℕ)
    (hcost : ∀ s ∈ stages,
      s.fixed ≤ fixed ∧ s.rowCost ≤ rowCost ∧ s.columnCost ≤ columnCost) :
    ∃ word : List M, (∀ i j, grid.cell (grid.execute word q) i j = target i j) ∧
      word.length ≤
        stages.length * ((m / w + 1) * (columnCost * m + (fixed + rowCost * w) * 2 ^ w)) := by
  classical
  let masks := fun t i j => (hselect i j).choose t
  refine ⟨plan w stages masks, ?_, plan_length_le stages w hw masks _ _ _ hcost⟩
  intro i j
  rw [execute_plan]
  exact (hselect i j).choose_spec

end Rubik.RectangleStage
