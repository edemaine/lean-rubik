module

public import Rubik.Flat
public import Rubik.Grid

/-! Batching the flat-cube network into strips, with an exact finite move bound. -/

@[expose] public section

namespace Rubik.Flat

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def grid : Grid (Move I J) (Board I J) Orbit I J where
  execute := execute
  execute_nil _ := rfl
  execute_append := execute_append
  cell := id

/-- Each of the three flat-cube operations costs two turns per selected row
and two per selected column of a rectangle. -/
noncomputable def rectangleStage (s : Fin 3) :
    RectangleStage (grid (I := I) (J := J)) where
  action := stage s
  word := rectangleWord s
  fixed := 0
  rowCost := 2
  columnCost := 2
  effect := execute_rectangleWord s
  length_le rows cols := by simp [rectangleWord_length]

/-- Choose all three stage masks from the initial state, then apply them in order. -/
noncomputable def solution {m : ℕ} (q : Board (Fin m) (Fin m)) (w : ℕ) :
    List (Move (Fin m) (Fin m)) :=
  (rectangleStage 0).stageWord (fun i j => selected 0 (q i j)) w ++
  (rectangleStage 1).stageWord (fun i j => selected 1 (q i j)) w ++
  (rectangleStage 2).stageWord (fun i j => selected 2 (q i j)) w

/-- Exact finite upper bound on an even flat board of side length `2 * m`. -/
theorem flat_solve {m : ℕ} (q : Board (Fin m) (Fin m)) (w : ℕ) (hw : 0 < w)
    (hq : ∀ i j, valid (q i j) = true) :
    ∃ word : List (Move (Fin m) (Fin m)), execute word q = (fun _ _ => solved) ∧
      word.length ≤ 3 * ((m / w + 1) * (2 * m + 2 * w * 2 ^ w)) := by
  refine ⟨solution q w, ?_, ?_⟩
  · funext i j
    change grid.cell (grid.execute (solution q w) q) i j = solved
    simp only [solution, grid.execute_append, RectangleStage.execute_stageWord]
    change optional 2 _ (optional 1 _ (optional 0 _ (q i j))) = solved
    exact stages_solve (q i j) (hq i j)
  · have h₀ := (rectangleStage 0).stageWord_length_le (fun i j => selected 0 (q i j)) w hw
    have h₁ := (rectangleStage 1).stageWord_length_le (fun i j => selected 1 (q i j)) w hw
    have h₂ := (rectangleStage 2).stageWord_length_le (fun i j => selected 2 (q i j)) w hw
    have hfixed (s : Fin 3) : (rectangleStage (I := Fin m) (J := Fin m) s).fixed = 0 := rfl
    have hrow (s : Fin 3) : (rectangleStage (I := Fin m) (J := Fin m) s).rowCost = 2 := rfl
    have hcol (s : Fin 3) : (rectangleStage (I := Fin m) (J := Fin m) s).columnCost = 2 := rfl
    simp only [hfixed, hrow, hcol, zero_add] at h₀ h₁ h₂
    simp only [solution, List.length_append]
    omega

/-- Every reachable state of the full even flat board has six-state orbits. -/
theorem flat_reachable_solve {m : ℕ} (scramble : List (Move (Fin m) (Fin m)))
    (w : ℕ) (hw : 0 < w) :
    let q := execute scramble (fun _ _ => solved)
    ∃ word : List (Move (Fin m) (Fin m)), execute word q = (fun _ _ => solved) ∧
      word.length ≤ 3 * ((m / w + 1) * (2 * m + 2 * w * 2 ^ w)) := by
  exact flat_solve _ w hw (execute_valid _ _ (fun _ _ => rfl))

end Rubik.Flat
