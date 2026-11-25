module

public import Rubik.OddCenterPlan
public import Rubik.CenterRAMLayout
import Mathlib.Tactic

/-! Run the center solver on the restriction of an odd cube after the
exceptional-sticker preprocessing. -/

@[expose] public section

namespace Rubik.Cube.Odd

open Cslib.WordRAM
open Cube.CenterSolverRAM

theorem includeSticker_local {m : Nat} {d : Fin (m + 1)} {s : Cube.Sticker m}
    (h : Cube.OneDepth d s) : LocalSticker d (includeSticker s) := by
  intro a c hc
  have ha : coordinate a (includeSticker s).val.1 = some (Cube.coordinate a s.val.1) := by
    cases a <;> rfl
  rw [ha] at hc
  have hc' : Cube.coordinate a s.val.1 = c := by simpa using hc
  rw [← hc']
  exact h a

/-- The existing word-RAM center program solves the off-middle restriction
of a preprocessed odd cube, with the same time and workspace bounds. -/
theorem exec_off_middle_preprocessed {m w : Nat} (hw : 0 < w) (hwm : w ≤ m)
    (hlog₁ : Nat.log 2 (m + 1) + 1 ≤ 4 * w) (hlog₂ : w ≤ Nat.log2 (m + 1))
    (scramble : List (Move m))
    (hprep : ∀ d : Fin (m + 1), ∀ s : Sticker m, d ≠ 0 → LocalSticker d s →
      execute scramble solved s = solved s) :
    let q := execute scramble solved
    let word := Cube.permnet61SortedPlan w (restrict q)
    ∃ y, ExecWithin (wordWidth m w) code (prepare w (restrict q)) y (276819 * m ^ 2) ∧
      restrict (execute (word.map includeMove) q) = Cube.solved ∧
      Block.HoldsList (outputBase m w) (word.map Cube.ColumnTurnsRAM.encodeMove) y.mem ∧
      auxiliaryWords (denseLayout m w) ≤ 2930 * (m * (Nat.log2 (m + 1) + 2)) + 6 ^ 24 + 82 := by
  let projected := scramble.flatMap projectMove
  have hre : restrict (execute scramble solved) = Cube.execute projected Cube.solved :=
    restrict_execute scramble solved
  have hready (i : Fin m) (s : Cube.Sticker m) (hs : Cube.OneDepth i.succ s) :
      Cube.execute projected Cube.solved s = Cube.solved s := by
    rw [← hre]
    exact hprep i.succ (includeSticker s) (Fin.succ_ne_zero i) (includeSticker_local hs)
  obtain ⟨y, run, sol, output, space⟩ := exec_prepared hw hwm hlog₁ hlog₂ projected hready
  refine ⟨y, by simpa only [hre] using run, ?_, by simpa only [hre] using output, space⟩
  rw [restrict_execute, hre]
  have project_lift (word : List (Cube.Move m)) : (word.map includeMove).flatMap projectMove = word := by
    induction word with
    | nil => rfl
    | cons t ts ih => simp [includeMove, projectMove, ih]
  rw [project_lift]
  exact sol

/-- On a prepared odd cube, the emitted center moves finish the cube.
The output uses the ordinary slice codes of the even center program. -/
theorem exec_preprocessed {m w : Nat} (hw : 0 < w) (hwm : w ≤ m)
    (hlog₁ : Nat.log 2 (m + 1) + 1 ≤ 4 * w) (hlog₂ : w ≤ Nat.log2 (m + 1))
    (scramble : List (Move m))
    (hprep : ∀ d : Fin (m + 1), ∀ s : Sticker m, d ≠ 0 → LocalSticker d s →
      execute scramble solved s = solved s) :
    let q := execute scramble solved
    let word := Cube.permnet61SortedPlan w (restrict q)
    ∃ y, ExecWithin (wordWidth m w) code (prepare w (restrict q)) y (276819 * m ^ 2) ∧
      execute (word.map includeMove) q = solved ∧
      Block.HoldsList (outputBase m w) (word.map Cube.ColumnTurnsRAM.encodeMove) y.mem ∧
      auxiliaryWords (denseLayout m w) ≤ 2930 * (m * (Nat.log2 (m + 1) + 2)) + 6 ^ 24 + 82 := by
  obtain ⟨y, run, hmiddle, output, space⟩ :=
    exec_off_middle_preprocessed hw hwm hlog₁ hlog₂ scramble hprep
  exact ⟨y, run, liftedPlan_solves_prepared (hw.trans_le hwm) _ hprep hmiddle, output, space⟩

/-- An exceptional prefix of linear move length suffices to put any
reachable odd cube in the domain of the verified center program. -/
theorem exec_after_exceptional {m w : Nat} (hw : 0 < w) (hwm : w ≤ m)
    (hlog₁ : Nat.log 2 (m + 1) + 1 ≤ 4 * w) (hlog₂ : w ≤ Nat.log2 (m + 1))
    (scramble : List (Move m)) :
    ∃ pre : List (Move m), pre.length ≤ exceptionalConstant * (m + 2) ∧
      let q := execute pre (execute scramble solved)
      let word := Cube.permnet61SortedPlan w (restrict q)
      ∃ y, ExecWithin (wordWidth m w) code (prepare w (restrict q)) y (276819 * m ^ 2) ∧
        execute (word.map includeMove) q = solved ∧
        Block.HoldsList (outputBase m w) (word.map Cube.ColumnTurnsRAM.encodeMove) y.mem ∧
        auxiliaryWords (denseLayout m w) ≤ 2930 * (m * (Nat.log2 (m + 1) + 2)) + 6 ^ 24 + 82 := by
  obtain ⟨pre, bound, ready⟩ := exceptional_preprocess scramble
  refine ⟨pre, bound, ?_⟩
  have hcat : execute (scramble ++ pre) solved = execute pre (execute scramble solved) := by
    unfold execute
    rw [eval_append]
    rfl
  have hready : ∀ d : Fin (m + 1), ∀ s : Sticker m, d ≠ 0 → LocalSticker d s →
      execute (scramble ++ pre) solved s = solved s := by
    rw [hcat]
    exact ready
  simpa only [hcat] using exec_preprocessed hw hwm hlog₁ hlog₂ (scramble ++ pre) hready

end Rubik.Cube.Odd
