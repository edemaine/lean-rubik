module

public import Rubik.OddCenterRAM
import Mathlib.Tactic

/-! The center pass accepts the ordinary colors produced by replay in
memory and emits the ordinary moves of a complete odd-cube solution. -/

@[expose] public section

namespace Rubik.Cube.Odd

open Cslib.WordRAM
open Cube.CenterSolverRAM

theorem exec_center_memory {W : Nat} {p : Cube.CenterStageRAM.Params} (valid : Cube.CenterStageRAM.Valid W p)
    (hlog₁ : Nat.log 2 (p.m + 1) + 1 ≤ 4 * p.width) (hlog₂ : p.width ≤ Nat.log2 (p.m + 1))
    (scramble : List (Move p.m)) (x : Data 82)
    (one : x.regs Cube.CenterStageRAM.one = 1)
    (header : Block.HoldsList (x.regs Cube.CenterStageRAM.cursor)
      (headers p 0 (x.regs Cube.CenterStageRAM.cursor) 61) x.mem)
    (headerEnd : x.regs Cube.CenterStageRAM.cursor + 61 * Cube.CenterSolverRAM.Params.headerSpan p ≤ p.masks)
    (colors : Cube.CenterPlanRAM.InputColors p.colors (restrict (execute scramble solved)) x.mem)
    (routing : ∀ k < 6 ^ 24, x.mem (p.table + k) = Cube.orbitRoutingTable k)
    (separate : p.table + 6 ^ 24 ≤ x.regs Cube.CenterStageRAM.output)
    (fits : Fits W (x.regs Cube.CenterStageRAM.output + 61 * perStageCapacity p))
    (ready : ∀ d : Fin (p.m + 1), ∀ s : Sticker p.m, d ≠ 0 → LocalSticker d s →
      execute scramble solved s = solved s) :
    let q := execute scramble solved
    let word := Cube.permnet61SortedPlan p.width (restrict q)
    ∃ y, ExecWithin W Cube.CenterSolverRAM.code x y (276819 * p.m ^ 2) ∧
      execute (word.map includeMove) q = solved ∧
      Block.HoldsList (x.regs Cube.CenterStageRAM.output) (word.map Cube.ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs Cube.CenterStageRAM.output = x.regs Cube.CenterStageRAM.output + word.length ∧
      ∀ a, (a < p.masks ∨ p.masks + p.fullLayout.workspace ≤ a) ∧
        (a < x.regs Cube.CenterStageRAM.output ∨ x.regs Cube.CenterStageRAM.output + word.length ≤ a) →
        y.mem a = x.mem a := by
  let q := execute scramble solved
  let u := scramble.flatMap projectMove
  have stateEq : restrict q = Cube.execute u Cube.solved := restrict_execute scramble solved
  have evenReady (i : Fin p.m) (s : Cube.Sticker p.m) (hs : Cube.OneDepth i.succ s) :
      Cube.execute u Cube.solved s = Cube.solved s := by
    rw [← stateEq]
    exact ready i.succ (includeSticker s) (Fin.succ_ne_zero i) (includeSticker_local hs)
  obtain ⟨y, run, solvedEven, stored, output, _, frame⟩ := Cube.CenterSolverRAM.exec valid hlog₁ hlog₂
    u x one header headerEnd (stateEq ▸ colors) routing separate fits evenReady
  let word := Cube.permnet61SortedPlan p.width (restrict q)
  have lifted : restrict (execute (word.map includeMove) q) = Cube.solved := by
    have projection (w : List (Cube.Move p.m)) : (w.map includeMove).flatMap projectMove = w := by
      induction w with
      | nil => rfl
      | cons t ts ih => simp [includeMove, projectMove, ih]
    rw [restrict_execute, projection]
    change Cube.Solves word (restrict q)
    rw [show word = Cube.permnet61SortedPlan p.width (restrict q) from rfl, stateEq]
    exact solvedEven
  have all := liftedPlan_solves_prepared (valid.width_pos.trans_le valid.width_le) q ready lifted
  exact ⟨y, run, all, stateEq.symm ▸ stored, stateEq.symm ▸ output, stateEq.symm ▸ frame⟩

end Rubik.Cube.Odd
