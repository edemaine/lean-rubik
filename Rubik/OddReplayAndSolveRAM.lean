module

public import Rubik.OddCenterFromMemory
public import Rubik.OddPreprocessReplay
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Run the ordinary replay pass and then the center solver. The actual
odd moves are recovered by interpreting the output at the ordinary depths. -/

@[expose] public section

namespace Rubik.Cube.Odd.ReplayAndSolveRAM

open Cslib.WordRAM
open Cube.CenterSolverRAM

def replayBank (i : Fin 23) : Fin 105 := Fin.castLE (by decide) i

def centerBank (i : Fin 82) : Fin 105 := Fin.natAdd 23 i

private theorem replayBank_injective : Function.Injective replayBank :=
  Fin.castLE_injective (by decide)

private theorem centerBank_injective : Function.Injective centerBank := by
  intro a b h
  have eq := congrArg Fin.val h
  change 23 + a.val = 23 + b.val at eq
  exact Fin.ext (by omega)

private theorem replay_ne_center (a : Fin 23) (b : Fin 82) : replayBank a ≠ centerBank b := by
  intro h
  have eq := congrArg Fin.val h
  have lo := a.isLt
  change a.val = 23 + b.val at eq
  omega

def code : Code .standard 105 :=
  .seq (Cube.CenterReplayPass.code.rename replayBank)
    (Cube.CenterSolverRAM.code.rename centerBank)

structure CenterInput (W m w : Nat) (x : Data 82) : Prop where
  cursor : x.regs Cube.CenterStageRAM.cursor = headerBase m
  one : x.regs Cube.CenterStageRAM.one = 1
  headers : Block.HoldsList (headerBase m)
    (headers (denseLayout m w) 0 (headerBase m) 61) x.mem
  routing : ∀ k < 6 ^ 24, x.mem ((denseLayout m w).table + k) = Cube.orbitRoutingTable k
  separate : outputBase m w ≤ x.regs Cube.CenterStageRAM.output
  fits : Fits W (x.regs Cube.CenterStageRAM.output + 61 * perStageCapacity (denseLayout m w))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
/-- The composed program updates the ordinary center colors and emits a
solution after the selected preprocessing moves. -/
theorem exec {W bound w : Nat} (l : Cube.CenterReplayPass.Layout)
    (replayValid : Cube.CenterReplayPass.Valid W l)
    (hw : 0 < w) (hwm : w ≤ l.m)
    (hlog₁ : Nat.log 2 (l.m + 1) + 1 ≤ 4 * w)
    (hlog₂ : w ≤ Nat.log2 (l.m + 1)) (width : wordWidth l.m w ≤ W)
    (scramble : List (Move l.m)) (x : Data 105)
    (replay : Cube.CenterReplayPass.Registers l (x.comap replayBank))
    (start : (x.comap replayBank).regs Cube.CenterReplayPass.cursor = 0)
    (table : Cube.CenterReplayPass.Table l bound x.mem)
    (ids : ∀ a < l.m, x.mem (l.ids + a) < l.radix)
    (colorsAtZero : l.colors = 0) (scratch : outputBase l.m w ≤ l.scratch)
    (raw : Cube.CenterPlanRAM.InputColors l.colors (restrict (execute scramble solved)) x.mem)
    (center : CenterInput W l.m w (x.comap centerBank))
    (common : List (Move 1)) (packets : Fin l.m → List (Move 1))
    (commonScope : ∀ t ∈ common, scope t = none)
    (checks : ∀ i, refPrepCheck (eval permutation common)
      (refColors i.succ (execute scramble solved)) (packets i))
    (mappedCommon : Cube.PreprocessTable.outerPacket bound l.prefixID =
      common.flatMap projectMove)
    (mappedPackets : ∀ j : Fin l.m, Cube.PreprocessTable.correction bound (x.mem (l.ids + j.val)) =
      (packets j).flatMap projectMove) :
    let prep := assemblePackets common packets
    let q := execute prep (execute scramble solved)
    let rest := Cube.permnet61SortedPlan w (restrict q)
    ∃ y, ExecWithin W code x y (497 * (l.m * l.m) + 2 + 276819 * l.m ^ 2) ∧
      execute (prep ++ rest.map includeMove) (execute scramble solved) = solved ∧
      Block.HoldsList ((x.comap centerBank).regs Cube.CenterStageRAM.output)
        (rest.map Cube.ColumnTurnsRAM.encodeMove) y.mem ∧
      (y.comap centerBank).regs Cube.CenterStageRAM.output =
        (x.comap centerBank).regs Cube.CenterStageRAM.output + rest.length ∧
      ∀ a, outputBase l.m w ≤ a → a < l.scratch →
        a < (x.comap centerBank).regs Cube.CenterStageRAM.output → y.mem a = x.mem a := by
  let m := l.m
  let p := denseLayout m w
  let prep := assemblePackets common packets
  let q := execute prep (execute scramble solved)
  obtain ⟨z, runReplay, ⟨centerColors, frame⟩, regs⟩ := ExecWithin.rename_post replayBank_injective
    (PreprocessReplay.exec_colors l replayValid (execute scramble solved) (x.comap replayBank)
      replay start table ids raw common packets mappedCommon mappedPackets (fun j => (checks j).1))
  have stateEq : execute (scramble ++ prep) solved = q := by
    unfold q execute
    rw [eval_append]
    rfl
  have regsSame (r : Fin 82) : (z.comap centerBank).regs r = (x.comap centerBank).regs r :=
    regs _ (fun a => replay_ne_center a r)
  have colorEnd : Cube.CenterReplayPass.colorEnd l = headerBase m := by
    simp [Cube.CenterReplayPass.colorEnd, colorsAtZero, headerBase, m]
  have tableFrame (a : Nat) (lo : headerBase m ≤ a) (hi : a < outputBase m w) : z.mem a = x.mem a :=
    frame a (Or.inr (colorEnd ▸ lo)) (Or.inl (hi.trans_le scratch))
  have validCenter : Cube.CenterStageRAM.Valid W p := by
    obtain ⟨a, b, c, d, e, f, g, h, i⟩ := denseLayout_valid m w hw hwm
    exact ⟨a, b, c, d, e.mono width, f.mono width, g.mono width, h.mono width, i.mono width⟩
  have headerEnd : headerBase m + 61 * Cube.CenterSolverRAM.Params.headerSpan p = p.masks := rfl
  have masksTable : p.masks ≤ p.table := (Nat.le_add_right ..).trans validCenter.workspace_end
  have hHead : Block.HoldsList ((z.comap centerBank).regs Cube.CenterStageRAM.cursor)
      (headers p 0 ((z.comap centerBank).regs Cube.CenterStageRAM.cursor) 61) z.mem := by
    rw [regsSame, center.cursor]
    intro j
    change z.mem (headerBase m + j.val) = (headers p 0 (headerBase m) 61)[j.val]
    rw [tableFrame _ (Nat.le_add_right ..)]
    · exact center.headers j
    · have indexBound := j.isLt.trans_eq (headers_length p 0 (headerBase m) 61)
      have addr : headerBase m + j.val < p.masks := by omega
      exact addr.trans_le (masksTable.trans (Nat.le_add_right ..))
  have hHeadEnd : (z.comap centerBank).regs Cube.CenterStageRAM.cursor +
      61 * Cube.CenterSolverRAM.Params.headerSpan p ≤ p.masks := by
    rw [regsSame, center.cursor]
    rfl
  have hColors : Cube.CenterPlanRAM.InputColors p.colors
      (restrict (execute (scramble ++ prep) solved)) z.mem := by
    rw [stateEq]
    simpa [p, denseLayout, colorsAtZero] using centerColors
  have hTable (k : Nat) (hk : k < 6 ^ 24) : z.mem (p.table + k) = Cube.orbitRoutingTable k := by
    rw [tableFrame _ _ (Nat.add_lt_add_left hk _)]
    · exact center.routing k hk
    · exact ((show headerBase m ≤ p.masks by omega).trans masksTable).trans (Nat.le_add_right ..)
  have prepared : ∀ d : Fin (m + 1), ∀ s : Sticker m, d ≠ 0 → LocalSticker d s →
      execute (scramble ++ prep) solved s = solved s := by
    rw [stateEq]
    exact assemblePackets_prepares (execute scramble solved) common packets commonScope checks
  obtain ⟨y, runCenter, ⟨solvedAll, output, last, finalFrame⟩, _⟩ :=
    ExecWithin.rename_post centerBank_injective (exec_center_memory validCenter hlog₁ hlog₂
      (scramble ++ prep) (z.comap centerBank)
      ((regsSame _).trans center.one) hHead hHeadEnd hColors hTable
      ((regsSame _).symm ▸ center.separate) ((regsSame _).symm ▸ center.fits) prepared)
  let rest := Cube.permnet61SortedPlan w (restrict q)
  refine ⟨y, runReplay.seq runCenter, ?_, ?_, ?_, ?_⟩
  · have eq : execute (prep ++ rest.map includeMove) (execute scramble solved) =
        execute (rest.map includeMove) q := by
      unfold q execute
      rw [eval_append]
      rfl
    rw [eq]
    change execute ((Cube.permnet61SortedPlan w (restrict (execute (scramble ++ prep) solved))).map
      includeMove) (execute (scramble ++ prep) solved) = solved at solvedAll
    rw [stateEq] at solvedAll
    exact solvedAll
  · change Block.HoldsList ((z.comap centerBank).regs Cube.CenterStageRAM.output)
      ((Cube.permnet61SortedPlan w (restrict (execute (scramble ++ prep) solved))).map
        Cube.ColumnTurnsRAM.encodeMove) y.mem at output
    rw [stateEq, regsSame] at output
    exact output
  · change (y.comap centerBank).regs Cube.CenterStageRAM.output =
      (z.comap centerBank).regs Cube.CenterStageRAM.output +
        (Cube.permnet61SortedPlan w (restrict (execute (scramble ++ prep) solved))).length at last
    rw [stateEq, regsSame] at last
    exact last
  · intro a ha hb hc
    apply (finalFrame a ⟨Or.inr (validCenter.workspace_end.trans (by
      exact (Nat.le_add_right _ (6 ^ 24)).trans ha)), Or.inl ((regsSame _).symm ▸ hc)⟩).trans
    have boundary : headerBase m ≤ outputBase m w := by
      exact (show headerBase m ≤ p.masks by omega).trans
        (masksTable.trans (Nat.le_add_right ..))
    exact frame a (Or.inr (colorEnd ▸ boundary.trans ha)) (Or.inl hb)

end Rubik.Cube.Odd.ReplayAndSolveRAM
