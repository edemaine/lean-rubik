module

public import Rubik.Slotnet61RowTemplate
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Emit one whole sub-strip. The baseline, sorted runs, and inverse
baseline append to the same output interval. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RunEmission

open Cslib.WordRAM StripEmission

def blockMoves {m h : ℕ} (rows : Fin h ↪ Fin m) (t : OneTurnStage) (keys : List ℕ) :
    List (Move m) :=
  batchWord (allRows rows) [] t.baseline ++ runMoves rows t keys ++
    batchWord (allRows rows) [] (undo inverse t.baseline)

theorem blockMoves_eval {m h : ℕ} (rows : Fin h ↪ Fin m) (t : OneTurnStage) (keys : List ℕ) :
    eval permutation (blockMoves rows t keys) = eval permutation (stripMoves rows t keys) := by
  have hn : (allRows rows).Nodup := depthList_nodup _
  simp only [blockMoves, stripMoves, eval_append, eval_undo permutation inverse inverse_perm]
  rw [eval_batchWord_undo (allRows rows) [] hn (by simp)]

theorem blockMoves_length {m h : ℕ} (rows : Fin h ↪ Fin m) (t : OneTurnStage) (keys : List ℕ) :
    (blockMoves rows t keys).length = (stripMoves rows t keys).length := by
  have hi (u : Move 2) : (inverse u).2.1.1 = u.2.1.1 := by
    rcases u with ⟨a, d, θ⟩
    cases θ <;> rfl
  have hlen : (batchWord (allRows rows) [] (undo inverse t.baseline)).length =
      (batchWord (allRows rows) [] t.baseline).length := by
    simp only [batchWord_length, undo, List.countP_map, List.countP_reverse, Function.comp_def, hi]
  simp only [blockMoves, stripMoves, List.length_append, undo_length, hlen]

def rowBank (r : Fin 18) : Fin 52 := Fin.castLE (by decide) r
def runBank (r : Fin 34) : Fin 52 := Fin.natAdd 18 r

private theorem row_injective : Function.Injective rowBank := Fin.castLE_injective (by decide)
private theorem run_injective : Function.Injective runBank := by
  intro i j he
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

private theorem row_ne_run (i : Fin 18) (j : Fin 34) : rowBank i ≠ runBank j := by
  intro he
  have hh := congrArg Fin.val he
  change i.val = 18 + j.val at hh
  have := i.isLt
  omega

abbrev rowDest : Fin 52 := rowBank RunTurnsRAM.dest
abbrev runDest : Fin 52 := runBank StripTurnsRAM.dest

def startRuns : Code .standard 52 := .op (.copy runDest rowDest)
def startUndo : Code .standard 52 := .op (.copy rowDest runDest)

def blockCode (t : OneTurnStage) : Code .standard 52 :=
  .seq ((RunTurnsRAM.templateCode t.baseline).rename rowBank)
    (.seq startRuns (.seq ((StripTurnsRAM.code (runTemplate t)).rename runBank)
      (.seq startUndo ((RunTurnsRAM.templateCode (undo inverse t.baseline)).rename rowBank))))

def blockRoom (l : StripTurnsRAM.Layout) (t : OneTurnStage) (keys : List ℕ) : ℕ :=
  2 * t.baseline.length * (l.height + 1) + StripTurnsRAM.room l (runTemplate t) (runs l.cols keys)

def blockTime (l : StripTurnsRAM.Layout) (t : OneTurnStage) (keys : List ℕ) : ℕ :=
  2 * t.baseline.length * (13 * l.height + 12) + StripTurnsRAM.budget l (runTemplate t) (runs l.cols keys) + 4

private theorem rowTemplate_length_le {m h : ℕ} (rows : Fin h ↪ Fin m) (first mask input : ℕ)
    (hrows : ∀ j, (rows j).val = first + j.val) (hbits : ∀ j < h, mask.testBit j = true)
    (w : List (Move 2)) : (batchWord (allRows rows) [] w).length ≤ w.length * (h + 1) := by
  have h := RunTurnsRAM.templateWords_length_le (rowLayout h first mask m input) [] w rfl
  rw [rowTemplate_words rows first mask input hrows hbits w, List.length_map] at h
  simpa only [RunTurnsRAM.rooms, rowLayout, Nat.add_zero] using h

/-- Append the encoded sub-strip word, with a frame for both the sorted
records and the previously emitted moves. -/
theorem exec_block {m h W out mask : ℕ} (l : StripTurnsRAM.Layout) (rows : Fin h ↪ Fin m)
    (x : Data 52) (t : OneTurnStage) (keys : List ℕ)
    (hm : 0 < m) (hcols : l.cols = m) (hheight : l.height = h)
    (hrows : ∀ i, (rows i).val = l.firstRow + i.val) (hbits : ∀ i < h, mask.testBit i = true)
    (hRow : RunTurnsRAM.Registers (rowLayout h l.firstRow mask m l.source) (x.comap rowBank))
    (hDest : x.regs rowDest = out) (hMaskFit : Fits W mask)
    (hRun : StripTurnsRAM.Registers l (x.comap runBank))
    (hCursor : (x.comap runBank).regs StripTurnsRAM.cursor = 0)
    (hlen : keys.length = l.limit) (hk : Block.HoldsList l.source keys x.mem)
    (hs : keys.Pairwise (· < ·)) (hsizes : ∀ k ∈ keys, k / m < l.sentinel)
    (hf : StripTurnsRAM.FitsLayout W l) (hsep : l.source + l.limit ≤ out)
    (hspace : Fits W (out + blockRoom l t keys)) :
    ∃ y, ExecWithin W (blockCode t) x y (blockTime l t keys) ∧
      Block.HoldsList out ((blockMoves rows t keys).map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs rowDest = out + (blockMoves rows t keys).length ∧
      (blockMoves rows t keys).length ≤ blockRoom l t keys ∧
      ∀ a, a < out ∨ out + (blockMoves rows t keys).length ≤ a → y.mem a = x.mem a := by
  let layout := rowLayout h l.firstRow mask m l.source
  let enc := ColumnTurnsRAM.encodeMove (m := m)
  let setup := batchWord (allRows rows) [] t.baseline
  let walk := runMoves rows t keys
  let reset := batchWord (allRows rows) [] (undo inverse t.baseline)
  let bRoom := t.baseline.length * (h + 1)
  let rRoom := StripTurnsRAM.room l (runTemplate t) (runs m keys)
  have hfit : Fits W (out + (2 * bRoom + rRoom)) := by
    simpa only [blockRoom, hcols, hheight, Nat.mul_assoc] using hspace
  have hfRow : RunTurnsRAM.FitsLayout W layout := ⟨hm,
    by simp only [layout, rowLayout, ← hheight]; exact hf.rowMove,
    by simp only [layout, rowLayout, ← hcols]; exact hf.colMove, hMaskFit⟩
  have hsetup : setup.length ≤ bRoom :=
    rowTemplate_length_le rows l.firstRow mask l.source hrows hbits t.baseline
  have hwalk : walk.length ≤ rRoom := by
    have hlen := StripTurnsRAM.outputWords_length_le l (runTemplate t) (runs m keys)
    rw [outputWords_eq l rows hm hcols hheight hrows t keys hs, List.length_map] at hlen
    exact hlen
  have hreset : reset.length ≤ bRoom := by
    have h := rowTemplate_length_le rows l.firstRow mask l.source hrows hbits (undo inverse t.baseline)
    simpa only [undo_length, bRoom] using h
  obtain ⟨a, ha, ⟨haLayout, haDest, haOut, haFrame⟩, haRegs⟩ := ExecWithin.rename_post row_injective
    (exec_rowTemplate rows (x.comap rowBank) t.baseline hrows hbits hRow hDest
      (by omega) (hfit.of_le (by change out + bRoom ≤ _; omega)) hfRow)
  change a.regs rowDest = out + (setup.map enc).length at haDest
  have haDest' : a.regs rowDest = out + setup.length := by simpa only [List.length_map] using haDest
  change ∀ i, i < out ∨ out + (setup.map enc).length ≤ i → a.mem i = x.mem i at haFrame
  simp only [List.length_map] at haFrame
  let b := a.set runDest (out + setup.length)
  have hb : ExecWithin W startRuns a b 1 := by
    simpa only [startRuns, b, haDest'] using (ExecWithin.copy (B := .standard) (w := W)
      (x := a) (d := runDest) (s := rowDest))
  have hreg (j : Fin 34) (hj : j ≠ StripTurnsRAM.dest) :
      (b.comap runBank).regs j = (x.comap runBank).regs j := by
    simp only [b, Data.comap_regs, Data.set_regs, Function.update_of_ne (fun he => hj (run_injective he))]
    exact haRegs _ (fun i => row_ne_run i j)
  have hrunRegs : StripTurnsRAM.Registers l (b.comap runBank) :=
    ⟨(hreg _ (by decide)).trans hRun.1, (hreg _ (by decide)).trans hRun.2.1,
      (hreg _ (by decide)).trans hRun.2.2.1, (hreg _ (by decide)).trans hRun.2.2.2.1,
      (hreg _ (by decide)).trans hRun.2.2.2.2.1, (hreg _ (by decide)).trans hRun.2.2.2.2.2⟩
  have hk' : Block.HoldsList l.source keys (b.comap runBank).mem := by
    intro i
    change a.mem (l.source + i.val) = keys[i.val]
    have hi : i.val < l.limit := hlen ▸ i.isLt
    rw [haFrame _ (Or.inl (by omega))]
    exact hk i
  obtain ⟨c, hc, ⟨hcOut, hcDest, hcFrame⟩, hcRegs⟩ := ExecWithin.rename_post run_injective
    (RunEmission.exec (out := out + setup.length) l rows (b.comap runBank) t keys hm hcols hheight hrows hrunRegs
      ((hreg _ (by decide)).trans hCursor) (by simp [b, Data.comap, runDest])
      hlen hk' hs hsizes hf (by omega) (hfit.of_le (by change out + setup.length + rRoom ≤ _; omega)))
  change c.regs runDest = out + setup.length + walk.length at hcDest
  change ∀ i, i < out + setup.length ∨ out + setup.length + walk.length ≤ i → c.mem i = a.mem i at hcFrame
  let d := c.set rowDest (out + setup.length + walk.length)
  have hd : ExecWithin W startUndo c d 1 := by
    have hd' : c.regs runDest = out + setup.length + walk.length := hcDest
    simpa only [startUndo, d, hd'] using (ExecWithin.copy (B := .standard) (w := W)
      (x := c) (d := rowDest) (s := runDest))
  have hrowReg (j : Fin 18) (hj : j ≠ RunTurnsRAM.dest) :
      (d.comap rowBank).regs j = (a.comap rowBank).regs j := by
    have hne := fun he => hj (row_injective he)
    simp only [d, Data.comap_regs, Data.set_regs, Function.update_of_ne hne]
    rw [hcRegs _ (fun k => (row_ne_run j k).symm)]
    simp only [b, Data.set_regs, Function.update_of_ne (row_ne_run j _)]
  have hrowRegs : RunTurnsRAM.Registers layout (d.comap rowBank) :=
    ⟨(hrowReg _ (by decide)).trans haLayout.1, (hrowReg _ (by decide)).trans haLayout.2.1,
      (hrowReg _ (by decide)).trans haLayout.2.2.1, (hrowReg _ (by decide)).trans haLayout.2.2.2.1,
      (hrowReg _ (by decide)).trans haLayout.2.2.2.2.1, (hrowReg _ (by decide)).trans haLayout.2.2.2.2.2⟩
  obtain ⟨y, hy, ⟨_, hyDest, hyOut, hyFrame⟩, _⟩ := ExecWithin.rename_post row_injective
    (exec_rowTemplate (out := out + setup.length + walk.length) rows (d.comap rowBank) (undo inverse t.baseline) hrows hbits hrowRegs
      (by simp [d, Data.comap, rowDest]) (by omega)
      (hfit.of_le (by rw [undo_length]; change out + setup.length + walk.length + bRoom ≤ _; omega)) hfRow)
  change y.regs rowDest = out + setup.length + walk.length + (reset.map enc).length at hyDest
  change ∀ i, i < out + setup.length + walk.length ∨
    out + setup.length + walk.length + (reset.map enc).length ≤ i → y.mem i = c.mem i at hyFrame
  simp only [List.length_map] at hyFrame
  have hrun := ha.seq (hb.seq (hc.seq (hd.seq hy)))
  have htime : ExecWithin W (blockCode t) x y (blockTime l t keys) := by
    unfold blockTime
    rw [hcols, hheight]
    simp only [undo_length] at hrun
    exact hrun.mono (by
      rw [Nat.mul_assoc]
      omega)
  have hsetupOut : Block.HoldsList out (setup.map enc) y.mem := by
    intro i
    have hi : i.val < setup.length := by simpa only [List.length_map] using i.isLt
    change y.mem (out + i.val) = _
    rw [hyFrame _ (Or.inl (by omega)), hcFrame _ (Or.inl (by omega))]
    exact haOut i
  have hwalkOut : Block.HoldsList (out + setup.length) (walk.map enc) y.mem := by
    intro i
    have hi : i.val < walk.length := by simpa only [List.length_map] using i.isLt
    change y.mem (out + setup.length + i.val) = _
    rw [hyFrame _ (Or.inl (by omega))]
    exact hcOut i
  have hbefore : Block.HoldsList out (setup.map enc ++ walk.map enc) y.mem :=
    hsetupOut.append (by simpa only [List.length_map] using hwalkOut)
  have hall : Block.HoldsList out ((setup.map enc ++ walk.map enc) ++ reset.map enc) y.mem :=
    hbefore.append (by simpa only [List.length_append, List.length_map, Nat.add_assoc, Data.comap_mem] using hyOut)
  refine ⟨y, htime, by simpa only [blockMoves, List.map_append, List.append_assoc] using hall, ?_, ?_, ?_⟩
  · simpa only [blockMoves, List.length_append, List.length_map, Nat.add_assoc] using hyDest
  · unfold blockRoom
    rw [hcols, hheight]
    simp only [blockMoves, List.length_append]
    rw [Nat.mul_assoc 2]
    change setup.length + walk.length + reset.length ≤ 2 * bRoom + rRoom
    omega
  · intro j hj
    simp only [blockMoves, List.length_append] at hj
    change j < out ∨ out + (setup.length + walk.length + reset.length) ≤ j at hj
    rw [hyFrame _ (by omega), hcFrame _ (by omega), haFrame _ (by omega)]

end Rubik.Cube.Slotnet61.RunEmission
