module

public import Rubik.OddRawSolverRAM
public import Rubik.RawRAMInput
import Mathlib.Tactic

/-! Encode a reachable odd coloring and place the fixed packet tables in memory. -/

@[expose] public section

namespace Rubik.Cube.Odd.RawSolverRAM

open Cslib.WordRAM
open Cube.CenterSolverRAM (denseLayout headerBase)

abbrev selectionReg (r : Fin 18) := packetBank (PacketSelectRAM.selectBank r)
abbrev translationReg (r : Fin 10) := packetBank (PacketSelectRAM.lookupBank r)
abbrev replayReg (r : Fin 23) := solveBank (ReplayAndSolveRAM.replayBank r)
abbrev centerReg (r : Fin 82) := solveBank (ReplayAndSolveRAM.centerBank r)

def initialRegisters (m w n bound : Nat) (r : Fin 137) : Nat :=
  let s := selectLayout m w n bound
  let t := translateLayout m w n bound
  let l := replayLayout m w n bound 0
  if r = selectionReg Cube.PreprocessSelectRAM.candidates then s.count
  else if r = selectionReg Cube.PreprocessSelectRAM.depthCount then m
  else if r = selectionReg Cube.PreprocessSelectRAM.tableSize then s.tableSize
  else if r = selectionReg Cube.PreprocessSelectRAM.keys then s.keys
  else if r = selectionReg Cube.PreprocessSelectRAM.table then s.table
  else if r = selectionReg Cube.PreprocessSelectRAM.dest then s.dest
  else if r = selectionReg Cube.PreprocessSelectRAM.winner then s.count
  else if r = translationReg Cube.PreprocessLookupRAM.count then t.count
  else if r = translationReg Cube.PreprocessLookupRAM.keys then t.keys
  else if r = translationReg Cube.PreprocessLookupRAM.table then t.table
  else if r = translationReg Cube.PreprocessLookupRAM.dest then t.dest
  else if r = translationReg Cube.PreprocessLookupRAM.one then 1
  else if r = translationReg Cube.PreprocessLookupRAM.live then 1
  else if r = packetBank PacketSelectRAM.commonTag then PacketSelectRAM.localCount bound
  else if r = packetBank PacketSelectRAM.commonAddr then t.keys
  else if r = replayReg Cube.CenterReplayPass.limit then m * m
  else if r = replayReg Cube.CenterReplayPass.side then m
  else if r = replayReg Cube.CenterReplayPass.ids then l.ids
  else if r = replayReg Cube.CenterReplayPass.radix then l.radix
  else if r = replayReg Cube.CenterReplayPass.table then l.table
  else if r = replayReg Cube.CenterReplayPass.scratch then l.scratch
  else if r = commonAddress then t.dest
  else if r = centerReg Cube.CenterStageRAM.cursor then headerBase m
  else if r = centerReg Cube.CenterStageRAM.one then 1
  else if r = centerReg Cube.CenterStageRAM.output then outputBase m w n bound
  else 0

def initialMemory {m n : Nat} (w bound : Nat) (e : Sticker 1 ≃ Fin n) (q : State m) (a : Nat) : Nat :=
  let s := selectLayout m w n bound
  let t := translateLayout m w n bound
  let l := replayLayout m w n bound 0
  if a < s.keys then Cube.CenterSolverRAM.denseMemory w (restrict q) a
  else if a < s.table then
    if h : a - s.keys < m then PreprocessTable.colorKey e (refColors ⟨a - s.keys + 1, by omega⟩ q)
    else 0
  else if a < t.keys then
    let z := a - s.table
    PreprocessTable.entry e bound (z / s.tableSize) (z % s.tableSize)
  else if t.table ≤ a ∧ a < t.dest then PacketSelectRAM.translationEntry bound (a - t.table)
  else if l.table ≤ a ∧ a < l.scratch then Cube.RawSolverRAM.replayEntry l.radix bound (a - l.table)
  else 0

def prepare {m n : Nat} (w bound : Nat) (e : Sticker 1 ≃ Fin n) (q : State m) : Data 137 :=
  ⟨initialRegisters m w n bound, initialMemory w bound e q⟩

private theorem below_keys {m w n bound a : Nat} (e : Sticker 1 ≃ Fin n) (q : State m)
    (ha : a < (selectLayout m w n bound).keys) :
    (prepare w bound e q).mem a = (Cube.CenterSolverRAM.prepare w (restrict q)).mem a := by
  change initialMemory w bound e q a = Cube.CenterSolverRAM.denseMemory w (restrict q) a
  simp only [initialMemory, ite_eq_left ha]

private theorem header_lt_keys (m w n bound : Nat) : headerBase m < (selectLayout m w n bound).keys := by
  change headerBase m < Cube.CenterSolverRAM.outputBase m w
  unfold Cube.CenterSolverRAM.outputBase denseLayout
  dsimp
  omega

private theorem prepared_center {m w n bound : Nat} (e : Sticker 1 ≃ Fin n) (q : State m) :
    ReplayAndSolveRAM.CenterInput (wordWidth m w n bound) m w
      (((prepare w bound e q).comap solveBank).comap ReplayAndSolveRAM.centerBank) := by
  let p := denseLayout m w
  have hOut : Cube.CenterSolverRAM.outputBase m w ≤ outputBase m w n bound := by
    unfold outputBase replayLayout translateLayout selectLayout
    dsimp
    omega
  have hFit := wordLimit_fits m w n bound
  refine ⟨rfl, rfl, ?_, ?_, hOut, hFit.of_le ?_⟩
  · intro j
    have hj : j.val < 61 * Cube.CenterSolverRAM.Params.headerSpan p :=
      j.isLt.trans_eq (Cube.CenterSolverRAM.headers_length p 0 (headerBase m) 61)
    have haddr : headerBase m + j.val < (selectLayout m w n bound).keys := by
      change headerBase m + j.val < Cube.CenterSolverRAM.outputBase m w
      have he : headerBase m + 61 * Cube.CenterSolverRAM.Params.headerSpan p = p.masks := rfl
      have hm : p.masks ≤ p.table := by dsimp [p, denseLayout]; omega
      unfold Cube.CenterSolverRAM.outputBase
      change _ < p.table + 6 ^ 24
      omega
    change (prepare w bound e q).mem (headerBase m + j.val) = _
    rw [below_keys e q haddr]
    exact Cube.CenterSolverRAM.prepared_headers w (restrict q) j
  · intro k hk
    change (prepare w bound e q).mem (p.table + k) = _
    rw [below_keys e q (Nat.add_lt_add_left hk p.table)]
    exact Cube.CenterSolverRAM.prepared_table w (restrict q) k hk
  · change outputBase m w n bound + 61 * Cube.CenterSolverRAM.perStageCapacity p ≤ wordLimit m w n bound
    unfold wordLimit
    dsimp only [p]
    omega

private theorem prepared_registers {m w n bound : Nat} (e : Sticker 1 ≃ Fin n) (q : State m) :
    InputRegisters m w n bound (prepare w bound e q) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, prepared_center e q, ?_⟩ <;> rfl

set_option maxHeartbeats 1600000 in
private theorem prepared_memory {m w n bound : Nat} (e : Sticker 1 ≃ Fin n) (q : State m) :
    InputMemory w bound e q (prepare w bound e q).mem := by
  let s := selectLayout m w n bound
  let t := translateLayout m w n bound
  let l := replayLayout m w n bound 0
  have hTable : s.table = s.keys + m := rfl
  have hDest : s.dest = s.table + s.count * s.tableSize + 1 := rfl
  have hSelectEnd : t.keys = s.table + s.count * s.tableSize := rfl
  have hTranslate : t.table = s.dest + m := rfl
  have hTranslated : t.dest = t.table + t.tableSize := rfl
  have hReplay : l.table = t.dest + 1 + m := rfl
  have hsize : 0 < s.tableSize := Nat.pow_pos (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj k
    have hk := k.isLt
    have hAddr : 0 + 24 * j + k.val < s.keys := by
      have h := header_lt_keys m w n bound
      change 24 * (m * m) < s.keys at h
      omega
    rw [below_keys e q hAddr]
    exact Cube.CenterSolverRAM.prepared_colors w (restrict q) j hj k
  · intro j
    have hj := j.isLt
    change initialMemory w bound e q (s.keys + j.val) = _
    unfold initialMemory
    rw [ite_eq_right (by omega : ¬s.keys + j.val < s.keys), ite_eq_left (by omega : s.keys + j.val < s.table)]
    change (if h : s.keys + j.val - s.keys < m then
      PreprocessTable.colorKey e (refColors ⟨s.keys + j.val - s.keys + 1, by omega⟩ q) else 0) = _
    simp only [Nat.add_sub_cancel_left, dite_eq_left hj]
    rfl
  · intro i hi k hk
    change i < s.count at hi
    let a := s.table + i * s.tableSize + k
    have hk' : k < s.tableSize := hk
    have ha : a < t.keys := by
      have hmul := Nat.mul_le_mul_right s.tableSize hi
      rw [Nat.succ_mul] at hmul
      dsimp [a]
      omega
    change initialMemory w bound e q a = _
    unfold initialMemory
    rw [ite_eq_right (by dsimp [a]; omega : ¬a < s.keys), ite_eq_right (by dsimp [a]; omega : ¬a < s.table), ite_eq_left ha]
    rw [show a - s.table = i * s.tableSize + k by dsimp [a]; omega]
    have hq : (i * s.tableSize + k) / s.tableSize = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hsize, Nat.div_eq_of_lt hk', zero_add]
    have hr : (i * s.tableSize + k) % s.tableSize = k := by
      calc
        _ = k % s.tableSize := by simp [Nat.add_mod]
        _ = k := Nat.mod_eq_of_lt hk'
    change PreprocessTable.entry e bound ((i * s.tableSize + k) / s.tableSize)
      ((i * s.tableSize + k) % s.tableSize) = _
    rw [hq, hr]
  · intro i hi
    change i < t.tableSize at hi
    let a := t.table + i
    have hLower : t.keys ≤ a := by dsimp [a]; omega
    change initialMemory w bound e q a = _
    unfold initialMemory
    rw [ite_eq_right (by omega : ¬a < s.keys), ite_eq_right (by omega : ¬a < s.table), ite_eq_right (by omega : ¬a < t.keys),
      ite_eq_left (show t.table ≤ a ∧ a < t.dest from ⟨by dsimp [a]; omega, by dsimp [a]; omega⟩)]
    change PacketSelectRAM.translationEntry bound (t.table + i - t.table) = _
    rw [Nat.add_sub_cancel_left]
  · intro i hi a ha b hb forward k
    let lᵢ := replayLayout m w n bound i
    let row := Cube.CenterReplayPass.replayAddress lᵢ a b forward
    let address := row + k.val
    have hrow : l.table ≤ row := by
      unfold row Cube.CenterReplayPass.replayAddress
      exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    have hs : address < l.scratch := by
      have valid : Cube.CenterReplayPass.Valid (wordWidth m w n bound) lᵢ := replay_valid hi
      have he := (Cube.CenterReplayPass.replayAddress_end valid ha hb forward).trans valid.scratch
      have hk := k.isLt
      change row + 24 ≤ l.scratch at he
      dsimp [address]
      omega
    have hlo : l.table ≤ address := hrow.trans (Nat.le_add_right ..)
    change initialMemory w bound e q address = _
    unfold initialMemory
    rw [ite_eq_right (by omega : ¬address < s.keys), ite_eq_right (by omega : ¬address < s.table),
      ite_eq_right (by omega : ¬address < t.keys),
      ite_eq_right (by omega : ¬(t.table ≤ address ∧ address < t.dest)), ite_eq_left (And.intro hlo hs)]
    exact Cube.RawSolverRAM.replayEntry_eq (l := lᵢ) forward k ha hb

theorem colors_below_output (m w n bound : ℕ) : 24 * (m * m) ≤ outputBase m w n bound := by
  have h := header_lt_keys m w n bound
  change 24 * (m * m) < (selectLayout m w n bound).keys at h
  dsimp [outputBase, replayLayout, translateLayout, selectLayout] at h ⊢
  omega

theorem outputBase_fits (m w n bound : ℕ) : Fits (wordWidth m w n bound) (outputBase m w n bound) :=
  (wordLimit_fits m w n bound).of_le (by unfold wordLimit; omega)

/-- Odd preprocessing reads raw colors and its packet tables. -/
theorem preprocess_memory_frame {m w n bound : ℕ} {e : Sticker 1 ≃ Fin n} {q : State m}
    {old mem : ℕ → ℕ} (hOldMem : InputMemory w bound e q old)
    (hf : ∀ a, (a < headerBase m ∨ (selectLayout m w n bound).keys ≤ a) →
      a < outputBase m w n bound → mem a = old a) : InputMemory w bound e q mem := by
  let s := selectLayout m w n bound
  let t := translateLayout m w n bound
  let l := replayLayout m w n bound 0
  let last := outputBase m w n bound
  have hs : s.keys + m = s.table := rfl
  have ht : s.table + s.count * s.tableSize = t.keys := rfl
  have hsd : t.keys + 1 = s.dest := rfl
  have htd : s.dest + m = t.table := rfl
  have hT : t.table + t.tableSize = t.dest := rfl
  have hL : t.dest + 1 + m = l.table := rfl
  have hEnd : l.table + 48 * (l.count * l.radix * l.radix) = l.scratch := rfl
  have hLast : l.scratch + 24 = last := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj k
    have h := colors_below_output m w n bound
    have hk := k.isLt
    have hAddr : 0 + 24 * j + k.val < headerBase m := by unfold headerBase; omega
    exact (hf _ (.inl hAddr) (by omega)).trans (hOldMem.colors j hj k)
  · intro j
    exact (hf _ (.inr (Nat.le_add_right ..)) (show s.keys + j.val < last by have := j.isLt; omega)).trans (hOldMem.keys j)
  · intro i hi k hk
    change i < s.count at hi
    change k < s.tableSize at hk
    have hmul := Nat.mul_le_mul_right s.tableSize hi
    rw [Nat.succ_mul] at hmul
    have hKey : s.keys ≤ s.table + i * s.tableSize + k := by omega
    exact (hf _ (.inr hKey) (show s.table + i * s.tableSize + k < last by omega)).trans (hOldMem.select i hi k hk)
  · intro i hi
    change i < t.tableSize at hi
    have hKey : s.keys ≤ t.table + i := by omega
    exact (hf _ (.inr hKey) (show t.table + i < last by omega)).trans (hOldMem.translate i hi)
  · intro i hi a ha b hb forward k
    let r := replayLayout m w n bound i
    have hr : Cube.CenterReplayPass.Valid (wordWidth m w n bound) r := replay_valid hi
    have he : Cube.CenterReplayPass.replayAddress r a b forward + 24 ≤ l.scratch :=
      (Cube.CenterReplayPass.replayAddress_end hr ha hb forward).trans hr.scratch
    have hk := k.isLt
    have hKey : s.keys ≤ Cube.CenterReplayPass.replayAddress r a b forward + k.val := by
      have hBase : l.table ≤ Cube.CenterReplayPass.replayAddress r a b forward := by
        unfold Cube.CenterReplayPass.replayAddress
        exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
      omega
    exact (hf _ (.inr hKey) (show Cube.CenterReplayPass.replayAddress r a b forward + k.val < last by omega)).trans
      (hOldMem.replay i hi a ha b hb forward k)

theorem PreprocessRegisters.frame {m w n bound : ℕ} {old x : Data 137}
    (hOld : PreprocessRegisters m w n bound old) (hregs : x.regs = old.regs) :
    PreprocessRegisters m w n bound x := by
  have hx : x = ⟨old.regs, x.mem⟩ := Data.ext hregs rfl
  rw [hx]
  refine ⟨?_, hOld.candidate, hOld.winner, ?_, hOld.translationStart,
      hOld.translationLive, hOld.tag, hOld.tagAddr, ?_, hOld.replayStart, hOld.commonAddr⟩
  · obtain ⟨a, b, c, d, e, f⟩ := hOld.select
    exact ⟨a, b, c, d, e, f⟩
  · obtain ⟨a, b, c, d, e, f⟩ := hOld.translate
    exact ⟨a, b, c, d, e, f⟩
  · obtain ⟨a, b, c, d, e, f, g, h⟩ := hOld.replay
    exact ⟨a, b, c, d, e, f, g, h⟩

theorem keys_below_output (m w n bound : ℕ) : (selectLayout m w n bound).keys ≤ outputBase m w n bound := by
  unfold outputBase replayLayout translateLayout selectLayout
  dsimp
  omega

theorem input_frame_below {m w n bound : ℕ} {e : Sticker 1 ≃ Fin n} {q : State m} {old x : Data 137}
    (hOld : InputRegisters m w n bound old) (hOldMem : InputMemory w bound e q old.mem)
    (hregs : x.regs = old.regs)
    (hf : ∀ a < outputBase m w n bound, x.mem a = old.mem a) :
    InputRegisters m w n bound x ∧ InputMemory w bound e q x.mem := by
  let p := denseLayout m w
  let last := outputBase m w n bound
  have hMask : p.masks ≤ p.table := by dsimp [p, denseLayout]; omega
  have hHead : headerBase m + 61 * Cube.CenterSolverRAM.Params.headerSpan p = p.masks := rfl
  have hK : p.table + 6 ^ 24 ≤ last := keys_below_output m w n bound
  have hx : x = ⟨old.regs, x.mem⟩ := by
    cases x
    simp only [Data.mk.injEq, and_true]
    exact hregs
  rw [hx]
  refine ⟨?_, ?_⟩
  · refine ⟨hOld.toPreprocessRegisters.frame rfl,
      ⟨hOld.center.cursor, hOld.center.one, ?_, ?_, hOld.center.separate, hOld.center.fits⟩, hOld.centerOutput⟩
    · apply hOld.center.headers.frame
      intro a _ ha
      rw [Cube.CenterSolverRAM.headers_length] at ha
      exact hf a (by change a < last; change a < headerBase m + 61 * Cube.CenterSolverRAM.Params.headerSpan p at ha; omega)
    · intro i hi
      exact (hf _ (show p.table + i < last by omega)).trans (hOld.center.routing i hi)
  · exact preprocess_memory_frame hOldMem (fun a _ ha => hf a ha)

theorem prepared_with_frame {m w n bound : ℕ} (e : Sticker 1 ≃ Fin n) (q : State m) (x : Data 137)
    (hregs : x.regs = (prepare w bound e q).regs)
    (hf : ∀ a < outputBase m w n bound, x.mem a = (prepare w bound e q).mem a) :
    InputRegisters m w n bound x ∧ InputMemory w bound e q x.mem :=
  input_frame_below (prepared_registers e q) (prepared_memory e q) hregs hf

theorem prepared_preprocess_registers {m w n bound : ℕ} (e : Sticker 1 ≃ Fin n) (q : State m) (x : Data 137)
    (hr : x.regs = (prepare w bound e q).regs) : PreprocessRegisters m w n bound x :=
  (prepared_registers e q).toPreprocessRegisters.frame hr

theorem prepared_preprocess_memory {m w n bound : ℕ} (e : Sticker 1 ≃ Fin n) (q : State m)
    (mem : ℕ → ℕ)
    (hf : ∀ a, (a < headerBase m ∨ (selectLayout m w n bound).keys ≤ a) →
      a < outputBase m w n bound → mem a = (prepare w bound e q).mem a) :
    InputMemory w bound e q mem :=
  preprocess_memory_frame (prepared_memory e q) hf

/-- The odd program solves from the encoded input coloring, with explicit preprocessing
packets and an encoded ordinary move stream in its output. -/
theorem exec_prepared_input {m w n bound : Nat} (e : Sticker 1 ≃ Fin n)
    (hw : 0 < w) (hwm : w ≤ m) (hlog₁ : Nat.log 2 (m + 1) + 1 ≤ 4 * w)
    (hlog₂ : w ≤ Nat.log2 (m + 1)) (hb : exceptionalConstant ≤ bound)
    (scramble : List (Move m)) :
    let x := prepare w bound e (execute scramble solved)
    ∃ y, ExecWithin (wordWidth m w n bound) code x y (time m bound) ∧
      let prep := packetWord m w n bound y
      let q := execute prep (execute scramble solved)
      let rest := Cube.permnet61SortedPlan w (restrict q)
      execute (prep ++ rest.map includeMove) (execute scramble solved) = solved ∧
      prep.length ≤ bound * (m + 1) ∧
      Block.HoldsList (outputBase m w n bound) (rest.map Cube.ColumnTurnsRAM.encodeMove) y.mem ∧
      (y.comap solveBank |>.comap ReplayAndSolveRAM.centerBank).regs Cube.CenterStageRAM.output =
        outputBase m w n bound + rest.length :=
  exec e hw hwm hlog₁ hlog₂ hb scramble _ (prepared_registers e _) (prepared_memory e _)

/-- Run the odd preprocessing prefix and retain its corrected ordinary orbit colors. -/
theorem exec_preprocess_input {m w n bound : Nat} (e : Sticker 1 ≃ Fin n)
    (hb : exceptionalConstant ≤ bound) (scramble : List (Move m)) :
    let x := prepare w bound e (execute scramble solved)
    ∃ z, ExecWithin (wordWidth m w n bound) preprocessCode x z (preprocessingTime m bound) ∧
      let prep := packetWord m w n bound z
      prep.length ≤ bound * (m + 1) ∧
      Cube.CenterPlanRAM.InputColors 0 (restrict (execute (scramble ++ prep) solved)) z.mem ∧
      ∀ d : Fin (m + 1), ∀ s : Sticker m, d ≠ 0 → LocalSticker d s →
        execute (scramble ++ prep) solved s = solved s :=
  exec_preprocess e hb scramble _ (prepared_registers e _) (prepared_memory e _)

end Rubik.Cube.Odd.RawSolverRAM
