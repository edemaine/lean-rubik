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
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, prepared_center e q, ?_⟩ <;> rfl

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
