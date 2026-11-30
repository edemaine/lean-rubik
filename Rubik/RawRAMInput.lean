module

public import Rubik.RawSolverRAM
import Mathlib.Tactic

/-! Construct the concrete input for the raw-color RAM solver. -/

@[expose] public section

namespace Rubik.Cube.RawSolverRAM

open Cslib.WordRAM
open CenterSolverRAM (denseLayout headerBase headers headers_length)

def initialRegisters (m w n bound : ℕ) (r : Fin 123) : ℕ :=
  let l := selectLayout m w n bound
  let l' := replayLayout m w n bound 0
  if r = selectBank PreprocessSelectRAM.candidates then l.count
  else if r = selectBank PreprocessSelectRAM.depthCount then m
  else if r = selectBank PreprocessSelectRAM.tableSize then l.tableSize
  else if r = selectBank PreprocessSelectRAM.keys then l.keys
  else if r = selectBank PreprocessSelectRAM.table then l.table
  else if r = selectBank PreprocessSelectRAM.dest then l.dest
  else if r = selectBank PreprocessSelectRAM.winner then l.count
  else if r = replayBank CenterReplayPass.limit then m * m
  else if r = replayBank CenterReplayPass.side then m
  else if r = replayBank CenterReplayPass.ids then l'.ids
  else if r = replayBank CenterReplayPass.radix then l'.radix
  else if r = replayBank CenterReplayPass.table then l'.table
  else if r = replayBank CenterReplayPass.scratch then l'.scratch
  else if r = routeBank CenterStageRAM.cursor then headerBase m
  else if r = routeBank CenterStageRAM.one then 1
  else if r = routeBank CenterStageRAM.output then outputBase m w n bound
  else 0

/-- The replay table has two adjacent rows per triple of packet identifiers,
one for each order of the local corrections. -/
def replayEntry (r bound address : ℕ) : ℕ :=
  let q := address / 48
  let k : Fin 24 := ⟨address % 24, Nat.mod_lt _ (by decide)⟩
  (CenterReplayRAM.sourceSlot
    (CenterReplayPass.replayWord bound (q / r / r) (q / r % r) (q % r) (decide (24 ≤ address % 48))) k).val

theorem replayEntry_eq {l : CenterReplayPass.Layout} {bound a b : ℕ} (f : Bool) (k : Fin 24)
    (ha : a < l.radix) (hb : b < l.radix) :
    replayEntry l.radix bound (CenterReplayPass.replayAddress l a b f + k.val - l.table) =
      (CenterReplayRAM.sourceSlot (CenterReplayPass.replayWord bound l.prefixID a b f) k).val := by
  let i := l.prefixID
  let r := l.radix
  let p := i * r + a
  let q := p * r + b
  let offset := (if f then 24 else 0) + k.val
  let address := q * 48 + offset
  have hpos : 0 < r := Nat.zero_lt_of_lt ha
  have hk := k.isLt
  change replayEntry r bound (l.table + q * 48 + (if f then 24 else 0) + k.val - l.table) = _
  rw [show l.table + q * 48 + (if f then 24 else 0) + k.val - l.table = address by
    dsimp [address, offset]; omega]
  have hq : address / 48 = q := by cases f <;> simp [address, offset] <;> omega
  have hmod : address % 24 = k.val := by cases f <;> simp [address, offset] <;> omega
  have hf : decide (24 ≤ address % 48) = f := by cases f <;> simp [address, offset] <;> omega
  have hbdiv : q / r = p := by
    change (p * r + b) / r = p
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hb, zero_add]
  have hbmod : q % r = b := by
    change (p * r + b) % r = b
    calc
      _ = b % r := by simp [Nat.add_mod]
      _ = b := Nat.mod_eq_of_lt hb
  have hadiv : p / r = i := by
    change (i * r + a) / r = i
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt ha, zero_add]
  have hamod : p % r = a := by
    change (i * r + a) % r = a
    calc
      _ = a % r := by simp [Nat.add_mod]
      _ = a := Nat.mod_eq_of_lt ha
  simp only [replayEntry, hmod, hf, hq, hbdiv, hbmod, hadiv, hamod, Fin.eta]
  rfl

def initialMemory {m n : ℕ} (w bound : ℕ) (e : Sticker 1 ≃ Fin n) (q : State m) (a : ℕ) : ℕ :=
  let l := selectLayout m w n bound
  let l' := replayLayout m w n bound 0
  if a < l.keys then CenterSolverRAM.denseMemory w q a
  else if a < l.table then
    if h : a - l.keys < m then PreprocessTable.colorKey e (refColors (Fin.succ ⟨a - l.keys, h⟩) q)
    else 0
  else if a < l.dest then
    let z := a - l.table
    PreprocessTable.entry e bound (z / l.tableSize) (z % l.tableSize)
  else if l'.table ≤ a ∧ a < l'.scratch then
    replayEntry l'.radix bound (a - l'.table)
  else 0

def prepare {m n : ℕ} (w bound : ℕ) (e : Sticker 1 ≃ Fin n) (q : State m) : Data 123 :=
  ⟨initialRegisters m w n bound, initialMemory w bound e q⟩

theorem prepared_registers {m w n bound : ℕ} (e : Sticker 1 ≃ Fin n) (q : State m) :
    InputRegisters m w n bound (prepare w bound e q) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    rfl

theorem InputRegisters.frame_registers {m w n bound : ℕ} {x y : Data 123}
    (h : InputRegisters m w n bound x) (he : y.regs = x.regs) :
    InputRegisters m w n bound y := by
  rcases x with ⟨r, mem⟩
  rcases y with ⟨s, memory⟩
  change s = r at he
  subst s
  obtain ⟨sel, h1, h2, rep, h3, h4, h5, h6⟩ := h
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sel
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := rep
  exact ⟨⟨r1, r2, r3, r4, r5, r6⟩, h1, h2, ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩, h3, h4, h5, h6⟩

private theorem key_bounds {m w n bound : ℕ} :
    headerBase m ≤ (denseLayout m w).masks ∧
    (denseLayout m w).masks ≤ (denseLayout m w).table ∧
    (denseLayout m w).table < (selectLayout m w n bound).keys := by
  dsimp [denseLayout, selectLayout, CenterSolverRAM.outputBase]
  omega

private theorem memory_below_keys {m w n bound : ℕ} (e : Sticker 1 ≃ Fin n) (q : State m) {a : ℕ}
    (ha : a < (selectLayout m w n bound).keys) :
    (prepare w bound e q).mem a = (CenterSolverRAM.prepare w q).mem a := by
  change initialMemory w bound e q a = CenterSolverRAM.denseMemory w q a
  simp only [initialMemory, ha, ite_true]

set_option maxHeartbeats 1600000 in
theorem prepared_memory {m w n bound : ℕ} (e : Sticker 1 ≃ Fin n) (q : State m) :
    InputMemory w bound e q (prepare w bound e q).mem := by
  let l := selectLayout m w n bound
  let l' := replayLayout m w n bound 0
  let p := denseLayout m w
  have hkeys : headerBase m < l.keys := by
    obtain ⟨h, h', ht⟩ := key_bounds (m := m) (w := w) (n := n) (bound := bound)
    exact (h.trans h').trans_lt ht
  have hTable : l.table = l.keys + m := rfl
  have hDest : l.dest = l.table + l.count * l.tableSize := rfl
  have hReplay : l'.table = l.dest + m := rfl
  have hsize : 0 < l.tableSize := Nat.pow_pos (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj k
    have hk := k.isLt
    have he : 0 + 24 * j + k.val < l.keys := by
      have hh : headerBase m = 24 * (m * m) := rfl
      omega
    rw [memory_below_keys (w := w) (bound := bound) e q he]
    exact CenterSolverRAM.prepared_colors w q j hj k
  · intro j
    have hj := j.isLt
    change initialMemory w bound e q (l.keys + j.val) = _
    unfold initialMemory
    rw [ite_eq_right (by omega : ¬l.keys + j.val < l.keys), ite_eq_left (by omega : l.keys + j.val < l.table)]
    change (if h : l.keys + j.val - l.keys < m then
      PreprocessTable.colorKey e (refColors (Fin.succ ⟨l.keys + j.val - l.keys, h⟩) q)
      else 0) = _
    simp only [Nat.add_sub_cancel_left, dite_eq_left hj, Fin.eta]
  · change ∀ i < l.count, ∀ k < 6 ^ n, (prepare w bound e q).mem (l.table + i * l.tableSize + k) =
      PreprocessTable.entry e bound i k
    intro i hi k hk
    let a := l.table + i * l.tableSize + k
    have hk' : k < l.tableSize := hk
    have ha : a < l.dest := by
      have hmul := Nat.mul_le_mul_right l.tableSize hi
      rw [Nat.succ_mul] at hmul
      dsimp [a]
      omega
    have ht : l.keys ≤ l.table := by omega
    change initialMemory w bound e q a = _
    unfold initialMemory
    rw [ite_eq_right (by dsimp [a]; omega : ¬ a < l.keys),
      ite_eq_right (by dsimp [a]; omega : ¬a < l.table), ite_eq_left ha]
    rw [show a - l.table = i * l.tableSize + k by dsimp [a]; omega]
    have hq : (i * l.tableSize + k) / l.tableSize = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hsize, Nat.div_eq_of_lt hk', zero_add]
    have hr : (i * l.tableSize + k) % l.tableSize = k := by
      calc
        _ = k % l.tableSize := by simp [Nat.add_mod]
        _ = k := Nat.mod_eq_of_lt hk'
    change PreprocessTable.entry e bound ((i * l.tableSize + k) / l.tableSize)
      ((i * l.tableSize + k) % l.tableSize) = _
    rw [hq, hr]
  · intro i hi a ha b hb f k
    let lᵢ := replayLayout m w n bound i
    let row := CenterReplayPass.replayAddress lᵢ a b f
    let address := row + k.val
    have hrow : l'.table ≤ row := by
      unfold row CenterReplayPass.replayAddress
      have he : l'.table = lᵢ.table := rfl
      omega
    have hs : address < l'.scratch := by
      have hw : CenterReplayPass.Valid (wordWidth m w n bound) lᵢ := replay_valid hi
      have hEnd := (CenterReplayPass.replayAddress_end hw ha hb f).trans hw.scratch
      have he : lᵢ.scratch = l'.scratch := rfl
      have hk := k.isLt
      dsimp [address, row] at *
      omega
    have hd : l.table ≤ l.dest := by omega
    have hkt : l.keys ≤ l.table := by omega
    change initialMemory w bound e q address = _
    unfold initialMemory
    -- The entire replay table is above the selection table and packet array.
    rw [ite_eq_right (by dsimp [address]; omega : ¬address < l.keys),
      ite_eq_right (by dsimp [address]; omega : ¬address < l.table),
      ite_eq_right (by dsimp [address]; omega : ¬address < l.dest),
      ite_eq_left (show l'.table ≤ address ∧ address < l'.scratch from ⟨by dsimp [address]; omega, hs⟩)]
    exact replayEntry_eq (l := lᵢ) f k ha hb
  · intro j
    have hj : j.val < 61 * CenterSolverRAM.Params.headerSpan p :=
      j.isLt.trans_eq (headers_length p 0 (headerBase m) 61)
    have he : headerBase m + 61 * CenterSolverRAM.Params.headerSpan p = p.masks := rfl
    have hlt : headerBase m + j.val < p.masks := by omega
    obtain ⟨_, hmt, htk⟩ := key_bounds (m := m) (w := w) (n := n) (bound := bound)
    change (prepare w bound e q).mem (headerBase m + j.val) = _
    rw [memory_below_keys e q (hlt.trans_le (hmt.trans htk.le))]
    exact CenterSolverRAM.prepared_headers w q j
  · intro k hk
    rw [memory_below_keys e q (Nat.add_lt_add_left hk _)]
    exact CenterSolverRAM.prepared_table w q k hk

theorem colors_below_output (m w n bound : ℕ) : 24 * (m * m) ≤ outputBase m w n bound := by
  change headerBase m ≤ _
  obtain ⟨h, h', h''⟩ := key_bounds (m := m) (w := w) (n := n) (bound := bound)
  have hx := (h.trans h').trans h''.le
  unfold outputBase replayLayout at *
  dsimp [selectLayout] at hx ⊢
  omega

theorem outputBase_fits (m w n bound : ℕ) : Fits (wordWidth m w n bound) (outputBase m w n bound) := by
  have hPos : wordLimit m w n bound ≠ 0 := by dsimp [wordLimit, constantWords]; omega
  have hFit : Fits (wordWidth m w n bound) (wordLimit m w n bound) :=
    (Nat.log2_lt hPos).mp (Nat.lt_succ_self _)
  apply hFit.of_le
  rw [outputBase_eq]
  unfold wordLimit CenterSolverRAM.wordLimit
  omega

/-- The raw replay leaves the legacy center headers outside its input
contract. Only the colors and cells at or above the key base are read. -/
theorem PreprocessMemory.frame {m w n bound : ℕ} {e : Sticker 1 ≃ Fin n} {q : State m}
    {mem memory : ℕ → ℕ} (h : PreprocessMemory w bound e q mem)
    (hf : ∀ a, (a < headerBase m ∨ (selectLayout m w n bound).keys ≤ a) →
      a < outputBase m w n bound → memory a = mem a) :
    PreprocessMemory w bound e q memory := by
  let l := selectLayout m w n bound
  let r := replayLayout m w n bound 0
  let limit := outputBase m w n bound
  have hk : l.keys + m = l.table := rfl
  have ht : l.table + l.count * l.tableSize = l.dest := rfl
  have hr : l.dest + m = r.table := rfl
  have hs : r.table + 48 * (l.count * r.radix * r.radix) = r.scratch := rfl
  have hlimit : r.scratch + 24 = limit := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj i
    have hi := i.isLt
    have he : 0 + 24 * j + i.val < headerBase m := by unfold headerBase; omega
    rw [hf _ (.inl he) (he.trans_le (colors_below_output m w n bound))]
    exact h.colors j hj i
  · intro j
    change memory (l.keys + j.val) = _
    rw [hf _ (.inr (Nat.le_add_right ..)) (show l.keys + j.val < limit by have := j.isLt; omega)]
    exact h.keys j
  · change ∀ i < l.count, ∀ k < 6 ^ n, memory (l.table + i * l.tableSize + k) = _
    intro i hi k hk'
    have hmul := Nat.mul_le_mul_right l.tableSize hi
    rw [Nat.succ_mul] at hmul
    change k < l.tableSize at hk'
    rw [hf _ (.inr (by change l.keys ≤ l.table + i * l.tableSize + k; omega))
      (show l.table + i * l.tableSize + k < limit by omega)]
    exact h.selection i hi k hk'
  · intro i hi a ha b hb f k
    let row := replayLayout m w n bound i
    have hv : CenterReplayPass.Valid (wordWidth m w n bound) row := replay_valid hi
    have he : CenterReplayPass.replayAddress row a b f + 24 ≤ r.scratch :=
      (CenterReplayPass.replayAddress_end hv ha hb f).trans hv.scratch
    have hlo : l.keys ≤ row.table := by change l.keys ≤ r.table; omega
    have hp : row.table ≤ CenterReplayPass.replayAddress row a b f := by
      unfold CenterReplayPass.replayAddress
      split <;> omega
    have hk' := k.isLt
    rw [hf _ (.inr (hlo.trans (hp.trans (Nat.le_add_right ..))))
      (by change CenterReplayPass.replayAddress row a b f + k.val < limit; omega)]
    exact h.replay i hi a ha b hb f k

theorem InputMemory.frame_below {m w n bound : ℕ} {e : Sticker 1 ≃ Fin n} {q : State m}
    {mem memory : ℕ → ℕ} (h : InputMemory w bound e q mem)
    (hf : ∀ a < outputBase m w n bound, memory a = mem a) : InputMemory w bound e q memory := by
  let l := selectLayout m w n bound
  let r := replayLayout m w n bound 0
  let p := denseLayout m w
  let limit := outputBase m w n bound
  have hk : l.keys + m = l.table := rfl
  have ht : l.table + l.count * l.tableSize = l.dest := rfl
  have hr : l.dest + m = r.table := rfl
  have hs : r.table + 48 * (l.count * r.radix * r.radix) = r.scratch := rfl
  have hlimit : r.scratch + 24 = limit := rfl
  obtain ⟨hhead, hmask, hroute⟩ := key_bounds (m := m) (w := w) (n := n) (bound := bound)
  change p.masks ≤ p.table at hmask
  change p.table < l.keys at hroute
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj i
    have hi := i.isLt
    rw [hf _ (by have := colors_below_output m w n bound; omega)]
    exact h.colors j hj i
  · intro j
    change memory (l.keys + j.val) = _
    rw [hf _ (show l.keys + j.val < limit by have := j.isLt; omega)]
    exact h.keys j
  · change ∀ i < l.count, ∀ k < 6 ^ n, memory (l.table + i * l.tableSize + k) = _
    intro i hi k hk'
    have hmul := Nat.mul_le_mul_right l.tableSize hi
    rw [Nat.succ_mul] at hmul
    change k < l.tableSize at hk'
    rw [hf _ (show l.table + i * l.tableSize + k < limit by omega)]
    exact h.selection i hi k hk'
  · intro i hi a ha b hb f k
    let row := replayLayout m w n bound i
    have hv : CenterReplayPass.Valid (wordWidth m w n bound) row := replay_valid hi
    have he : CenterReplayPass.replayAddress row a b f + 24 ≤ r.scratch :=
      (CenterReplayPass.replayAddress_end hv ha hb f).trans hv.scratch
    have hk' := k.isLt
    rw [hf _ (by change CenterReplayPass.replayAddress row a b f + k.val < limit; omega)]
    exact h.replay i hi a ha b hb f k
  · apply h.headers.frame
    intro a _ ha
    rw [headers_length] at ha
    have he : headerBase m + 61 * CenterSolverRAM.Params.headerSpan p = p.masks := rfl
    exact hf a (by change a < limit; change a < headerBase m + 61 * CenterSolverRAM.Params.headerSpan p at ha; omega)
  · intro i hi
    have he : p.table + 6 ^ 24 = l.keys := rfl
    change memory (p.table + i) = _
    rw [hf _ (show p.table + i < limit by omega)]
    exact h.routing i hi

/-- Solve from an actual reachable sticker coloring with a fully specified
initial register assignment and read-only lookup tables. -/
theorem exec_prepared_input {m w n bound : ℕ} (e : Sticker 1 ≃ Fin n)
    (hw : 0 < w) (hwm : w ≤ m) (hlog₁ : Nat.log 2 (m + 1) + 1 ≤ 4 * w)
    (hlog₂ : w ≤ Nat.log2 (m + 1)) (hb : exceptionalConstant ≤ bound)
    (scramble : List (Move m)) :
    let x := prepare w bound e (execute scramble solved)
    ∃ y, ExecWithin (wordWidth m w n bound) code x y (time m bound) ∧
      let pre := packetWord m w n bound y
      let rest := permnet61SortedPlan w (execute pre (execute scramble solved))
      Solves (pre ++ rest) (execute scramble solved) ∧
      pre.length ≤ bound * (m + 1) ∧
      Block.HoldsList (outputBase m w n bound) (rest.map ColumnTurnsRAM.encodeMove) y.mem ∧
      (y.comap routeBank).regs CenterStageRAM.output = outputBase m w n bound + rest.length :=
  exec e hw hwm hlog₁ hlog₂ hb scramble _ (prepared_registers e _) (prepared_memory e _)

/-- Run the preprocessing prefix from the reachable input coloring. -/
theorem exec_preprocess_input {m w n bound : ℕ} (e : Sticker 1 ≃ Fin n)
    (hb : exceptionalConstant ≤ bound) (scramble : List (Move m)) :
    let x := prepare w bound e (execute scramble solved)
    ∃ z, ExecWithin (wordWidth m w n bound) preprocessCode x z (preprocessingTime m bound) ∧
      Preprocessed m w n bound scramble x z :=
  exec_preprocess e hb scramble _ (prepared_registers e _) (prepared_memory e _)

end Rubik.Cube.RawSolverRAM
