module

public import Rubik.CenterRAMLayout
public import Rubik.CenterReplayPass
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! A single word-RAM program from raw color keys and the raw center grid
to a bounded packet prefix followed by the emitted physical turns. -/

@[expose] public section

namespace Rubik.Cube.RawSolverRAM

open Cslib.WordRAM
open CenterSolverRAM (denseLayout headerBase headers headers_length perStageCapacity auxiliaryWords)

def selectBank (r : Fin 18) : Fin 123 := Fin.castLE (by decide) r
def replayBank (r : Fin 23) : Fin 123 := ⟨18 + r.val, by have h := r.isLt; omega⟩
def routeBank (r : Fin 82) : Fin 123 := Fin.natAdd 41 r

private theorem selectBank_injective : Function.Injective selectBank := Fin.castLE_injective (by decide)
private theorem replayBank_injective : Function.Injective replayBank := by
  intro a b h
  have he := congrArg Fin.val h
  change 18 + a.val = 18 + b.val at he
  exact Fin.ext (by omega)
private theorem routeBank_injective : Function.Injective routeBank := by
  intro a b h
  have he := congrArg Fin.val h
  change 41 + a.val = 41 + b.val at he
  exact Fin.ext (by omega)

def passPrefix : Code .standard 123 :=
  .op (.copy (replayBank CenterReplayPass.prefixID) (selectBank PreprocessSelectRAM.winner))

def preprocessCode : Code .standard 123 :=
  .seq (PreprocessSelectRAM.code.rename selectBank)
    (.seq passPrefix (CenterReplayPass.code.rename replayBank))

def code : Code .standard 123 :=
  .seq preprocessCode (CenterSolverRAM.code.rename routeBank)

theorem preprocessCode_width_independent : ¬preprocessCode.ReadsWidth := by decide

def selectLayout (m w n bound : ℕ) : PreprocessSelectRAM.Layout :=
  let keys := CenterSolverRAM.outputBase m w
  let count := (PreprocessTable.prefixes bound).length
  let size := 6 ^ n
  ⟨count, m, size, keys, keys + m, keys + m + count * size⟩

def replayLayout (m w n bound prefixID : ℕ) : CenterReplayPass.Layout :=
  let sel := selectLayout m w n bound
  let radix := (referenceWords bound).length + 1
  let table := sel.dest + m
  ⟨m, 0, sel.dest, prefixID, sel.count, radix, table,
    table + 48 * (sel.count * radix * radix)⟩

def outputBase (m w n bound : ℕ) : ℕ := (replayLayout m w n bound 0).scratch + 24

def constantWords (n bound : ℕ) : ℕ :=
  let count := (PreprocessTable.prefixes bound).length
  let radix := (referenceWords bound).length + 1
  count * 6 ^ n + 48 * (count * radix * radix) + 65

theorem outputBase_eq (m w n bound : ℕ) :
    outputBase m w n bound =
      CenterSolverRAM.outputBase m w + 2 * m + (constantWords n bound - 41) := by
  unfold outputBase replayLayout selectLayout constantWords
  dsimp
  omega

def wordLimit (m w n bound : ℕ) : ℕ :=
  CenterSolverRAM.wordLimit m w + 2 * m + constantWords n bound

def wordWidth (m w n bound : ℕ) : ℕ := (wordLimit m w n bound).log2 + 1

def preprocessingTime (m bound : ℕ) : ℕ :=
  (PreprocessTable.prefixes bound).length * (12 * m + 17) + 12 * m + 17 + 497 * (m * m)

def time (m bound : ℕ) : ℕ := preprocessingTime m bound + 276819 * m ^ 2

/-- Registers containing dimensions and static layout parameters. -/
structure InputRegisters (m w n bound : ℕ) (x : Data 123) : Prop where
  select : PreprocessSelectRAM.Registers (selectLayout m w n bound) (x.comap selectBank)
  candidate : (x.comap selectBank).regs PreprocessSelectRAM.candidate = 0
  winner : (x.comap selectBank).regs PreprocessSelectRAM.winner = (selectLayout m w n bound).count
  replay : CenterReplayPass.Registers (replayLayout m w n bound 0) (x.comap replayBank)
  replayStart : (x.comap replayBank).regs CenterReplayPass.cursor = 0
  routeStart : (x.comap routeBank).regs CenterStageRAM.cursor = headerBase m
  routeOne : (x.comap routeBank).regs CenterStageRAM.one = 1
  routeOutput : (x.comap routeBank).regs CenterStageRAM.output = outputBase m w n bound

/-- The input encoding stores one fixed-size key per depth and the raw center
colors. Headers and lookup tables depend only on size parameters and the
chosen finite reference enumeration. -/
structure InputMemory {m n : ℕ} (w bound : ℕ) (e : Sticker 1 ≃ Fin n)
    (q : State m) (mem : ℕ → ℕ) : Prop where
  colors : CenterPlanRAM.InputColors 0 q mem
  keys : ∀ j : Fin m, mem ((selectLayout m w n bound).keys + j.val) =
    PreprocessTable.colorKey e (refColors j.succ q)
  selection : let l := selectLayout m w n bound
    ∀ i < l.count, ∀ k < 6 ^ n, mem (l.table + i * l.tableSize + k) =
      PreprocessTable.entry e bound i k
  replay : ∀ i < (selectLayout m w n bound).count,
    CenterReplayPass.Table (replayLayout m w n bound i) bound mem
  headers : Block.HoldsList (headerBase m) (headers (denseLayout m w) 0 (headerBase m) 61) mem
  routing : ∀ k < 6 ^ 24, mem ((denseLayout m w).table + k) = orbitRoutingTable k

/-- The exceptional preprocessing itself reads only colors, local keys,
and the two fixed packet tables. -/
structure PreprocessMemory {m n : ℕ} (w bound : ℕ) (e : Sticker 1 ≃ Fin n)
    (q : State m) (mem : ℕ → ℕ) : Prop where
  colors : CenterPlanRAM.InputColors 0 q mem
  keys : ∀ j : Fin m, mem ((selectLayout m w n bound).keys + j.val) =
    PreprocessTable.colorKey e (refColors j.succ q)
  selection : let l := selectLayout m w n bound
    ∀ i < l.count, ∀ k < 6 ^ n, mem (l.table + i * l.tableSize + k) =
      PreprocessTable.entry e bound i k
  replay : ∀ i < (selectLayout m w n bound).count,
    CenterReplayPass.Table (replayLayout m w n bound i) bound mem

theorem InputMemory.preprocess {m n w bound : ℕ} {e : Sticker 1 ≃ Fin n} {q : State m}
    {mem : ℕ → ℕ} (h : InputMemory w bound e q mem) : PreprocessMemory w bound e q mem :=
  ⟨h.colors, h.keys, h.selection, h.replay⟩

/-- Interpret the RAM output as bounded packets followed by physical moves. -/
def packetWord (m w n bound : ℕ) (x : Data 123) : List (Move m) :=
  let l := selectLayout m w n bound
  let pre := PreprocessTable.outerPacket bound (x.regs (selectBank PreprocessSelectRAM.winner))
  let blocks := fun a : Fin m => PreprocessTable.correction bound (x.mem (l.dest + a.val))
  localPreprocess (depthWord 0 pre) fun a => depthWord a.succ (blocks a)

private theorem limit_fits (m w n bound : ℕ) : Fits (wordWidth m w n bound) (wordLimit m w n bound) := by
  apply (Nat.log2_lt ?_).mp (Nat.lt_succ_self _)
  dsimp [wordLimit, constantWords]
  omega

private theorem width_le (m w n bound : ℕ) :
    CenterSolverRAM.wordWidth m w ≤ wordWidth m w n bound := by
  unfold wordWidth CenterSolverRAM.wordWidth
  apply Nat.succ_le_succ
  have h₁ : CenterSolverRAM.wordLimit m w ≠ 0 := by
    unfold CenterSolverRAM.wordLimit
    omega
  have h₂ : wordLimit m w n bound ≠ 0 := by dsimp [wordLimit, constantWords]; omega
  exact (Nat.le_log2 h₂).mpr ((Nat.log2_self_le h₁).trans (by unfold wordLimit; omega))

private theorem visible_range (m w : ℕ) : headerBase m ≤ (denseLayout m w).masks ∧
    (denseLayout m w).masks ≤ (denseLayout m w).table := by
  unfold denseLayout
  dsimp
  omega

private theorem route_fit (m w n bound : ℕ) :
    Fits (wordWidth m w n bound) (outputBase m w n bound + 61 * perStageCapacity (denseLayout m w)) := by
  apply (limit_fits m w n bound).of_le
  rw [outputBase_eq]
  unfold wordLimit CenterSolverRAM.wordLimit
  omega

theorem replay_valid {m w n bound i : ℕ} (hi : i < (selectLayout m w n bound).count) :
    CenterReplayPass.Valid (wordWidth m w n bound) (replayLayout m w n bound i) := by
  have hv := visible_range m w
  refine ⟨?_, ?_, ?_, hi, Nat.succ_pos _, ?_⟩
  · simp only [CenterReplayPass.colorEnd, replayLayout, zero_add]
    change headerBase m ≤ (selectLayout m w n bound).dest
    dsimp [selectLayout, CenterSolverRAM.outputBase]
    omega
  · rfl
  · rfl
  · exact (route_fit m w n bound).of_le (Nat.le_add_right ..)

private theorem select_before_replay (a : Fin 18) (b : Fin 23) :
    selectBank a ≠ replayBank b := by
  intro h
  have he := congrArg Fin.val h
  change a.val = 18 + b.val at he
  omega

private theorem select_before_route (a : Fin 18) (b : Fin 82) :
    selectBank a ≠ routeBank b := by
  intro h
  have he := congrArg Fin.val h
  change a.val = 41 + b.val at he
  omega

private theorem replay_before_route (a : Fin 23) (b : Fin 82) :
    replayBank a ≠ routeBank b := by
  intro h
  have he := congrArg Fin.val h
  change 18 + a.val = 41 + b.val at he
  omega

private theorem below_keys {m w n bound a : ℕ} (ha : a < CenterSolverRAM.outputBase m w) :
    a < (selectLayout m w n bound).dest ∧
    a < (replayLayout m w n bound 0).scratch := by
  dsimp [replayLayout, selectLayout]
  omega

/-- The preprocessing prefix leaves the corrected orbit colors in the input region
and retains the bounded packets that produced them. -/
structure Preprocessed (m w n bound : ℕ) (scramble : List (Move m)) (x z : Data 123) : Prop where
  prefixLength : (packetWord m w n bound z).length ≤ bound * (m + 1)
  colors : CenterPlanRAM.InputColors 0 (execute (scramble ++ packetWord m w n bound z) solved) z.mem
  exceptional : ∀ (j : Fin m) (s : Sticker m), OneDepth j.succ s →
    execute (scramble ++ packetWord m w n bound z) solved s = solved s
  routeRegisters : ∀ r : Fin 82, (z.comap routeBank).regs r = (x.comap routeBank).regs r
  routeMemory : ∀ a, headerBase m ≤ a → a < CenterSolverRAM.outputBase m w → z.mem a = x.mem a
  upperMemory : ∀ a, outputBase m w n bound ≤ a → z.mem a = x.mem a

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
/-- Run the preprocessing packets and replay their effects without invoking a center solver. -/
theorem exec_preprocess_core {m w n bound : ℕ} (e : Sticker 1 ≃ Fin n)
    (hb : exceptionalConstant ≤ bound) (scramble : List (Move m)) (x : Data 123)
    (hr : InputRegisters m w n bound x)
    (hm : PreprocessMemory w bound e (execute scramble solved) x.mem) :
    ∃ z, ExecWithin (wordWidth m w n bound) preprocessCode x z (preprocessingTime m bound) ∧
      Preprocessed m w n bound scramble x z := by
  let l := selectLayout m w n bound
  let W := wordWidth m w n bound
  let p := denseLayout m w
  let q := execute scramble solved
  have hvisible := visible_range m w
  have hspace : l.table + l.count * l.tableSize ≤ l.dest := le_rfl
  have hkeys : l.keys + l.depthCount ≤ l.dest := Nat.le_add_right .. 
  have hselFit : Fits W (l.dest + l.depthCount) := (route_fit m w n bound).of_le (by
    change l.dest + m ≤ outputBase m w n bound + 61 * perStageCapacity p
    unfold outputBase replayLayout
    change l.dest + m ≤ l.dest + m + _ + 24 + _
    omega)
  have hcountFit : Fits W l.count := hselFit.of_le (by
    have ho := Nat.le_mul_of_pos_right l.count (Nat.pow_pos (by decide : 0 < 6) (n := n))
    change l.count ≤ l.dest + l.depthCount
    change l.count ≤ l.count * l.tableSize at ho
    exact ho.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..)))
  obtain ⟨u, hu, ⟨hprep, hi, huv, huFrame⟩, huRegs⟩ := ExecWithin.rename_post selectBank_injective
    (PreprocessTable.exec e l (x.comap selectBank) hr.select hr.candidate hr.winner
      rfl rfl rfl hkeys hspace hselFit hcountFit scramble hb hm.keys hm.selection)
  dsimp only [Data.comap] at hi huv huFrame hprep
  let i := u.regs (selectBank PreprocessSelectRAM.winner)
  let l' := replayLayout m w n bound i
  have hids (a : ℕ) (ha : a < m) : u.mem (l'.ids + a) < l'.radix := by
    exact Nat.lt_succ_of_le (huv ⟨a, ha⟩).2
  have ht : CenterReplayPass.Table l' bound u.mem := by
    intro a ha b hb f k
    rw [huFrame _ (Or.inr ?_)]
    · exact hm.replay i hi a ha b hb f k
    · change l'.table ≤ CenterReplayPass.replayAddress l' a b f + k.val
      unfold CenterReplayPass.replayAddress
      omega
  have hcolorMem : CenterPlanRAM.InputColors l'.colors q u.mem := by
    intro j hj k
    have hk := k.isLt
    have hlt : 24 * j + k.val < CenterSolverRAM.outputBase m w := by
      have h := hvisible.1.trans hvisible.2
      unfold CenterSolverRAM.outputBase headerBase at *
      omega
    change u.mem (0 + 24 * j + k.val) = _
    rw [huFrame (0 + 24 * j + k.val) (Or.inl ((below_keys (m := m) (w := w) (n := n)
      (bound := bound) (by omega : 0 + 24 * j + k.val < _)).1))]
    exact hm.colors j hj k
  let v := u.set (replayBank CenterReplayPass.prefixID) i
  have hv : ExecWithin W passPrefix u v 1 := ExecWithin.copy
  have hconst (r : Fin 23) (hne : r ≠ CenterReplayPass.prefixID) :
      (v.comap replayBank).regs r = (x.comap replayBank).regs r := by
    change (Function.update u.regs (replayBank CenterReplayPass.prefixID) i) (replayBank r) = _
    rw [Function.update_of_ne (fun he => hne (replayBank_injective he))]
    exact huRegs _ (fun a => select_before_replay a r)
  have hre : CenterReplayPass.Registers l' (v.comap replayBank) := by
    obtain ⟨hle, hs, hc, hids, _, hrad, htab, hscr⟩ := hr.replay
    exact ⟨(hconst _ (by decide)).trans hle, (hconst _ (by decide)).trans hs,
      (hconst _ (by decide)).trans hc, (hconst _ (by decide)).trans hids,
      by simp [v, Data.comap, l', replayLayout],
      (hconst _ (by decide)).trans hrad, (hconst _ (by decide)).trans htab,
      (hconst _ (by decide)).trans hscr⟩
  have hstart : (v.comap replayBank).regs CenterReplayPass.cursor = 0 :=
    (hconst _ (by decide)).trans hr.replayStart
  obtain ⟨z, hz, ⟨hzColors, hzFrame⟩, hzRegs⟩ := ExecWithin.rename_post replayBank_injective
    (CenterReplayPass.exec_colors l' (replay_valid hi) q (v.comap replayBank) hre hstart ht hids hcolorMem hprep.2.2.1)
  let pre := packetWord m w n bound u
  have hprepack : pre.length ≤ bound * (m + 1) := by
    let blocks (a : Fin m) := PreprocessTable.correction bound (u.mem (l.dest + a.val))
    have hc := hprep.1
    have hd : ∀ a, (blocks a).length ≤ bound := hprep.2.1
    have hsum : ((List.finRange m).map (fun a => (blocks a).length)).sum ≤ m * bound := by
      simpa only [List.length_map, List.length_finRange, Nat.nsmul_eq_mul] using
        List.sum_le_length_nsmul ((List.finRange m).map (fun a => (blocks a).length)) bound (by
          intro a ha
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
          exact hd j)
    unfold pre packetWord localPreprocess
    simp only [List.length_append, List.length_flatMap, depthWord, List.length_map]
    rw [Nat.mul_succ, Nat.mul_comm bound m]
    exact (Nat.add_le_add hc hsum).trans_eq (Nat.add_comm ..)
  have hcat : execute (scramble ++ pre) solved = execute pre q := by
    unfold execute
    rw [eval_append]
    rfl
  have hrouteRegs (r : Fin 82) : (z.comap routeBank).regs r = (x.comap routeBank).regs r := by
    change z.regs (routeBank r) = x.regs (routeBank r)
    rw [hzRegs _ (fun a => replay_before_route a r)]
    change (Function.update u.regs (replayBank CenterReplayPass.prefixID) i) (routeBank r) = _
    rw [Function.update_of_ne (replay_before_route _ r).symm]
    exact huRegs _ (fun a => select_before_route a r)
  have hrouteMem (a : ℕ) (ha : headerBase m ≤ a) (hb : a < CenterSolverRAM.outputBase m w) :
      z.mem a = x.mem a := by
    have hb' := below_keys (n := n) (bound := bound) hb
    have hh : CenterReplayPass.colorEnd l' ≤ a := by simpa [l', replayLayout, CenterReplayPass.colorEnd, headerBase] using ha
    exact (hzFrame a (Or.inr hh) (Or.inl hb'.2)).trans (huFrame a (Or.inl hb'.1))
  have hpackets : packetWord m w n bound z = pre := by
    have hwinner : z.regs (selectBank PreprocessSelectRAM.winner) = i := by
      rw [hzRegs _ (fun a => (select_before_replay _ a).symm)]
      change (Function.update u.regs (replayBank CenterReplayPass.prefixID) i)
        (selectBank PreprocessSelectRAM.winner) = i
      rw [Function.update_of_ne (select_before_replay _ _)]
    unfold packetWord pre
    rw [hwinner]
    change localPreprocess (depthWord 0 (PreprocessTable.outerPacket bound i)) _ =
      localPreprocess (depthWord 0 (PreprocessTable.outerPacket bound i)) _
    congr 1
    funext a
    dsimp only
    apply congrArg (fun id => depthWord a.succ (PreprocessTable.correction bound id))
    apply hzFrame _ (Or.inr ?_) (Or.inl ?_)
    · have hh : headerBase m ≤ l.dest := hvisible.1.trans (hvisible.2.trans (by
        change p.table ≤ p.table + 6 ^ 24 + m + l.count * l.tableSize
        omega))
      have he : CenterReplayPass.colorEnd l' = headerBase m := by
        simp [l', replayLayout, CenterReplayPass.colorEnd, headerBase]
      rw [he]
      exact hh.trans (Nat.le_add_right ..)
    · change l.dest + a.val < l'.table + 48 * (l.count * l'.radix * l'.radix)
      have hh : l.dest + a.val < l'.table := Nat.add_lt_add_left a.isLt _
      exact hh.trans_le (Nat.le_add_right ..)
  have hfar (a : ℕ) (ha : outputBase m w n bound ≤ a) : z.mem a = x.mem a := by
    have hd : l.dest + l.depthCount ≤ l'.scratch + 24 := by
      change l.dest + m ≤ l.dest + m + _ + 24
      omega
    have hh : CenterReplayPass.colorEnd l' ≤ l.dest + l.depthCount := by
      have he : CenterReplayPass.colorEnd l' = headerBase m := by
        simp [l', replayLayout, CenterReplayPass.colorEnd, headerBase]
      rw [he]
      change headerBase m ≤ l.dest + m
      apply (hvisible.1.trans hvisible.2).trans
      change p.table ≤ p.table + 6 ^ 24 + m + l.count * l.tableSize + m
      omega
    exact (hzFrame a (.inr (hh.trans (hd.trans ha))) (.inr ha)).trans (huFrame a (.inr (hd.trans ha)))
  refine ⟨z, ?_, ⟨hpackets ▸ hprepack, ?_, ?_, hrouteRegs, hrouteMem, hfar⟩⟩
  · apply (hu.seq (hv.seq hz)).mono
    change l.count * (12 * m + 17) + 12 * m + 14 + (1 + (497 * (m * m) + 2)) ≤ preprocessingTime m bound
    unfold preprocessingTime
    change l.count * (12 * m + 17) + 12 * m + 14 + (1 + (497 * (m * m) + 2)) ≤
      l.count * (12 * m + 17) + 12 * m + 17 + 497 * (m * m)
    omega
  · rw [hpackets, hcat]
    exact hzColors
  · rw [hpackets, hcat]
    exact hprep.2.2.2

theorem exec_preprocess {m w n bound : ℕ} (e : Sticker 1 ≃ Fin n)
    (hb : exceptionalConstant ≤ bound) (scramble : List (Move m)) (x : Data 123)
    (hr : InputRegisters m w n bound x)
    (hm : InputMemory w bound e (execute scramble solved) x.mem) :
    ∃ z, ExecWithin (wordWidth m w n bound) preprocessCode x z (preprocessingTime m bound) ∧
      Preprocessed m w n bound scramble x z :=
  exec_preprocess_core e hb scramble x hr hm.preprocess

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
/-- One uniform program solves an even cube from its raw color encoding.
The output retains the selected local packet identifiers and appends the
encoded physical moves of the 61-stage center plan. -/
theorem exec {m w n bound : ℕ} (e : Sticker 1 ≃ Fin n)
    (hw : 0 < w) (hwm : w ≤ m) (hlog₁ : Nat.log 2 (m + 1) + 1 ≤ 4 * w)
    (hlog₂ : w ≤ Nat.log2 (m + 1)) (hb : exceptionalConstant ≤ bound)
    (scramble : List (Move m)) (x : Data 123) (hr : InputRegisters m w n bound x)
    (hm : InputMemory w bound e (execute scramble solved) x.mem) :
    ∃ y, ExecWithin (wordWidth m w n bound) code x y (time m bound) ∧
      let pre := packetWord m w n bound y
      let rest := permnet61SortedPlan w (execute pre (execute scramble solved))
      Solves (pre ++ rest) (execute scramble solved) ∧
      pre.length ≤ bound * (m + 1) ∧
      Block.HoldsList (outputBase m w n bound) (rest.map ColumnTurnsRAM.encodeMove) y.mem ∧
      (y.comap routeBank).regs CenterStageRAM.output = outputBase m w n bound + rest.length := by
  let l := selectLayout m w n bound
  let W := wordWidth m w n bound
  let p := denseLayout m w
  let q := execute scramble solved
  obtain ⟨z, hz, hprepared⟩ := exec_preprocess e hb scramble x hr hm
  let pre := packetWord m w n bound z
  have hcat : execute (scramble ++ pre) solved = execute pre q := by
    unfold execute
    rw [eval_append]
    rfl
  have hvisible := visible_range m w
  have hrouteRegs := hprepared.routeRegisters
  have hrouteMem := hprepared.routeMemory
  have hhead : Block.HoldsList ((z.comap routeBank).regs CenterStageRAM.cursor)
      (headers p 0 ((z.comap routeBank).regs CenterStageRAM.cursor) 61) (z.comap routeBank).mem := by
    rw [hrouteRegs, hr.routeStart]
    intro j
    have hj : j.val < 61 * CenterSolverRAM.Params.headerSpan p :=
      j.isLt.trans_eq (headers_length p 0 (headerBase m) 61)
    change z.mem (headerBase m + j.val) = _
    rw [hrouteMem _ (Nat.le_add_right ..)]
    · exact hm.headers j
    · change headerBase m + j.val < p.table + 6 ^ 24
      have he : headerBase m + 61 * CenterSolverRAM.Params.headerSpan p = p.masks := rfl
      have hlt : headerBase m + j.val < p.masks := by omega
      exact hlt.trans_le ((show p.masks ≤ p.table from hvisible.2).trans (Nat.le_add_right ..))
  have houtReg : (z.comap routeBank).regs CenterStageRAM.output = outputBase m w n bound :=
    (hrouteRegs _).trans hr.routeOutput
  have hword : CenterStageRAM.Valid W p := by
    obtain ⟨a, b, c, d, f, g, h, i, j⟩ := CenterSolverRAM.denseLayout_valid m w hw hwm
    have hwidth := width_le m w n bound
    exact ⟨a, b, c, d, f.mono hwidth, g.mono hwidth, h.mono hwidth, i.mono hwidth, j.mono hwidth⟩
  have hstageEntry : (z.comap routeBank).regs CenterStageRAM.cursor + 61 * CenterSolverRAM.Params.headerSpan p ≤
      p.masks := by rw [hrouteRegs, hr.routeStart]; rfl
  have hstageColors : CenterPlanRAM.InputColors p.colors (execute (scramble ++ pre) solved)
      (z.comap routeBank).mem := hprepared.colors
  have hstageTable (a : ℕ) (ha : a < 6 ^ 24) :
      (z.comap routeBank).mem (p.table + a) = orbitRoutingTable a := by
    rw [show (z.comap routeBank).mem = z.mem from rfl,
      hrouteMem _ (by omega) (Nat.add_lt_add_left ha _)]
    exact hm.routing a ha
  have houtDis : p.table + 6 ^ 24 ≤ (z.comap routeBank).regs CenterStageRAM.output := by
    rw [houtReg, outputBase_eq]
    exact Nat.le_add_right .. |>.trans (Nat.le_add_right ..)
  have hstageFit : Fits W ((z.comap routeBank).regs CenterStageRAM.output +
      61 * perStageCapacity p) := houtReg.symm ▸ route_fit m w n bound
  have hstagePrep := hprepared.exceptional
  obtain ⟨y, hy, ⟨hsolve, hyOut, hyLen, _, hyFrame⟩, hyRegs⟩ := ExecWithin.rename_post routeBank_injective
    (CenterSolverRAM.exec hword hlog₁ hlog₂ (scramble ++ pre) (z.comap routeBank)
      ((hrouteRegs _).trans hr.routeOne) hhead hstageEntry hstageColors hstageTable houtDis
      hstageFit hstagePrep)
  dsimp only [Data.comap] at hyFrame
  have hfinalWinner : y.regs (selectBank PreprocessSelectRAM.winner) =
      z.regs (selectBank PreprocessSelectRAM.winner) :=
    hyRegs _ (fun a => (select_before_route _ a).symm)
  have hfinalPacket (a : Fin m) : y.mem (l.dest + a.val) = z.mem (l.dest + a.val) := by
    have hIdLower : p.table ≤ l.dest := by
      change p.table ≤ p.table + 6 ^ 24 + m + l.count * l.tableSize
      omega
    have hIdUpper : l.dest + a.val < (replayLayout m w n bound 0).scratch :=
      (Nat.add_lt_add_left a.isLt l.dest).trans_le (Nat.le_add_right ..)
    have hbelow : l.dest + a.val < (z.comap routeBank).regs CenterStageRAM.output := by
      rw [houtReg]
      exact hIdUpper.trans_le (Nat.le_add_right ..)
    exact hyFrame (l.dest + a.val)
      ⟨Or.inr (hword.workspace_end.trans (hIdLower.trans (Nat.le_add_right ..))), Or.inl hbelow⟩
  have hfinalPre : packetWord m w n bound y = pre := by
    unfold packetWord pre
    rw [hfinalWinner]
    let key := z.regs (selectBank PreprocessSelectRAM.winner)
    change localPreprocess (depthWord 0 (PreprocessTable.outerPacket bound key)) _ =
      localPreprocess (depthWord 0 (PreprocessTable.outerPacket bound key)) _
    congr 1
    funext a
    dsimp only
    exact congrArg (fun id => depthWord a.succ (PreprocessTable.correction bound id)) (hfinalPacket a)
  refine ⟨y, hz.seq hy, ?_⟩
  · dsimp only
    rw [hfinalPre]
    change Solves (permnet61SortedPlan w (execute (scramble ++ pre) solved)) (execute (scramble ++ pre) solved) at hsolve
    change Block.HoldsList ((z.comap routeBank).regs CenterStageRAM.output)
      ((permnet61SortedPlan w (execute (scramble ++ pre) solved)).map ColumnTurnsRAM.encodeMove) y.mem at hyOut
    change (y.comap routeBank).regs CenterStageRAM.output = (z.comap routeBank).regs CenterStageRAM.output +
      (permnet61SortedPlan w (execute (scramble ++ pre) solved)).length at hyLen
    rw [hcat] at hsolve hyOut hyLen
    rw [houtReg] at hyOut hyLen
    refine ⟨?_, hprepared.prefixLength, hyOut, hyLen⟩
    unfold Solves execute at *
    rw [eval_append]
    exact hsolve

theorem time_le {m bound : ℕ} (hm : 0 < m) :
    time m bound ≤ (29 * (PreprocessTable.prefixes bound).length + 277345) * m ^ 2 := by
  have hm2 : m ≤ m ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hm
  have h1 : 1 ≤ m ^ 2 := hm.trans_le hm2
  have hpre := Nat.mul_le_mul_left (PreprocessTable.prefixes bound).length
    (show 12 * m + 17 ≤ 29 * m ^ 2 by omega)
  unfold time preprocessingTime
  rw [Nat.add_mul, Nat.mul_comm 29, Nat.mul_assoc]
  nlinarith only [hm2, h1, hpre]

end Rubik.Cube.RawSolverRAM
