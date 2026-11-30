module

public import Rubik.OddPacketSelectRAM
public import Rubik.OddReplayAndSolveRAM
import Mathlib.Tactic

/-! A single WordRAM program from the encoded colors of an odd cube to
its preprocessing packets and ordinary slice turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.RawSolverRAM

open Cslib.WordRAM
open Cube.CenterSolverRAM (denseLayout perStageCapacity)

def packetBank (r : Fin 31) : Fin 137 := Fin.castLE (by decide) r

def solveBank (r : Fin 105) : Fin 137 := ⟨31 + r.val, by have := r.isLt; omega⟩

private theorem packetBank_injective : Function.Injective packetBank :=
  Fin.castLE_injective (by decide)

private theorem solveBank_injective : Function.Injective solveBank := by
  intro a b h
  have eq := congrArg Fin.val h
  change 31 + a.val = 31 + b.val at eq
  exact Fin.ext (by omega)

private theorem packet_ne_solve (a : Fin 31) (b : Fin 105) : packetBank a ≠ solveBank b := by
  intro h
  have eq := congrArg Fin.val h
  change a.val = 31 + b.val at eq
  have := a.isLt
  omega

abbrev commonAddress : Fin 137 := 136

def loadCommon : Code .standard 137 :=
  .op (.load (solveBank (ReplayAndSolveRAM.replayBank Cube.CenterReplayPass.prefixID)) commonAddress)

def finishCode : Code .standard 137 :=
  .seq loadCommon (ReplayAndSolveRAM.code.rename solveBank)

def code : Code .standard 137 :=
  .seq (PacketSelectRAM.code.rename packetBank) finishCode

def selectLayout (m w n bound : Nat) : Cube.PreprocessSelectRAM.Layout :=
  let keys := Cube.CenterSolverRAM.outputBase m w
  let table := keys + m
  let count := (PreprocessTable.commonWords bound).length
  let tableSize := 6 ^ n
  ⟨count, m, tableSize, keys, table, table + count * tableSize + 1⟩

def translateLayout (m w n bound : Nat) : Cube.PreprocessLookupRAM.Layout :=
  let select := selectLayout m w n bound
  let keys := select.table + select.count * select.tableSize
  let table := select.dest + m
  let size := PacketSelectRAM.localCount bound + select.count
  ⟨m + 1, keys, table, size, table + size⟩

def replayLayout (m w n bound i : Nat) : Cube.CenterReplayPass.Layout :=
  let ids := (translateLayout m w n bound).dest + 1
  let table := ids + m
  let radix := (Cube.referenceWords bound).length + 1
  let count := (Cube.PreprocessTable.prefixes bound).length
  ⟨m, 0, ids, i, count, radix, table, table + 48 * (count * radix * radix)⟩

def outputBase (m w n bound : Nat) : Nat := (replayLayout m w n bound 0).scratch + 24

def wordLimit (m w n bound : Nat) : Nat :=
  Cube.CenterSolverRAM.wordLimit m w + outputBase m w n bound +
    61 * perStageCapacity (denseLayout m w) + 1

def wordWidth (m w n bound : Nat) : Nat := (wordLimit m w n bound).log2 + 1

def time (m bound : Nat) : Nat :=
  (PreprocessTable.commonWords bound).length * (12 * m + 17) + 24 * m + 30 +
    (1 + (497 * (m * m) + 2 + 276819 * m ^ 2))

theorem wordLimit_fits (m w n bound : Nat) : Fits (wordWidth m w n bound) (wordLimit m w n bound) := by
  apply (Nat.log2_lt (by unfold wordLimit; omega)).mp
  exact Nat.lt_succ_self _

private theorem centerWidth_le (m w n bound : Nat) :
    Cube.CenterSolverRAM.wordWidth m w ≤ wordWidth m w n bound := by
  unfold wordWidth Cube.CenterSolverRAM.wordWidth
  apply Nat.succ_le_succ
  have hc : Cube.CenterSolverRAM.wordLimit m w ≠ 0 := by
    unfold Cube.CenterSolverRAM.wordLimit
    omega
  have ha : wordLimit m w n bound ≠ 0 := by unfold wordLimit; omega
  exact (Nat.le_log2 ha).mpr (((Nat.le_log2 hc).mp le_rfl).trans (by unfold wordLimit; omega))

theorem replay_valid {m w n bound i : Nat} (hi : i < (Cube.PreprocessTable.prefixes bound).length) :
    Cube.CenterReplayPass.Valid (wordWidth m w n bound) (replayLayout m w n bound i) := by
  refine ⟨?_, le_rfl, le_rfl, hi, Nat.succ_pos _, (wordLimit_fits m w n bound).of_le ?_⟩
  · change 0 + 24 * (m * m) ≤ (replayLayout m w n bound i).ids
    rw [Nat.zero_add]
    unfold replayLayout translateLayout selectLayout Cube.CenterSolverRAM.outputBase denseLayout
    dsimp
    change Cube.CenterSolverRAM.headerBase m ≤ _
    omega
  · change outputBase m w n bound ≤ wordLimit m w n bound
    unfold wordLimit
    omega

structure PreprocessRegisters (m w n bound : Nat) (x : Data 137) : Prop where
  select : Cube.PreprocessSelectRAM.Registers (selectLayout m w n bound)
    ((x.comap packetBank).comap PacketSelectRAM.selectBank)
  candidate : ((x.comap packetBank).comap PacketSelectRAM.selectBank).regs
    Cube.PreprocessSelectRAM.candidate = 0
  winner : ((x.comap packetBank).comap PacketSelectRAM.selectBank).regs
    Cube.PreprocessSelectRAM.winner = (selectLayout m w n bound).count
  translate : Cube.PreprocessLookupRAM.Registers (translateLayout m w n bound)
    ((x.comap packetBank).comap PacketSelectRAM.lookupBank)
  translationStart : ((x.comap packetBank).comap PacketSelectRAM.lookupBank).regs
    Cube.PreprocessLookupRAM.cursor = 0
  translationLive : ((x.comap packetBank).comap PacketSelectRAM.lookupBank).regs
    Cube.PreprocessLookupRAM.live = 1
  tag : (x.comap packetBank).regs PacketSelectRAM.commonTag = PacketSelectRAM.localCount bound
  tagAddr : (x.comap packetBank).regs PacketSelectRAM.commonAddr = (translateLayout m w n bound).keys
  replay : Cube.CenterReplayPass.Registers (replayLayout m w n bound 0)
    ((x.comap solveBank).comap ReplayAndSolveRAM.replayBank)
  replayStart : ((x.comap solveBank).comap ReplayAndSolveRAM.replayBank).regs Cube.CenterReplayPass.cursor = 0
  commonAddr : x.regs commonAddress = (translateLayout m w n bound).dest

structure InputRegisters (m w n bound : Nat) (x : Data 137) : Prop
    extends PreprocessRegisters m w n bound x where
  center : ReplayAndSolveRAM.CenterInput (wordWidth m w n bound) m w
    ((x.comap solveBank).comap ReplayAndSolveRAM.centerBank)
  centerOutput : ((x.comap solveBank).comap ReplayAndSolveRAM.centerBank).regs Cube.CenterStageRAM.output =
    outputBase m w n bound

structure InputMemory {m n : Nat} (w bound : Nat) (e : Sticker 1 ≃ Fin n)
    (q : State m) (memory : Nat → Nat) : Prop where
  colors : Cube.CenterPlanRAM.InputColors 0 (restrict q) memory
  keys : ∀ j : Fin m, memory ((selectLayout m w n bound).keys + j.val) =
    PreprocessTable.colorKey e (refColors j.succ q)
  select : ∀ i < (selectLayout m w n bound).count, ∀ k < 6 ^ n,
    let l := selectLayout m w n bound
    memory (l.table + i * l.tableSize + k) = PreprocessTable.entry e bound i k
  translate : ∀ i < (translateLayout m w n bound).tableSize,
    memory ((translateLayout m w n bound).table + i) = PacketSelectRAM.translationEntry bound i
  replay : ∀ i < (replayLayout m w n bound 0).count,
    Cube.CenterReplayPass.Table (replayLayout m w n bound i) bound memory

abbrev winner (x : Data 137) := x.regs (packetBank PacketSelectRAM.winner)

def commonMoves (bound : Nat) (x : Data 137) := PreprocessTable.commonPacket bound (winner x)

def localMoves (m w n bound : Nat) (x : Data 137) (j : Fin m) :=
  PreprocessTable.localPacket bound (x.mem ((selectLayout m w n bound).dest + j.val))

def packetWord (m w n bound : Nat) (x : Data 137) : List (Move m) :=
  assemblePackets (commonMoves bound x) (localMoves m w n bound x)

def Output {m : Nat} (w n bound : Nat) (q : State m) (y : Data 137) : Prop :=
  let prep := packetWord m w n bound y
  let rest := Cube.permnet61SortedPlan w (restrict (execute prep q))
  execute (prep ++ rest.map includeMove) q = solved ∧
  prep.length ≤ bound * (m + 1) ∧
  Block.HoldsList (outputBase m w n bound) (rest.map Cube.ColumnTurnsRAM.encodeMove) y.mem ∧
  ((y.comap solveBank).comap ReplayAndSolveRAM.centerBank).regs Cube.CenterStageRAM.output =
    outputBase m w n bound + rest.length

private def Selection {m : Nat} (w n bound : Nat) (q : State m) (x u : Data 137) : Prop :=
  PacketSelectRAM.Result (selectLayout m w n bound) (translateLayout m w n bound) bound q
    (x.comap packetBank) (u.comap packetBank) ∧
  ∀ r, (∀ a, packetBank a ≠ r) → u.regs r = x.regs r

private theorem translation_fits (m w n bound : Nat) :
    let t := translateLayout m w n bound
    Fits (wordWidth m w n bound) (t.dest + t.count) := by
  let t := translateLayout m w n bound
  let l := replayLayout m w n bound 0
  apply (wordLimit_fits m w n bound).of_le
  change t.dest + t.count ≤ wordLimit m w n bound
  have hTable : l.table = t.dest + 1 + m := rfl
  have hCount : t.count = m + 1 := rfl
  have hScratch : l.table ≤ l.scratch := Nat.le_add_right ..
  have hOut : outputBase m w n bound = l.scratch + 24 := rfl
  calc
    t.dest + t.count = l.table := by rw [hCount, hTable, Nat.add_comm m 1, Nat.add_assoc]
    _ ≤ l.scratch := hScratch
    _ ≤ outputBase m w n bound := hOut.symm ▸ Nat.le_add_right _ _
    _ ≤ wordLimit m w n bound := by
      unfold wordLimit
      exact (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

private theorem selection_fits (m w n bound : Nat) :
    let s := selectLayout m w n bound
    Fits (wordWidth m w n bound) (s.dest + s.depthCount) := by
  let t := translateLayout m w n bound
  change Fits (wordWidth m w n bound) t.table
  exact (translation_fits m w n bound).of_le ((Nat.le_add_right .. : t.table ≤ t.dest).trans (Nat.le_add_right ..))

private theorem candidate_fits (m w n bound : Nat) :
    Fits (wordWidth m w n bound) (selectLayout m w n bound).count := by
  let s := selectLayout m w n bound
  have capacity : s.count ≤ s.count * s.tableSize :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 6))
  have hs : s.dest = s.table + s.count * s.tableSize + 1 := rfl
  exact (selection_fits m w n bound).of_le (show s.count ≤ s.dest + s.depthCount by omega)

private theorem translation_bounds (m w n bound i : Nat) :
    let t := translateLayout m w n bound
    let l := replayLayout m w n bound i
    Cube.CenterSolverRAM.outputBase m w ≤ t.keys ∧ t.keys + t.count = t.table ∧
      t.table ≤ t.dest ∧ t.dest + t.count = l.table ∧ l.table ≤ l.scratch := by
  let s := selectLayout m w n bound
  let t := translateLayout m w n bound
  let l := replayLayout m w n bound i
  have hk : t.keys = s.table + s.count * s.tableSize := rfl
  have hTable : s.table = Cube.CenterSolverRAM.outputBase m w + m := rfl
  have hd : s.dest = s.table + s.count * s.tableSize + 1 := rfl
  have he : t.table = s.dest + m := rfl
  have hc : t.count = m + 1 := rfl
  have hl : l.table = t.dest + 1 + m := rfl
  change Cube.CenterSolverRAM.outputBase m w ≤ t.keys ∧ t.keys + t.count = t.table ∧
    t.table ≤ t.dest ∧ t.dest + t.count = l.table ∧ l.table ≤ l.scratch
  refine ⟨?_, ?_, Nat.le_add_right .., ?_, Nat.le_add_right ..⟩
  · rw [hk, hTable]
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  · rw [hk, hc, he, hd]
    ac_rfl
  · rw [hc, hl, Nat.add_comm m 1, Nat.add_assoc]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
private theorem exec_select_local {m w n bound : Nat} (e : Sticker 1 ≃ Fin n)
    (hb : exceptionalConstant ≤ bound) (scramble : List (Move m)) (x : Data 137)
    (hr : PreprocessRegisters m w n bound x) (hm : InputMemory w bound e (execute scramble solved) x.mem) :
    ∃ u, ExecWithin (wordWidth m w n bound) PacketSelectRAM.code (x.comap packetBank) u
      ((selectLayout m w n bound).count * (12 * m + 17) + 24 * m + 30) ∧
      PacketSelectRAM.Result (selectLayout m w n bound) (translateLayout m w n bound) bound
        (execute scramble solved) (x.comap packetBank) u := by
  let s := selectLayout m w n bound
  let t := translateLayout m w n bound
  have hkeys : s.keys + s.depthCount ≤ s.dest :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have htable : s.table + s.count * s.tableSize ≤ s.dest := Nat.le_add_right ..
  have htag : t.keys + 1 = s.dest := rfl
  exact PacketSelectRAM.exec e s t scramble (x.comap packetBank) hr.select hr.candidate hr.winner
      rfl rfl rfl hkeys htable (selection_fits m w n bound) (candidate_fits m w n bound)
      hb hm.keys hm.select hr.translate hr.translationStart hr.translationLive
      rfl htag rfl le_rfl le_rfl (translation_fits m w n bound) hr.tagAddr hr.tag hm.translate

private theorem exec_select {m w n bound : Nat} (e : Sticker 1 ≃ Fin n)
    (hb : exceptionalConstant ≤ bound) (scramble : List (Move m)) (x : Data 137)
    (hr : PreprocessRegisters m w n bound x) (hm : InputMemory w bound e (execute scramble solved) x.mem) :
    ∃ u, ExecWithin (wordWidth m w n bound) (PacketSelectRAM.code.rename packetBank) x u
      ((selectLayout m w n bound).count * (12 * m + 17) + 24 * m + 30) ∧
      Selection w n bound (execute scramble solved) x u :=
  ExecWithin.rename_post packetBank_injective (exec_select_local e hb scramble x hr hm)

private def replayState (bound : Nat) (u : Data 137) : Data 137 :=
  u.set (solveBank (ReplayAndSolveRAM.replayBank Cube.CenterReplayPass.prefixID))
    (PreprocessReplay.evenCommonID bound (winner u))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
private theorem prepare_replay {m w n bound : Nat} (e : Sticker 1 ≃ Fin n)
    (scramble : List (Move m)) (x u : Data 137) (hr : PreprocessRegisters m w n bound x)
    (hm : InputMemory w bound e (execute scramble solved) x.mem)
    (selection : Selection w n bound (execute scramble solved) x u) :
    let v := replayState bound u
    let l := replayLayout m w n bound (PreprocessReplay.evenCommonID bound (winner u))
    let prefixReg := ReplayAndSolveRAM.replayBank Cube.CenterReplayPass.prefixID
    let replay := (v.comap solveBank).comap ReplayAndSolveRAM.replayBank
    ExecWithin (wordWidth m w n bound) loadCommon u v 1 ∧
      Cube.CenterReplayPass.Registers l replay ∧
      replay.regs Cube.CenterReplayPass.cursor = 0 ∧
      Cube.CenterReplayPass.Valid (wordWidth m w n bound) l ∧
      (∀ j < m, v.mem (l.ids + j) < l.radix) ∧
      (∀ j : Fin m, Cube.PreprocessTable.correction bound (v.mem (l.ids + j.val)) =
        (localMoves m w n bound u j).flatMap projectMove) ∧
      Cube.CenterReplayPass.Table l bound v.mem ∧
      Cube.CenterPlanRAM.InputColors l.colors (restrict (execute scramble solved)) v.mem ∧
      (∀ a < Cube.CenterSolverRAM.outputBase m w, v.mem a = x.mem a) ∧
      (∀ r : Fin 105, r ≠ prefixReg → (v.comap solveBank).regs r = (x.comap solveBank).regs r) := by
  let s := selectLayout m w n bound
  let t := translateLayout m w n bound
  let W := wordWidth m w n bound
  let centerBase := Cube.CenterSolverRAM.outputBase m w
  obtain ⟨⟨win, commonLength, commonScope, checked, sharedOut, packetOut, frame⟩, regs⟩ := selection
  dsimp only [Data.comap, Function.comp_apply] at win commonLength commonScope checked sharedOut packetOut frame
  let i := winner u
  let common := commonMoves bound u
  let packets := localMoves m w n bound u
  let shared := PreprocessReplay.evenCommonID bound i
  let l := replayLayout m w n bound shared
  obtain ⟨keysNear, keysEnd, tableEnd, translatedEnd, replayEnd⟩ := translation_bounds m w n bound shared
  have keysBeforeDest : t.keys ≤ t.dest :=
    (Nat.le_add_right _ t.count).trans (keysEnd.le.trans tableEnd)
  have translatedBeforeReplay : t.dest ≤ l.table := (Nat.le_add_right _ t.count).trans translatedEnd.le
  have projectedShared := PreprocessReplay.evenCommonID_spec win
  have projectedPacket (j : Fin m) := PreprocessReplay.evenLocalID_correct (checked j).1
  have addrUnchanged : u.regs commonAddress = t.dest := by
    rw [regs _ (fun a => by
      intro h
      have lab := congrArg Fin.val h
      change a.val = 136 at lab
      have := a.isLt
      omega)]
    exact hr.commonAddr
  let prefixReg := ReplayAndSolveRAM.replayBank Cube.CenterReplayPass.prefixID
  let v := u.set (solveBank prefixReg) shared
  have runLoad : ExecWithin W loadCommon u v 1 := by
    unfold loadCommon v
    change ExecWithin W (.op (.load (solveBank prefixReg) commonAddress)) u
      (u.set (solveBank prefixReg) shared) 1
    rw [← show u.mem t.dest = shared from sharedOut, ← addrUnchanged]
    exact ExecWithin.load
  have solveRegs (r : Fin 105) (hne : r ≠ prefixReg) :
      (v.comap solveBank).regs r = (x.comap solveBank).regs r := by
    change Function.update u.regs (solveBank prefixReg) shared (solveBank r) = _
    rw [Function.update_of_ne (fun h => hne (solveBank_injective h))]
    exact regs _ (fun a => packet_ne_solve a r)
  have replayRegs (r : Fin 23) (hne : r ≠ Cube.CenterReplayPass.prefixID) :
      ((v.comap solveBank).comap ReplayAndSolveRAM.replayBank).regs r =
        ((x.comap solveBank).comap ReplayAndSolveRAM.replayBank).regs r :=
    solveRegs _ (fun h => hne (Fin.castLE_injective (by decide : 23 ≤ 105) h))
  have replayReady : Cube.CenterReplayPass.Registers l ((v.comap solveBank).comap ReplayAndSolveRAM.replayBank) := by
    obtain ⟨a, b, c, d, _, f, g, h⟩ := hr.replay
    exact ⟨(replayRegs _ (by decide)).trans a, (replayRegs _ (by decide)).trans b,
      (replayRegs _ (by decide)).trans c, (replayRegs _ (by decide)).trans d,
      by simp [l, replayLayout, v, Data.comap, Data.set, prefixReg],
      (replayRegs _ (by decide)).trans f, (replayRegs _ (by decide)).trans g,
      (replayRegs _ (by decide)).trans h⟩
  have replayValid : Cube.CenterReplayPass.Valid W l := replay_valid projectedShared.1
  have idAt (j : Fin m) : v.mem (l.ids + j.val) =
      PreprocessReplay.evenLocalID bound (u.mem (s.dest + j.val)) := packetOut j
  have validIds (j : Nat) (hj : j < m) : v.mem (l.ids + j) < l.radix := by
    rw [show v.mem (l.ids + j) = _ from idAt ⟨j, hj⟩]
    exact Nat.lt_succ_of_le (projectedPacket ⟨j, hj⟩).2.1
  have packetReplay (j : Fin m) : Cube.PreprocessTable.correction bound (v.mem (l.ids + j.val)) =
      (packets j).flatMap projectMove := by
    rw [idAt j]
    exact (projectedPacket j).2.2
  have replayTable : Cube.CenterReplayPass.Table l bound v.mem := by
    intro a ha b hb' forward k
    change u.mem _ = _
    rw [frame _ (Or.inr ?_) (Or.inr ?_)]
    · exact hm.replay shared projectedShared.1 a ha b hb' forward k
    · rw [keysEnd]
      exact tableEnd.trans (translatedBeforeReplay.trans (by
        unfold Cube.CenterReplayPass.replayAddress
        exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))
    · rw [translatedEnd]
      unfold Cube.CenterReplayPass.replayAddress
      exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have centerFrame (a : Nat) (ha : a < centerBase) : v.mem a = x.mem a := by
    change u.mem a = x.mem a
    exact frame a (Or.inl (ha.trans_le keysNear)) (Or.inl (ha.trans_le (keysNear.trans keysBeforeDest)))
  have raw : Cube.CenterPlanRAM.InputColors l.colors (restrict (execute scramble solved)) v.mem := by
    intro j hj k
    change v.mem (0 + 24 * j + k.val) = _
    rw [centerFrame _ ?_]
    · exact hm.colors j hj k
    · have := k.isLt
      dsimp [centerBase, Cube.CenterSolverRAM.outputBase, denseLayout, Cube.CenterSolverRAM.headerBase]
      omega
  exact ⟨runLoad, replayReady, (replayRegs _ (by decide)).trans hr.replayStart,
    replayValid, validIds, packetReplay, replayTable, raw, centerFrame, solveRegs⟩

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
private theorem exec_selected {m w n bound : Nat} (e : Sticker 1 ≃ Fin n)
    (hw : 0 < w) (hwm : w ≤ m) (hlog₁ : Nat.log 2 (m + 1) + 1 ≤ 4 * w)
    (hlog₂ : w ≤ Nat.log2 (m + 1)) (scramble : List (Move m)) (x u : Data 137)
    (hr : InputRegisters m w n bound x) (hm : InputMemory w bound e (execute scramble solved) x.mem)
    (selection : Selection w n bound (execute scramble solved) x u) :
    ∃ y, ExecWithin (wordWidth m w n bound) finishCode u y (1 + (497 * (m * m) + 2 + 276819 * m ^ 2)) ∧
      Output w n bound (execute scramble solved) y := by
  let s := selectLayout m w n bound
  let t := translateLayout m w n bound
  let W := wordWidth m w n bound
  let centerBase := Cube.CenterSolverRAM.outputBase m w
  let i := winner u
  let common := commonMoves bound u
  let packets := localMoves m w n bound u
  let shared := PreprocessReplay.evenCommonID bound i
  let l := replayLayout m w n bound shared
  let prefixReg := ReplayAndSolveRAM.replayBank Cube.CenterReplayPass.prefixID
  let v := replayState bound u
  obtain ⟨runLoad, replayReady, replayStart, replayValid, validIds,
    packetReplay, replayTable, raw, centerFrame, solveRegs⟩ := prepare_replay e scramble x u hr.toPreprocessRegisters hm selection
  obtain ⟨⟨win, commonLength, commonScope, checked, _, _, _⟩, _⟩ := selection
  have projectedShared := PreprocessReplay.evenCommonID_spec win
  obtain ⟨keysNear, keysEnd, tableEnd, translatedEnd, replayEnd⟩ := translation_bounds m w n bound shared
  have keysBeforeDest : t.keys ≤ t.dest :=
    (Nat.le_add_right _ t.count).trans (keysEnd.le.trans tableEnd)
  have translatedBeforeReplay : t.dest ≤ l.table := (Nat.le_add_right _ t.count).trans translatedEnd.le
  have centerRegs (r : Fin 82) : ((v.comap solveBank).comap ReplayAndSolveRAM.centerBank).regs r =
      ((x.comap solveBank).comap ReplayAndSolveRAM.centerBank).regs r := by
    apply solveRegs
    intro h
    have eq := congrArg Fin.val h
    change 23 + r.val = (Cube.CenterReplayPass.prefixID : Fin 23).val at eq
    have := Cube.CenterReplayPass.prefixID.isLt
    omega
  have cursor := (centerRegs _).trans hr.center.cursor
  have centerOutput := (centerRegs _).trans hr.centerOutput
  have centerReady : ReplayAndSolveRAM.CenterInput W m w
      ((v.comap solveBank).comap ReplayAndSolveRAM.centerBank) := by
    refine ⟨cursor, (centerRegs _).trans hr.center.one, ?_, ?_,
      (centerRegs _).symm ▸ hr.center.separate, (centerRegs _).symm ▸ hr.center.fits⟩
    · intro j
      change v.mem (Cube.CenterSolverRAM.headerBase m + j.val) = _
      rw [centerFrame _ ?_]
      · exact hr.center.headers j
      · let p := denseLayout m w
        have hj : j.val < 61 * Cube.CenterSolverRAM.Params.headerSpan p :=
          j.isLt.trans_eq (Cube.CenterSolverRAM.headers_length p 0 (Cube.CenterSolverRAM.headerBase m) 61)
        have hEnd : Cube.CenterSolverRAM.headerBase m + 61 * Cube.CenterSolverRAM.Params.headerSpan p = p.masks := rfl
        have hMasks : p.masks ≤ p.table := by dsimp [p, denseLayout]; omega
        have ha : Cube.CenterSolverRAM.headerBase m + j.val < p.masks := by omega
        exact ha.trans_le (hMasks.trans (Nat.le_add_right ..))
    · intro k hk
      change v.mem ((denseLayout m w).table + k) = _
      rw [centerFrame _ (Nat.add_lt_add_left hk _)]
      exact hr.center.routing k hk
  have scratch : centerBase ≤ l.scratch :=
    keysNear.trans (keysBeforeDest.trans (translatedBeforeReplay.trans replayEnd))
  obtain ⟨y, runSuffix, ⟨solvedAll, stored, last, suffixFrame⟩, suffixRegs⟩ :=
    ExecWithin.rename_post solveBank_injective (ReplayAndSolveRAM.exec l replayValid hw hwm
      hlog₁ hlog₂ (centerWidth_le m w n bound) scramble (v.comap solveBank) replayReady
      replayStart replayTable validIds rfl scratch raw
      centerReady common packets commonScope (fun j => (checked j).2) projectedShared.2 packetReplay)
  have finalWinner : y.regs (packetBank PacketSelectRAM.winner) = i := by
    rw [suffixRegs _ (fun a => (packet_ne_solve _ a).symm)]
    simp only [v, replayState, Data.set_regs, Function.update_of_ne (packet_ne_solve _ _), i]
  have finalPacket (j : Fin m) : y.mem (s.dest + j.val) = u.mem (s.dest + j.val) := by
    have hAddr : s.dest + j.val < t.table := Nat.add_lt_add_left j.isLt _
    have hlt : s.dest + j.val < l.scratch := by
      exact hAddr.trans_le (tableEnd.trans (translatedBeforeReplay.trans replayEnd))
    have hbefore : s.dest + j.val < outputBase m w n bound := by
      exact hlt.trans_le (Nat.le_add_right ..)
    have hKey : centerBase ≤ s.dest + j.val := by
      change s.keys ≤ s.dest + j.val
      unfold s selectLayout
      exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
        ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
    exact suffixFrame _ hKey hlt (centerOutput.symm ▸ hbefore)
  have finalPrep : packetWord m w n bound y = assemblePackets common packets := by
    unfold packetWord commonMoves common winner
    rw [finalWinner]
    apply congrArg (assemblePackets (PreprocessTable.commonPacket bound i))
    funext j
    exact congrArg (PreprocessTable.localPacket bound) (finalPacket j)
  refine ⟨y, runLoad.seq runSuffix, ?_⟩
  unfold Output
  dsimp only
  rw [finalPrep]
  exact ⟨solvedAll, assemblePackets_length_le common packets commonLength (fun j => (checked j).1),
    centerOutput ▸ stored, centerOutput ▸ last⟩

/-- Select and apply the odd preprocessing packets, replay their ordinary
effects in memory, and emit the verified center solution. -/
theorem exec {m w n bound : Nat} (e : Sticker 1 ≃ Fin n)
    (hw : 0 < w) (hwm : w ≤ m) (hlog₁ : Nat.log 2 (m + 1) + 1 ≤ 4 * w)
    (hlog₂ : w ≤ Nat.log2 (m + 1)) (hb : exceptionalConstant ≤ bound)
    (scramble : List (Move m)) (x : Data 137) (hr : InputRegisters m w n bound x)
    (hm : InputMemory w bound e (execute scramble solved) x.mem) :
    ∃ y, ExecWithin (wordWidth m w n bound) code x y (time m bound) ∧
      Output w n bound (execute scramble solved) y := by
  obtain ⟨u, runPackets, selection⟩ := exec_select e hb scramble x hr.toPreprocessRegisters hm
  obtain ⟨y, runRest, output⟩ := exec_selected e hw hwm hlog₁ hlog₂ scramble x u hr hm selection
  exact ⟨y, runPackets.seq runRest, output⟩

/-- The odd preprocessing prefix returns the selected packets and the
ordinary orbit colors after applying them. -/
def preprocessReplayBank : Fin 23 → Fin 137 :=
  solveBank ∘ ReplayAndSolveRAM.replayBank

def preprocessCode : Code .standard 137 :=
  .seq (PacketSelectRAM.code.rename packetBank)
    (.seq loadCommon (Cube.CenterReplayPass.code.rename preprocessReplayBank))

theorem preprocessCode_width_independent : ¬preprocessCode.ReadsWidth := by decide

def preprocessingTime (m bound : Nat) : Nat :=
  (PreprocessTable.commonWords bound).length * (12 * m + 17) + 24 * m + 30 +
    (1 + (497 * (m * m) + 2))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
theorem exec_preprocess_framed {m w n bound : Nat} (e : Sticker 1 ≃ Fin n)
    (hb : exceptionalConstant ≤ bound) (scramble : List (Move m)) (x : Data 137)
    (hr : PreprocessRegisters m w n bound x)
    (hm : InputMemory w bound e (execute scramble solved) x.mem) :
    ∃ z, ExecWithin (wordWidth m w n bound) preprocessCode x z (preprocessingTime m bound) ∧
      let prep := packetWord m w n bound z
      prep.length ≤ bound * (m + 1) ∧
      Cube.CenterPlanRAM.InputColors 0 (restrict (execute (scramble ++ prep) solved)) z.mem ∧
      (∀ d : Fin (m + 1), ∀ s : Sticker m, d ≠ 0 → LocalSticker d s →
        execute (scramble ++ prep) solved s = solved s) ∧
      ∀ a, outputBase m w n bound ≤ a → z.mem a = x.mem a := by
  obtain ⟨u, runPackets, selection⟩ := exec_select e hb scramble x hr hm
  let s := selectLayout m w n bound
  let t := translateLayout m w n bound
  let centerBase := Cube.CenterSolverRAM.outputBase m w
  let i := winner u
  let common := commonMoves bound u
  let packets := localMoves m w n bound u
  let shared := PreprocessReplay.evenCommonID bound i
  let l := replayLayout m w n bound shared
  let v := replayState bound u
  obtain ⟨runLoad, replayReady, replayStart, replayValid, validIds,
    packetReplay, replayTable, raw, _, _⟩ := prepare_replay e scramble x u hr hm selection
  obtain ⟨⟨win, commonLength, commonScope, checked, _, _, packetFrame⟩, _⟩ := selection
  have projectedShared := PreprocessReplay.evenCommonID_spec win
  obtain ⟨_, keysEnd, tableEnd, translatedEnd, replayEnd⟩ := translation_bounds m w n bound shared
  have translatedBeforeReplay : t.dest ≤ l.table := (Nat.le_add_right _ t.count).trans translatedEnd.le
  have hinj : Function.Injective preprocessReplayBank :=
    solveBank_injective.comp (Fin.castLE_injective (by decide))
  obtain ⟨z, runReplay, ⟨colors, replayFrame⟩, replayRegisters⟩ := ExecWithin.rename_post hinj
    (PreprocessReplay.exec_colors l replayValid (execute scramble solved) (v.comap preprocessReplayBank)
      replayReady replayStart replayTable validIds raw
      common packets projectedShared.2 packetReplay (fun j => (checked j).2.1))
  have hwinner : winner z = i := by
    change z.regs (packetBank PacketSelectRAM.winner) = _
    rw [replayRegisters _ (fun a => (packet_ne_solve _ _).symm)]
    simp only [v, replayState, Data.set_regs, Function.update_of_ne (packet_ne_solve _ _), i]
  have hpacket (j : Fin m) : z.mem (s.dest + j.val) = u.mem (s.dest + j.val) := by
    apply replayFrame _ (Or.inr ?_) (Or.inl ?_)
    · have hh : Cube.CenterReplayPass.colorEnd l ≤ centerBase := by
        dsimp [l, replayLayout, Cube.CenterReplayPass.colorEnd, centerBase,
          Cube.CenterSolverRAM.outputBase, denseLayout, Cube.CenterSolverRAM.headerBase]
        omega
      exact hh.trans (by
        change s.keys ≤ s.dest + j.val
        unfold s selectLayout
        exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
          ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))
    · have hAddr : s.dest + j.val < t.table := Nat.add_lt_add_left j.isLt _
      exact hAddr.trans_le (tableEnd.trans (translatedBeforeReplay.trans replayEnd))
  have hp : packetWord m w n bound z = assemblePackets common packets := by
    unfold packetWord commonMoves common
    rw [hwinner]
    apply congrArg (assemblePackets (PreprocessTable.commonPacket bound i))
    funext j
    exact congrArg (PreprocessTable.localPacket bound) (hpacket j)
  have hstate : execute (scramble ++ assemblePackets common packets) solved =
      execute (assemblePackets common packets) (execute scramble solved) := by
    unfold execute
    rw [eval_append]
    rfl
  have hfar (a : ℕ) (ha : outputBase m w n bound ≤ a) : z.mem a = x.mem a := by
    have hscratch : l.scratch + 24 ≤ a := ha
    have htable : l.table ≤ a := replayEnd.trans ((Nat.le_add_right ..).trans hscratch)
    have htranslated : t.dest + t.count ≤ a := translatedEnd.le.trans htable
    have hdest : t.dest ≤ a := (Nat.le_add_right _ t.count).trans htranslated
    have hkeys : t.keys + t.count ≤ a := keysEnd.le.trans (tableEnd.trans hdest)
    have hcolor : Cube.CenterReplayPass.colorEnd l ≤ a := replayValid.ids.trans
      (replayValid.table.trans' (Nat.le_add_right ..) |>.trans htable)
    exact (replayFrame a (.inr hcolor) (.inr hscratch)).trans (packetFrame a (.inr hkeys) (.inr htranslated))
  refine ⟨z, runPackets.seq (runLoad.seq runReplay), ?_⟩
  dsimp only
  rw [hp, hstate]
  exact ⟨assemblePackets_length_le common packets commonLength (fun j => (checked j).1), colors,
    assemblePackets_prepares (execute scramble solved) common packets commonScope (fun j => (checked j).2), hfar⟩

theorem exec_preprocess {m w n bound : Nat} (e : Sticker 1 ≃ Fin n)
    (hb : exceptionalConstant ≤ bound) (scramble : List (Move m)) (x : Data 137)
    (hr : InputRegisters m w n bound x)
    (hm : InputMemory w bound e (execute scramble solved) x.mem) :
    ∃ z, ExecWithin (wordWidth m w n bound) preprocessCode x z (preprocessingTime m bound) ∧
      let prep := packetWord m w n bound z
      prep.length ≤ bound * (m + 1) ∧
      Cube.CenterPlanRAM.InputColors 0 (restrict (execute (scramble ++ prep) solved)) z.mem ∧
      ∀ d : Fin (m + 1), ∀ s : Sticker m, d ≠ 0 → LocalSticker d s →
        execute (scramble ++ prep) solved s = solved s := by
  obtain ⟨z, hz, hlen, hcolor, hprep, _⟩ := exec_preprocess_framed e hb scramble x hr.toPreprocessRegisters hm
  exact ⟨z, hz, hlen, hcolor, hprep⟩

end Rubik.Cube.Odd.RawSolverRAM
