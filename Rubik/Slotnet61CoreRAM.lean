module

public import Rubik.Slotnet61ChooseRoutesRAM
public import Rubik.Slotnet61GridAction
public import Rubik.Slotnet61RepairRAM
import Mathlib.Tactic

/-! Select the samples, emit the grid plan, and append the within-strip repairs. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.CoreRAM

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass GridStep

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

def chooseBank (i : Fin 116) : Fin 265 := Fin.castLE (by decide) i
def gridBank (i : Fin 100) : Fin 265 := ⟨116 + i.val, by omega⟩
def repairBank (i : Fin 49) : Fin 265 := ⟨216 + i.val, by omega⟩

abbrev dest := repairBank RepairRAM.dest

def copyDest : Code .standard 265 := .op (.copy dest (gridBank output))

def code : Code .standard 265 := .seq (ChooseRoutesRAM.code.rename chooseBank)
  (.seq (GridHeaders.code.rename gridBank) (.seq copyDest (RepairRAM.code.rename repairBank)))

private theorem choose_inj : Function.Injective chooseBank := Fin.castLE_injective (by decide)
private theorem grid_inj : Function.Injective gridBank := fun _ _ h =>
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private theorem repair_inj : Function.Injective repairBank := fun _ _ h =>
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

structure Layout where
  grid : GridStep.Layout
  raw : ℕ
  routeTable : ℕ
  origin : ℕ
  selectorDesc : ℕ
  gridDesc : ℕ
  repairPointers : ℕ
  repairTable : ℕ
  repairDesc : ℕ
  repairOffsets : ℕ
  output : ℕ

abbrev Layout.side (l : Layout) := l.grid.side
abbrev Layout.active (l : Layout) := l.grid.active
abbrev Layout.unit (l : Layout) := l.grid.unit
abbrev Layout.width (l : Layout) := l.grid.superWidth

def blocks (l : Layout) : List (SelectionBlock l.side) :=
  gridSelection l.unit l.width (activeDepths l.side l.active)

def jobs (l : Layout) (hd : l.active ≤ l.side) : List (GridJobs.Job l.side) :=
  GridJobs.jobs hd l.unit l.width

noncomputable def packets (l : Layout) : List (TablePacketStream.Item l.side) :=
  RepairRAM.items l.side l.active l.width l.repairOffsets

def gridTime (l : Layout) (hd : l.active ≤ l.side) : ℕ :=
  GridEmitter.remainingTime l.unit 0 (jobs l hd)

def time (l : Layout) (hd : l.active ≤ l.side) : ℕ :=
  ChooseRoutesRAM.time l.side + (gridTime l hd + 2) + 1 + (2532 * (l.side * l.side) + 4)

structure Space (l : Layout) (hd : l.active ≤ l.side) (w : ℕ) : Prop where
  chooser : ChooseRoutesRAM.Addresses w l.side l.raw l.routeTable l.selectorDesc l.origin l.grid.masks
    (SelectorInit.indices (blocks l)).length
  score : scoreWordWidth l.side l.unit < w
  grid : GridEmitter.Space w l.grid l.output l.gridDesc (jobs l hd).length (gridTime l hd)
  gridHeaders : l.gridDesc + (jobs l hd).length * GridHeaders.registers.length ≤ l.origin
  pointers : l.repairPointers + OrbitLookup.tableLength ≤ l.origin
  templates : l.repairTable + RepairRAM.templateWords ≤ l.origin
  repairHeaders : l.repairDesc + (packets l).length * TablePacketStream.registers.length ≤ l.origin
  repairStart : l.grid.masks + (l.side + 1) * l.side ≤ l.repairOffsets
  repairEnd : l.repairOffsets + l.side * l.side ≤ l.grid.temp
  outputFit : Fits w (l.output + gridTime l hd + 144 * (l.side * l.side))

structure Registers (l : Layout) (hd : l.active ≤ l.side) (rank : EvenWires ≃ Fin letters)
    (x : Data 265) : Prop where
  choose : ChooseRoutesRAM.Registers (x.comap chooseBank) (DepthPass.layout l.origin rank)
    (blocks l) l.unit l.raw l.routeTable l.selectorDesc l.grid.masks
  gridCursor : x.regs (gridBank GridStep.cursor) = l.gridDesc
  gridLimit : x.regs (gridBank GridStep.limit) = l.gridDesc + (jobs l hd).length * GridHeaders.registers.length
  gridOne : x.regs (gridBank GridStep.one) = 1
  gridOut : x.regs (gridBank output) = l.output
  repair : RoutePass.Registers ((x.comap repairBank).comap RepairRAM.routeBank) l.side l.raw
    ((DepthPass.layout (m := l.side) l.origin rank).ranks) l.repairOffsets l.repairPointers
  repairZero : x.regs (repairBank (RepairRAM.routeBank RoutePass.cursor)) = 0
  repairCursor : x.regs (repairBank (RepairRAM.packetBank TablePacketStream.cursor)) = l.repairDesc
  repairLimit : x.regs (repairBank (RepairRAM.packetBank TablePacketStream.limit)) =
    l.repairDesc + (packets l).length * TablePacketStream.registers.length
  repairOne : x.regs (repairBank (RepairRAM.packetBank TablePacketStream.one)) = 1

structure Geometry (l : Layout) (hd : l.active ≤ l.side) (rank : EvenWires ≃ Fin letters)
    (mem : ℕ → ℕ) : Prop where
  chooser : ChooseRoutesRAM.GeometryMemory (DepthPass.layout l.origin rank) (blocks l) mem
  routeTable : ∀ i < OrbitLookup.tableLength, mem (l.routeTable + i) = OrbitLookup.table rank.symm i
  selectorHeaders : ∀ k : Fin (SelectorInit.indices (blocks l)).length,
    Block.HoldsList (l.selectorDesc + k.val * SelectorInit.registers.length)
      ((SelectorInit.fields l.unit l.raw l.routeTable l.origin rank
        ((SelectorInit.indices (blocks l)).get k)).map Prod.snd) mem
  gridHeaders : ∀ k : Fin (jobs l hd).length,
    Block.HoldsList (l.gridDesc + k.val * GridHeaders.registers.length)
      ((GridHeaders.fields l.grid ((jobs l hd).get k)).map Prod.snd) mem
  pointers : ∀ k : OrbitLookup.Key, mem (l.repairPointers + k.index) = RepairRAM.offset k
  templates : RepairRAM.TemplateMemory rank.symm l.repairTable mem
  repairHeaders : ∀ k : Fin (packets l).length,
    Block.HoldsList (l.repairDesc + k.val * TablePacketStream.registers.length)
      ((TablePacketStream.fields l.repairTable ((packets l).get k)).map Prod.snd) mem

private theorem holds_frame {mem memory : ℕ → ℕ} {start limit n k len : ℕ}
    (hk : k < n) (data : List ℕ) (hl : data.length = len)
    (hf : ∀ a < limit, memory a = mem a) (hb : start + n * len ≤ limit)
    (h : Block.HoldsList (start + k * len) data mem) :
    Block.HoldsList (start + k * len) data memory := by
  apply h.frame
  intro a _ ha
  rw [hl, Nat.add_assoc, ← Nat.succ_mul] at ha
  exact hf a (ha.trans_le ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _).trans hb))

theorem exec {w : ℕ} (l : Layout) (hd : l.active ≤ l.side) (hm : 0 < l.side)
    (hu : 0 < l.unit)
    (rank : EvenWires ≃ Fin letters) (alphabet : List EvenWires) (haLen : alphabet.length = letters)
    (haN : alphabet.Nodup) (hget : ∀ i : Fin alphabet.length, alphabet.get i = rank.symm (i.cast haLen))
    (scramble : List (Move l.side)) (x : Data 265) (hr : Registers l hd rank x)
    (hs : Space l hd w) (hg : Geometry l hd rank x.mem)
    (hq : CenterPlanRAM.InputColors l.raw (execute scramble solved) x.mem) :
    let choice := assignment l.unit scramble (blocks l) alphabet
    let sample := rank ∘ choice
    let probe := scramble ++ sampleRows choice
    ∃ y, ExecWithin w code x y (time l hd) ∧ ∃ mem,
      (∀ j : Fin l.side, y.mem ((DepthPass.layout (m := l.side) l.origin rank).ranks + j.val) = (sample j).val) ∧
      (∀ r c : Fin l.side, r ≠ c → ∀ i : Fin 61,
        (mem (l.grid.masks + (r.val * l.side + c.val))).testBit i.val = choicesFor probe (stageAt i) c.succ r.succ) ∧
      let suffix := ((jobs l hd).flatMap (GridEmitter.wordFor l.grid mem)) ++
        RepairRAM.repairWord l.active l.width (execute scramble solved) rank.symm sample
      Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧ y.regs dest = l.output + suffix.length ∧
      ∀ a < l.origin, y.mem a = x.mem a := by
  let layout := DepthPass.layout (m := l.side) l.origin rank
  let choice := assignment l.unit scramble (blocks l) alphabet
  let sample := rank ∘ choice
  let q := execute scramble solved
  have hRankEnd : layout.ranks + l.side ≤ l.grid.masks := by
    change l.origin + 3 * l.side + l.side ≤ l.grid.masks
    have h := hs.chooser.rankBelow
    omega
  have hOrigin : l.origin ≤ l.grid.masks := (Nat.le_add_right ..).trans hs.chooser.rankBelow
  have hMask : l.grid.masks ≤ l.repairOffsets := (Nat.le_add_right ..).trans hs.repairStart
  have hTemp : l.repairOffsets ≤ l.grid.temp := (Nat.le_add_right ..).trans hs.repairEnd
  have hLow : l.origin ≤ l.grid.temp := hOrigin.trans (hMask.trans hTemp)
  have hTempOut : l.grid.temp ≤ l.output := by
    have ht := hs.grid.temp
    have ho := hs.grid.records
    omega
  obtain ⟨a, ha, ⟨haRanks, haMask, haData, haLow⟩, haRegs⟩ := ExecWithin.rename_post choose_inj
    (ChooseRoutesRAM.exec hu (activeDepths l.side l.active) scramble rank alphabet haLen haN hget
      (x.comap chooseBank) hr.choose hs.chooser hs.score hq hg.routeTable hg.chooser hg.selectorHeaders)
  have hGridReg (r : Fin 100) : a.regs (gridBank r) = x.regs (gridBank r) := by
    apply haRegs
    intro j hij
    have h := congrArg Fin.val hij
    change j.val = 116 + r.val at h
    have := j.isLt
    omega
  have hGH (k : Fin (jobs l hd).length) :
      Block.HoldsList (l.gridDesc + k.val * GridHeaders.registers.length)
        ((GridHeaders.fields l.grid ((jobs l hd).get k)).map Prod.snd) a.mem := by
    apply holds_frame k.isLt _ _ haLow hs.gridHeaders (hg.gridHeaders k)
    simp only [List.length_map, ← GridHeaders.fields_registers l.grid ((jobs l hd).get k)]
  have hData (p : ℕ) (hlo : l.grid.masks ≤ p) (hhi : p < l.grid.masks + l.side * l.side) : Fits w (a.mem p) := by
    have he : p = l.grid.masks + (p - l.grid.masks) := by omega
    rw [he]
    exact (haData _ (by omega)).trans (Nat.pow_lt_pow_right (by decide) (by
      have hh := hs.score
      unfold scoreWordWidth at hh
      omega))
  let grid := (jobs l hd).flatMap (GridEmitter.wordFor l.grid a.mem)
  obtain ⟨b, hb, ⟨hbGrid, hbDest, hbLen, hbLow⟩, hbRegs⟩ := ExecWithin.rename_post grid_inj
    (GridEmitter.exec l.grid (jobs l hd) (a.comap gridBank) hm hd hs.grid
      (fun _ hjob _ _ he => GridJobs.block_height_le hd l.unit l.width hjob he)
      ((hGridReg _).trans hr.gridCursor) ((hGridReg _).trans hr.gridLimit)
      ((hGridReg _).trans hr.gridOne) ((hGridReg _).trans hr.gridOut) hGH hData)
  let c := b.set dest (b.regs (gridBank output))
  have hc : ExecWithin w copyDest b c 1 := ExecWithin.copy
  have hcLow (p : ℕ) (hp : p < l.grid.temp) : c.mem p = a.mem p := hbLow p hp
  have hcInput (p : ℕ) (hp : p < l.origin) : c.mem p = x.mem p := (hcLow p (hp.trans_le hLow)).trans (haLow p hp)
  have hcRepairReg (r : Fin 49) (hne : r ≠ RepairRAM.dest) :
      c.regs (repairBank r) = x.regs (repairBank r) := by
    simp only [c, Data.set_regs, Function.update_of_ne (repair_inj.ne hne)]
    rw [hbRegs, haRegs]
    · intro j hij
      have hh := congrArg Fin.val hij
      change j.val = 216 + r.val at hh
      have := j.isLt
      omega
    · intro j hij
      have hh := congrArg Fin.val hij
      change 116 + j.val = 216 + r.val at hh
      have := j.isLt
      omega
  have hRoute : RoutePass.Registers ((c.comap repairBank).comap RepairRAM.routeBank) l.side l.raw
      layout.ranks l.repairOffsets l.repairPointers := by
    have he : ((c.comap repairBank).comap RepairRAM.routeBank).regs =
        ((x.comap repairBank).comap RepairRAM.routeBank).regs := by
      funext r
      apply hcRepairReg
      intro he
      have hh := congrArg Fin.val he
      change r.val = _ at hh
      have hn : 30 ≤ RepairRAM.dest.val := Nat.le_add_right ..
      have hn' := r.isLt
      omega
    exact ⟨(congrFun he _).trans hr.repair.width, (congrFun he _).trans hr.repair.count,
      (congrFun he _).trans hr.repair.input, (congrFun he _).trans hr.repair.lettersBase,
      (congrFun he _).trans hr.repair.output, (congrFun he _).trans hr.repair.constOne,
      (congrFun he _).trans hr.repair.constColors, (congrFun he _).trans hr.repair.alphabetSize,
      (congrFun he _).trans hr.repair.orbitSize, (congrFun he _).trans hr.repair.tableBase⟩
  have hcColors : CenterPlanRAM.InputColors l.raw q c.mem := by
    intro p hp i
    rw [hcInput _ (by have := hs.chooser.rawBelow; have := i.isLt; omega)]
    exact hq p hp i
  have hcRanks (j : Fin l.side) : c.mem (layout.ranks + j.val) = (sample j).val :=
    (hcLow _ ((Nat.add_lt_add_left j.isLt _).trans_le (hRankEnd.trans (hMask.trans hTemp)))).trans (haRanks j)
  have hcTable : RepairRAM.TemplateMemory rank.symm l.repairTable c.mem :=
    RepairRAM.template_frame hg.templates hcInput hs.templates
  have hcHeaders (k : Fin (packets l).length) :
      Block.HoldsList (l.repairDesc + k.val * TablePacketStream.registers.length)
        ((TablePacketStream.fields l.repairTable ((packets l).get k)).map Prod.snd) c.mem :=
    holds_frame k.isLt _ rfl hcInput hs.repairHeaders (hg.repairHeaders k)
  have hFinalOut : (c.comap repairBank).regs RepairRAM.dest = l.output + grid.length := by
    simp only [c, Data.comap_regs, Data.set_regs, Function.update_self, dest]
    exact hbDest
  have hMemoryBelow : l.origin ≤ l.repairOffsets := hOrigin.trans hMask
  have hRankBelow : layout.ranks + l.side ≤ l.repairOffsets := hRankEnd.trans hMask
  have hROut : l.repairOffsets + l.side * l.side ≤ l.output + grid.length :=
    hs.repairEnd.trans (hTempOut.trans (Nat.le_add_right ..))
  have hOutFit : Fits w (l.output + grid.length + 144 * (l.side * l.side)) :=
    hs.outputFit.of_le (Nat.add_le_add_right (Nat.add_le_add_left hbLen _) _)
  obtain ⟨y, hy, ⟨hyWord, hyDest, _, hyLow⟩, _⟩ := ExecWithin.rename_post repair_inj
    (RepairRAM.exec (d := l.active) (W := l.width) q rank.symm sample (c.comap repairBank)
      hRoute ((hcRepairReg _ (by decide)).trans hr.repairZero)
      ((hcRepairReg _ (by decide)).trans hr.repairCursor) ((hcRepairReg _ (by decide)).trans hr.repairLimit)
      ((hcRepairReg _ (by decide)).trans hr.repairOne) hFinalOut
      (hs.chooser.rawBelow.trans hMemoryBelow) hRankBelow (hs.pointers.trans hMemoryBelow)
      (hs.templates.trans hMemoryBelow) (hs.repairHeaders.trans hMemoryBelow) hROut hOutFit hs.grid.columns
      hcColors hcRanks (fun k => (hcInput _ ((Nat.add_lt_add_left k.index_lt _).trans_le hs.pointers)).trans (hg.pointers k))
      hcTable hcHeaders)
  let repair := RepairRAM.repairWord l.active l.width q rank.symm sample
  have htime : ExecWithin w code x y (time l hd) := by
    change ExecWithin w (GridHeaders.code.rename gridBank) a b (gridTime l hd + 2) at hb
    simpa only [code, time, Nat.add_assoc] using ha.seq (hb.seq (hc.seq hy))
  refine ⟨y, htime, a.mem, ?_, haMask, ?_, ?_, ?_⟩
  · intro j
    have hj : layout.ranks + j.val < l.repairOffsets := (Nat.add_lt_add_left j.isLt _).trans_le hRankBelow
    exact (hyLow _ (hj.trans_le ((Nat.le_add_right ..).trans hROut)) (.inl hj)).trans (hcRanks j)
  · change Block.HoldsList l.output ((grid ++ repair).map ColumnTurnsRAM.encodeMove) y.mem
    rw [List.map_append]
    apply Block.HoldsList.append _ _
    swap
    · rw [List.length_map]
      exact hyWord
    apply hbGrid.frame
    intro p hp hpend
    rw [List.length_map] at hpend
    exact hyLow p hpend (.inr (hs.repairEnd.trans (hTempOut.trans hp)))
  · change y.regs dest = l.output + (grid ++ repair).length
    change y.regs dest = l.output + grid.length + repair.length at hyDest
    rw [List.length_append, ← Nat.add_assoc]
    exact hyDest
  · intro p hp
    have hl := hp.trans_le hMemoryBelow
    exact (hyLow _ (hl.trans_le ((Nat.le_add_right ..).trans hROut)) (.inl hl)).trans (hcInput p hp)

end Rubik.Cube.Slotnet61.CoreRAM
