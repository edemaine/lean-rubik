module

public import Rubik.Slotnet61LookaheadGeometryAssembly
public import Rubik.Slotnet61LookaheadLayout
import all Rubik.Slotnet61LookaheadSortTime
public import Rubik.Slotnet61GeometryStorage
public import Rubik.Slotnet61GridSetup
public import Rubik.Slotnet61RepairSetup
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Generate every size-dependent array consumed by the solver. Only the
dimension-independent lookup tables are present at entry. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Setup

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass
open Rubik.Cube.Slotnet61.CoreRAM (Layout packets rankOrderBase padTagsBase shapeBase weightBase incidenceBase shapeEnd_le_weightBase)
open Lookahead.Core (allocate allocate_descriptor_space blocks jobs)
open GeometryAssembly (Fixed geometry_of_generated)

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

abbrev bankAt (offset n : ℕ) (h : offset + n ≤ 2677) (i : Fin n) : Fin 2677 :=
  ⟨offset + i.val, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) h⟩

abbrev gridBank (i : Fin 64) : Fin 2677 := bankAt 0 64 (by decide) i
abbrev cacheBank (i : Fin 2379) : Fin 2677 := bankAt 64 2379 (by decide) i
abbrev selectorBank (i : Fin 204) : Fin 2677 := bankAt 2443 204 (by decide) i
abbrev repairBank (i : Fin 17) : Fin 2677 := bankAt 2647 17 (by decide) i
abbrev rankBank (i : Fin 10) : Fin 2677 := bankAt 2664 10 (by decide) i

abbrev gridEnd := gridBank (GridSetup.scheduleBank GridSchedule.dest)
abbrev selectorEnd := selectorBank SelectorSetup.dest
abbrev repairEnd := repairBank RepairDescriptors.dest

abbrev gridBase : Fin 2677 := 2674
abbrev gridStride : Fin 2677 := 2675
abbrev bytes : Fin 2677 := 2676
abbrev jobSlot := SelectorWorker.scanBank GridIncidenceScan.stop
abbrev nJobs := selectorBank (SelectorSetup.frozen jobSlot)

def transferCount : Code .standard 2677 := ram[bytes ← gridEnd - gridBase; nJobs ← bytes / gridStride]

def code : Code .standard 2677 := .seq (Geometry.gridSetup.rename gridBank)
  (.seq transferCount (.seq (Cache.code.rename cacheBank)
    (.seq (SelectorSetup.code.rename selectorBank)
      (.seq (RepairDescriptors.code.rename repairBank) (RankSetup.code.rename rankBank)))))

def timeCoeff : ℕ := 73361 + (1586 * letters + 512400001099) + SelectorSetup.timeCoeff + 35 +
    (5 * letters + 5) + 8

structure Registers (l : Layout) (rareTable : ℕ) (x : Data 2677) : Prop where
  shape : GridShape.Registers ((x.comap gridBank).comap GridSetup.shapeBank)
    l.side l.active l.unit l.width
  shapeStart : ((x.comap gridBank).comap GridSetup.shapeBank).regs GridShape.index = 0
  shapeDest : ((x.comap gridBank).comap GridSetup.shapeBank).regs GridShape.dest = shapeBase l
  schedule : GridSchedule.Constants ((x.comap gridBank).comap GridSetup.scheduleBank) l.grid (padTagsBase l)
  scheduleStart : ((x.comap gridBank).comap GridSetup.scheduleBank).regs GridSchedule.cursor = shapeBase l
  scheduleDest : ((x.comap gridBank).comap GridSetup.scheduleBank).regs GridSchedule.dest = l.gridDesc
  scheduleStop : ((x.comap gridBank).comap GridSetup.scheduleBank).regs GridSchedule.stop =
    shapeBase l + 7 * GridShape.size l.side l.width
  cache : ∀ i,
    Cache.Ready ((x.comap cacheBank).comap (Cache.bank i)) l.side l.active l.width l.unit
      (CacheSetup.weightBase l.side (weightBase l) i)
      (CacheSetup.stageBase l.side l.origin i) i
  selector : (x.comap selectorBank).regs ∘ SelectorSetup.frozen =
    SelectorWorker.template l.grid l.origin l.raw rareTable l.gridDesc 0 (incidenceBase l)
      (rankOrderBase l) (weightBase l)
  selectorStart : (x.comap selectorBank).regs SelectorSetup.cursor = 0
  selectorStop : (x.comap selectorBank).regs SelectorSetup.stop = l.side
  selectorDest : (x.comap selectorBank).regs SelectorSetup.dest = l.selectorDesc
  selectorOne : (x.comap selectorBank).regs SelectorSetup.one = 1
  repair : (x.comap repairBank).regs = RepairSetup.registers l
  ranks : (x.comap rankBank).regs = RankSetup.registers l.origin l.side
  base : x.regs gridBase = l.gridDesc
  spacing : x.regs gridStride = GridHeaders.registers.length

structure Tables (l : Layout) (floor : ℕ) (policy : RoutingPolicy) (rank : EvenWires ≃ Fin letters) (mem : ℕ → ℕ) : Prop where
  fixed : Fixed l floor policy rank mem
  order : Block.HoldsList (rankOrderBase l) ((GeometryEnumeration.columnRanks rank).map Fin.val) mem
  tags : ∀ i : Fin 61, mem (padTagsBase l + i.val) = GridStep.padTagFor (GridRAM.parameters l.unit) i

structure Width (l : Layout) (w : ℕ) : Prop where
  side : Fits w (l.side + l.width + 1)
  block : Fits w (Geometry.maxWidthFactor * l.unit)
  alloc : Fits w l.output
  score : Scores.wordWidth l.side l.unit ≤ w
  grid : ∀ i, GridStageHeaders.SpaceFor (GridRAM.parameters l.unit) w l.grid i
  bits : ∀ i, Fits w (GridJobs.bitsFor l.side (GridRAM.parameters l.unit).width i)

private theorem bank_inj {offset n h} : Function.Injective (bankAt offset n h) := by
  intro i j he
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

private theorem bank_frame {offset n h} {i : Fin 2677} (ho : i.val < offset ∨ offset + n ≤ i.val) :
    ∀ j, bankAt offset n h j ≠ i := by
  intro j hj
  have he := congrArg Fin.val hj
  change offset + j.val = i.val at he
  have := j.isLt
  omega

private theorem count_exec {w b n s : ℕ} (x : Data 2677)
    (hB : x.regs gridBase = b) (hN : x.regs gridEnd = b + n * s)
    (hS : x.regs gridStride = s) (hs : 0 < s) (hFit : Fits w (n * s)) :
    ExecWithin w transferCount x ((x.set bytes (n * s)).set nJobs n) 2 := by
  have hn := hFit.of_le (Nat.le_mul_of_pos_right n hs)
  have he : n * s / s = n := Nat.mul_div_cancel n hs
  ram_eval [transferCount, hB, hN, hS, hFit, hn, he, Nat.add_sub_cancel_left]

private theorem template_jobs (l : Layout) (rareTable : ℕ) (n : ℕ) (i : Fin 100) :
    SelectorWorker.template l.grid l.origin l.raw rareTable l.gridDesc n (incidenceBase l)
        (rankOrderBase l) (weightBase l) i =
      if i = jobSlot then n else
        SelectorWorker.template l.grid l.origin l.raw rareTable l.gridDesc 0 (incidenceBase l)
          (rankOrderBase l) (weightBase l) i := by
  refine Fin.addCases (m := 42) (n := 58) ?_ ?_ i
  · intro j
    refine Fin.addCases (m := 24) (n := 18) ?_ ?_ j
    · intro k
      have he : Fin.castAdd 58 (Fin.castAdd 18 k) = jobSlot ↔ k = GridIncidenceScan.stop := by
        constructor
        · intro h
          exact Fin.ext (congrArg (fun i : Fin 100 => i.val) h)
        · rintro rfl
          rfl
      simp only [SelectorWorker.template, Fin.append_left, he]
      fin_cases k <;> rfl
    · intro k
      have hn : Fin.castAdd 58 (Fin.natAdd 24 k) ≠ jobSlot := by
        intro he
        have hv := congrArg Fin.val he
        change 24 + k.val = 17 at hv
        omega
      simp only [SelectorWorker.template, Fin.append_left, Fin.append_right, ite_eq_right hn]
  · intro k
    have hn : Fin.natAdd 42 k ≠ jobSlot := by
      intro he
      have hv := congrArg Fin.val he
      change 42 + k.val = 17 at hv
      omega
    simp only [SelectorWorker.template, Fin.append_right, ite_eq_right hn]

theorem fixed_frame (l : Layout) (floor : ℕ) (policy : RoutingPolicy) (rank : EvenWires ≃ Fin letters)
    {mem memory : ℕ → ℕ} (h : Fixed l floor policy rank mem)
    (hr : floor + OrbitLookup.tableLength ≤ l.routeTable)
    (hp : l.routeTable + OrbitLookup.tableLength ≤ l.repairPointers)
    (ht : l.repairPointers + OrbitLookup.tableLength ≤ l.repairTable)
    (hf : ∀ a < rankOrderBase l, memory a = mem a) :
    Fixed l floor policy rank memory := by
  have hlimit : l.repairTable + RepairRAM.templateWords = rankOrderBase l := rfl
  have hptr : l.repairPointers ≤ rankOrderBase l := (Nat.le_add_right ..).trans (ht.trans (Nat.le_add_right ..))
  refine ⟨?_, ?_, ?_, RepairRAM.template_frame h.repairs hf hlimit.le⟩
  · intro i hi
    exact (hf _ ((Nat.add_lt_add_left hi _).trans_le (hp.trans hptr))).trans (h.routes i hi)
  · intro i hi
    exact (hf _ ((Nat.add_lt_add_left hi _).trans_le (hr.trans ((Nat.le_add_right ..).trans (hp.trans hptr))))).trans
      (h.rare i hi)
  · intro k
    exact (hf _ ((Nat.add_lt_add_left k.index_lt _).trans_le (ht.trans (Nat.le_add_right ..)))).trans (h.pointers k)

set_option maxHeartbeats 4000000 in
/-- All geometry is generated in a quadratic number of native instructions. -/
theorem exec {w m d raw floor : ℕ} (hd : d ≤ m) (hm : 488 ≤ m + 1)
    (hu : 0 < integerWidthUnitFor 90112 (m + 1))
    (hBase : 0 < integerWidthUnit (m + 1)) (policy : RoutingPolicy) (rank : EvenWires ≃ Fin letters) (x : Data 2677)
    (hr : Registers (allocate m d raw floor) floor x)
    (hread : Tables (allocate m d raw floor) floor policy rank x.mem)
    (hwidth : Width (allocate m d raw floor) w)
    (hraw : raw + 24 * (m * m) ≤ floor) :
    let l := allocate m d raw floor
    ∃ y, ExecWithin w code x y (timeCoeff * (m + 1) ^ 2) ∧ Core.Geometry l floor policy hd rank y.mem ∧
      y.regs gridEnd = l.gridDesc + (Core.jobs l hd).length * GridHeaders.registers.length ∧
      y.regs selectorEnd = l.selectorDesc +
        (DepthPass.SelectorInit.indices (Core.blocks l)).length * DepthPass.SelectorInit.registers.length ∧
      y.regs repairEnd = l.repairDesc + (packets l).length * TablePacketStream.registers.length ∧
      ∀ a < floor, y.mem a = x.mem a := by
  intro l
  let ss := GridShape.size m l.width
  let js := Core.jobs l hd
  let dsel := (DepthPass.SelectorInit.indices (Core.blocks l)).length * DepthPass.SelectorInit.registers.length
  let endGrid := l.gridDesc + js.length * GridHeaders.registers.length
  let endRepair := l.repairDesc + (packets l).length * TablePacketStream.registers.length
  let endCache := cacheStart l.origin m + 61 * DenseCacheSetup.length m
  have hUnit : 0 < l.unit := hu
  have hW : 0 < l.width := pow_pos (Nat.mul_pos (by decide) hBase) _
  have hU : l.unit ≤ m + 1 := by
    have he := Lookahead.scaled_unit_le_log 90112 (m + 1)
    have hn : (m + 1).log2 ≤ m + 1 := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self _ _
    change integerWidthUnitFor 90112 (m + 1) ≤ m + 1
    omega
  have hAllocator := allocate_descriptor_space (raw := raw) (floor := floor) hd hu hW
  have hScratch : weightBase l + 122 * (m + 1) + 2 = l.selectorDesc := by
    change l.repairTable + RepairRAM.templateWords + letters + 61 + 427 * (m + 1) + 122 * (m + 1) + 2 =
      l.repairTable + RepairRAM.templateWords + CoreRAM.setupScratchWords m
    unfold CoreRAM.setupScratchWords
    ring
  have hSelect : l.selectorDesc + dsel ≤ l.gridDesc := hAllocator.2.1
  have hGrid : endGrid ≤ l.repairDesc := hAllocator.2.2.1
  have hRepair : endRepair ≤ l.origin := hAllocator.2.2.2
  have hTable : floor ≤ rankOrderBase l := by
    change floor ≤ floor + OrbitLookup.tableLength + OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords
    omega
  have hTags : rankOrderBase l + letters = padTagsBase l := rfl
  have hShape : padTagsBase l + 61 = shapeBase l := rfl
  have hWork : shapeBase l + 7 * ss ≤ weightBase l := shapeEnd_le_weightBase l
  have hBefore : l.origin + 3 * m ≤ incidenceBase l := by
    change l.origin + 3 * m ≤ SelectorLayout.wordLimit l.origin m
    unfold SelectorLayout.wordLimit SelectorLayout.termStart DepthPass.selectorStart cacheStart
    omega
  have hCache : endCache ≤ incidenceBase l := by
    change endCache ≤ SelectorLayout.wordLimit l.origin m
    have he : endCache = DepthPass.selectorStart l.origin m := by
      unfold endCache DenseCacheSetup.length DepthPass.selectorStart; ring
    rw [he]
    unfold SelectorLayout.wordLimit SelectorLayout.termStart
    omega
  have hInc : incidenceBase l + 488 * m ≤ l.repairOffsets := Nat.add_le_add_left (Nat.mul_le_mul_right m hm) _
  have hOffsets : l.repairOffsets + m * m = l.grid.temp := rfl
  have hOut : l.grid.temp + 3 * m = l.output := by
    change l.grid.temp + 3 * m = l.grid.temp + 2 * m + m
    omega
  have hCacheLow : l.origin + 4 * m ≤ cacheStart l.origin m := Nat.le_add_right ..
  have hCacheHigh : cacheStart l.origin m ≤ endCache := Nat.le_add_right ..
  have hRaw : l.raw + 24 * (m * m) ≤ l.origin := by
    change raw + 24 * (m * m) ≤ l.origin
    omega
  have hRankTag : rankOrderBase l ≤ padTagsBase l := (Nat.le_add_right ..).trans_eq hTags
  have hTagShape : padTagsBase l ≤ shapeBase l := (Nat.le_add_right ..).trans_eq hShape
  have hWorkLow : shapeBase l ≤ weightBase l := (Nat.le_add_right ..).trans hWork
  have hSelectorLow : l.selectorDesc ≤ l.gridDesc := (Nat.le_add_right ..).trans hSelect
  have hGridLow : l.gridDesc ≤ endGrid := Nat.le_add_right ..
  have hRepairLow : l.repairDesc ≤ endRepair := Nat.le_add_right ..
  have hOriginLow : l.origin ≤ l.origin + 3 * m := Nat.le_add_right ..
  have hIncLow : incidenceBase l ≤ incidenceBase l + 488 * m := Nat.le_add_right ..
  have hfit (a : ℕ) (ha : a ≤ l.output) : Fits w a := hwidth.alloc.of_le ha
  have hfitGrid : Fits w endGrid := hfit _ (by omega)
  have hfitCoord : Fits w (m + l.width) := hwidth.side.of_le (Nat.le_add_right ..)
  have hfitWord : Fits w (SelectorLayout.wordLimit l.origin m) := hfit _ (by
    change incidenceBase l ≤ l.output
    omega)
  obtain ⟨a, ha, ⟨haEnd, haGrid, haMem⟩, haReg⟩ := ExecWithin.rename_post (f := gridBank) (bank_inj (h := by decide))
    (GridSetup.execFor (GridRAM.parameters l.unit) Geometry.widthTable Geometry.maxWidthFactor
      (by decide) Geometry.widthTable_bounds l.grid (Geometry.widthTable_spec l.unit) hd hUnit (x.comap gridBank) hr.shape hr.shapeStart hr.shapeDest
      hr.schedule hr.scheduleStart hr.scheduleDest hr.scheduleStop hread.tags hShape.le
      (by change shapeBase l + 7 * ss ≤ l.gridDesc; omega) hwidth.side hwidth.block hfitGrid
      hwidth.grid hwidth.bits)
  rw [Geometry.gridSetup_time] at ha
  change (∀ i : Fin js.length, Block.HoldsList (l.gridDesc + i.val * GridHeaders.registers.length)
    ((GridHeaders.fieldsFor (GridRAM.parameters l.unit) l.grid (js.get i)).map Prod.snd) a.mem) at haGrid
  change ∀ a', a' < shapeBase l ∨ (shapeBase l + 7 * ss ≤ a' ∧
    (a' < l.gridDesc ∨ endGrid ≤ a')) → a.mem a' = x.mem a' at haMem
  have haOutside (i : Fin 2677) (hi : 64 ≤ i.val) : a.regs i = x.regs i :=
    haReg _ (bank_frame (h := by decide) (.inr hi))
  let n := js.length
  let stride := GridHeaders.registers.length
  let b := (a.set bytes (n * stride)).set nJobs n
  have hb : ExecWithin w transferCount a b 2 := count_exec a
    ((haOutside gridBase (by decide)).trans hr.base) haEnd
    ((haOutside gridStride (by decide)).trans hr.spacing) GridHeaders.registers_pos
    (hfitGrid.of_le (Nat.le_add_left ..))
  have hbOutside (i : Fin 2677) (hi : 64 ≤ i.val) (hB : i ≠ bytes) (hN : i ≠ nJobs) :
      b.regs i = x.regs i :=
    (Data.set_regs_of_ne hN _).trans ((Data.set_regs_of_ne hB _).trans (haOutside i hi))
  have hbCache (i : Fin 61) :
      Cache.Ready ((b.comap cacheBank).comap (Cache.bank i)) m d l.width l.unit
        (CacheSetup.weightBase m (weightBase l) i)
        (CacheSetup.stageBase m l.origin i) i := by
    apply (hr.cache i).frame
    funext j
    apply hbOutside
    · change 64 ≤ 64 + (Cache.bank i j).val
      exact Nat.le_add_right ..
    · intro he
      have he' := congrArg Fin.val he
      change 64 + (Cache.bank i j).val = 2676 at he'
      have := (Cache.bank i j).isLt
      omega
    · intro he
      have he' := congrArg Fin.val he
      have ha : (nJobs : Fin 2677).val ≥ 2443 := by
        change 2443 + (SelectorSetup.frozen jobSlot).val ≥ 2443
        exact Nat.le_add_right ..
      have hb : 64 + (Cache.bank i j).val < 2443 := by
        have := (Cache.bank i j).isLt
        omega
      change 64 + (Cache.bank i j).val = nJobs.val at he'
      omega
  obtain ⟨c, hc, ⟨hcCache, hcMem⟩, hcReg⟩ := ExecWithin.rename_post (f := cacheBank) (bank_inj (h := by decide))
    (Cache.exec hd (b.comap cacheBank) hbCache hwidth.score (hfit _ (by omega))
      hfitCoord (by omega) hU)
  change ∀ a', (a' < weightBase l ∨ weightBase l + 122 * (m + 1) ≤ a') →
    (a' < cacheStart l.origin m ∨ endCache ≤ a') → c.mem a' = a.mem a' at hcMem
  have hcLater (i : Fin 2677) (hi : 2443 ≤ i.val) : c.regs i = b.regs i :=
    hcReg _ (bank_frame (h := by decide) (.inr hi))
  have hTemplate : (c.comap selectorBank).regs ∘ SelectorSetup.frozen =
      SelectorWorker.template l.grid l.origin l.raw floor l.gridDesc n (incidenceBase l)
        (rankOrderBase l) (weightBase l) := by
    funext i
    let r := selectorBank (SelectorSetup.frozen i)
    have hR : 2443 ≤ r.val := Nat.le_add_right ..
    change c.regs r = _
    rw [hcLater _ hR, template_jobs]
    by_cases he : i = jobSlot
    · subst i
      rw [ite_eq_left rfl]
      exact Data.set_regs_self ..
    · rw [ite_eq_right he]
      have hne : r ≠ nJobs := fun h => he ((bank_inj (offset := 2443) (n := 204) (h := by decide)) h |> fun h =>
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
      have hB : r ≠ bytes := by
        intro he'
        have he'' := congrArg Fin.val he'
        change 2443 + (SelectorSetup.frozen i).val = 2676 at he''
        have := (SelectorSetup.frozen i).isLt
        omega
      exact (hbOutside _ (by omega) hB hne).trans (congrFun hr.selector i)
  have hSelRegs (j : Fin 204) (hj : 200 ≤ j.val) :
      (c.comap selectorBank).regs j = (x.comap selectorBank).regs j := by
    let r := selectorBank j
    have hr' : 2443 ≤ r.val := Nat.le_add_right ..
    change c.regs r = x.regs r
    refine (hcLater _ hr').trans (hbOutside _ (by omega) ?_ ?_)
    · intro he
      have he' := congrArg Fin.val he
      change 2443 + j.val = 2676 at he'
      have := j.isLt
      omega
    · intro he
      have he' := congrArg Fin.val (bank_inj (offset := 2443) (n := 204) (h := by decide) he)
      change j.val = 117 at he'
      omega
  have hcGrid (i : Fin js.length) :
      Block.HoldsList (l.gridDesc + i.val * GridHeaders.registers.length)
        ((GridHeaders.fieldsFor (GridRAM.parameters l.unit) l.grid (js.get i)).map Prod.snd) c.mem := by
    apply (haGrid i).frame
    intro loc hlo hhi
    have hl : ((GridHeaders.fieldsFor (GridRAM.parameters l.unit) l.grid (js.get i)).map Prod.snd).length = stride := by
      simp only [GridHeaders.fieldsFor, List.length_map, stride]
    rw [hl, Nat.add_assoc, ← Nat.succ_mul] at hhi
    have hlt : loc < endGrid := hhi.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _)
    exact hcMem loc (.inr (by omega)) (.inl (by omega))
  have hcRanks : Block.HoldsList (rankOrderBase l) ((GeometryEnumeration.columnRanks rank).map Fin.val) c.mem := by
    apply hread.order.frame
    intro loc _ hl
    rw [List.length_map, SelectorCandidate.columnRanks_length] at hl
    change loc < rankOrderBase l + letters at hl
    have hlt : loc < shapeBase l := by omega
    exact (hcMem loc (.inl (by omega)) (.inl (by omega))).trans (haMem loc (.inl hlt))
  let ws := SelectorSetup.words hd l.unit l.width l.raw floor l.origin rank
  have hWs : ws.length = dsel := by
    unfold ws
    rw [SelectorWorker.full_stream_eq hd hUnit hW rank]
    apply RAMDescriptorWriter.records_length
    intro i
    simp only [List.length_map, ← SelectorInit.fields_registers l.unit l.raw floor l.origin rank i]
  have hWGap : weightBase l + 122 * (m + 1) ≤ l.selectorDesc := by omega
  have hRGap : rankOrderBase l + letters ≤ l.selectorDesc := by omega
  have hfitScratch : Fits w (incidenceBase l + 488 * m) := hfit _ (by omega)
  have hfitWeight : Fits w (weightBase l + 122 * (m + 1)) := hfit _ (by omega)
  obtain ⟨e, hE, ⟨heEnd, heSelector, heHead, heMem⟩, heReg⟩ := ExecWithin.rename_post (f := selectorBank) (bank_inj (h := by decide))
    (SelectorSetup.exec l.grid hd hUnit hW (by have := hwidth.score; unfold Scores.wordWidth at this; omega) rank (c.comap selectorBank) hTemplate
      ((hSelRegs _ (by decide)).trans hr.selectorStart) ((hSelRegs _ (by decide)).trans hr.selectorStop)
      ((hSelRegs _ (by decide)).trans hr.selectorDest) ((hSelRegs _ (by decide)).trans hr.selectorOne)
      hfitCoord hfitScratch hfitWord hfitWeight
      (by change l.selectorDesc + ws.length ≤ l.gridDesc; rwa [hWs]) (by change endGrid ≤ l.origin; omega)
      hRGap hRaw hBefore (.inl hWGap) hcGrid hcRanks (fun s => (hcCache s).table))
  change Block.HoldsList l.selectorDesc ws e.mem at heSelector
  change ∀ a', (a' < l.selectorDesc ∨ l.selectorDesc + ws.length ≤ a') →
    (a' < l.origin ∨ l.origin + 3 * m ≤ a') →
    (a' < incidenceBase l ∨ incidenceBase l + 488 * m ≤ a') → e.mem a' = c.mem a' at heMem
  have heLater (i : Fin 2677) (hi : 2647 ≤ i.val) (hhi : i.val < 2674) : e.regs i = x.regs i := by
    refine (heReg _ (bank_frame (h := by decide) (.inr hi))).trans ((hcLater _ (by omega)).trans ?_)
    apply hbOutside _ (by omega)
    · intro he
      subst i
      change 2676 < 2674 at hhi
      omega
    · intro he
      subst i
      change 2647 ≤ 2560 at hi
      omega
  have hRepairReg (i : Fin 17) : (e.comap repairBank).regs i = RepairSetup.registers l i :=
    (heLater _ (by change 2647 ≤ 2647 + i.val; omega) (by
      change 2647 + i.val < 2674
      have := i.isLt
      omega)).trans (congrFun hr.repair i)
  have hRepR : RepairDescriptors.Registers (e.comap repairBank) m d l.width l.repairOffsets l.repairTable :=
    ⟨hRepairReg 1, hRepairReg 3, hRepairReg 4, hRepairReg 5, hRepairReg 6, hRepairReg 7,
      hRepairReg 8, hRepairReg 9, hRepairReg 10⟩
  have hRepCap : l.repairDesc + 7 * (m * m) = l.origin := congrArg (l.repairDesc + ·) (Nat.mul_comm 7 (m * m))
  obtain ⟨f, hf, ⟨hfEnd, hfRepair, hfMem⟩, hfReg⟩ := ExecWithin.rename_post (f := repairBank) (bank_inj (h := by decide))
    (RepairDescriptors.exec_headers (out := l.repairDesc) (e.comap repairBank) hRepR
      (hRepairReg 0) (hRepairReg 2) (hfit _ (by omega)) (hfit _ (by omega)))
  change ∀ a', a' < l.repairDesc ∨ endRepair ≤ a' → f.mem a' = e.mem a' at hfMem
  have hfLater (i : Fin 2677) (hi : 2664 ≤ i.val) (hhi : i.val < 2674) : f.regs i = x.regs i :=
    (hfReg _ (bank_frame (h := by decide) (.inr hi))).trans (heLater _ (by omega) hhi)
  have hfRank : (f.comap rankBank).regs = RankSetup.registers l.origin m := by
    have hR : (x.comap rankBank).regs = RankSetup.registers l.origin m := hr.ranks
    rw [← hR]
    funext i
    exact hfLater _ (Nat.le_add_right ..) (by
      change 2664 + i.val < 2674
      have := i.isLt
      omega)
  obtain ⟨y, hy, ⟨hyRanks, hyFixed, hyMem⟩, hyReg⟩ := ExecWithin.rename_post (f := rankBank) (bank_inj (h := by decide))
    (RankSetup.exec (f.comap rankBank) hfRank (hfit _ (by omega)))
  change ∀ a', a' < l.origin + 3 * m ∨ cacheStart l.origin m ≤ a' → y.mem a' = f.mem a' at hyMem
  have hUpper (a : ℕ) (h : a < rankOrderBase l) : y.mem a = x.mem a := by
    exact (hyMem a (.inl (by omega))).trans ((hfMem a (.inl (by omega))).trans
      ((heMem a (.inl (by omega)) (.inl (by omega)) (.inl (by omega))).trans
      ((hcMem a (.inl (by omega)) (.inl (by omega))).trans (haMem a (.inl (by omega))))))
  have hFixed := fixed_frame l floor policy rank hread.fixed le_rfl le_rfl le_rfl hUpper
  have hSelector : Block.HoldsList l.selectorDesc ws y.mem := by
    apply heSelector.frame
    intro a _ ha
    have ha' : a < l.selectorDesc + dsel := by rwa [hWs] at ha
    exact (hyMem a (.inl (by omega))).trans (hfMem a (.inl (by omega)))
  have hHead (j : Fin m) : Block.HoldsList (l.origin + 3 * j.val) (SelectorSetup.depthHeader l.grid l.origin j) y.mem := by
    apply (heHead j).frame
    intro a ha ha'
    have hj := j.isLt
    change a < l.origin + 3 * j.val + 3 at ha'
    exact (hyMem a (.inl (by omega))).trans (hfMem a (.inr (by omega)))
  have hGridY (i : Fin js.length) : Block.HoldsList (l.gridDesc + i.val * GridHeaders.registers.length)
      ((GridHeaders.fieldsFor (GridRAM.parameters l.unit) l.grid (js.get i)).map Prod.snd) y.mem := by
    apply (hcGrid i).frame
    intro a ha ha'
    have hl : ((GridHeaders.fieldsFor (GridRAM.parameters l.unit) l.grid (js.get i)).map Prod.snd).length = stride := by
      simp only [GridHeaders.fieldsFor, List.length_map, stride]
    rw [hl, Nat.add_assoc, ← Nat.succ_mul] at ha'
    have ha'' : a < endGrid := ha'.trans_le
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _)
    exact (hyMem a (.inl (by omega))).trans ((hfMem a (.inl (by omega))).trans
      (heMem a (.inr (by omega)) (.inl (by omega)) (.inl (by omega))))
  have hRepairY (i : Fin (packets l).length) :
      Block.HoldsList (l.repairDesc + i.val * TablePacketStream.registers.length)
        ((TablePacketStream.fields l.repairTable ((packets l).get i)).map Prod.snd) y.mem := by
    apply (hfRepair i).frame
    intro a _ ha
    change a < l.repairDesc + i.val * 7 + 7 at ha
    have hh : a < endRepair := by
      rw [Nat.add_assoc, ← Nat.succ_mul] at ha
      exact ha.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _)
    exact hyMem a (.inl (by omega))
  have hCacheY (s : Fin 61) :
      Cache.Memory m d l.width l.unit (CacheSetup.weightBase m (weightBase l) s)
        (CacheSetup.stageBase m l.origin s) s y.mem := by
    have hc := hcCache s
    constructor
    · intro j hj
      let a := CacheSetup.stageBase m l.origin s + j
      have hBase : cacheStart l.origin m ≤ a := by unfold a CacheSetup.stageBase; omega
      have hTop : a < endCache := by
        have hslot := Nat.mul_le_mul_right (DenseCacheSetup.length m) s.isLt
        rw [Nat.succ_mul] at hslot
        unfold a CacheSetup.stageBase endCache
        omega
      have he : y.mem a = c.mem a :=
        (hyMem a (.inr hBase)).trans ((hfMem a (.inr (by omega))).trans
          (heMem a (.inr (by omega)) (.inr (by omega)) (.inl (by omega))))
      exact he.trans (hc.cache j hj)
    · intro j hj
      let a := CacheSetup.weightBase m (weightBase l) s + 2 * j
      have hTop : a + 1 < weightBase l + 122 * (m + 1) := by
        have hslot := Nat.mul_le_mul_right (2 * (m + 1)) s.isLt
        rw [Nat.succ_mul, show 61 * (2 * (m + 1)) = 122 * (m + 1) by ring] at hslot
        have hj' : j ≤ m := hj.trans (min_le_left ..)
        unfold a CacheSetup.weightBase
        omega
      have he (loc : ℕ) (h : loc ≤ a + 1) : y.mem loc = c.mem loc :=
        (hyMem loc (.inl (by omega))).trans ((hfMem loc (.inl (by omega))).trans
          (heMem loc (.inl (by omega)) (.inl (by omega)) (.inl (by omega))))
      exact ⟨(he a (by omega)).trans (hc.table j hj).1, (he (a + 1) le_rfl).trans (hc.table j hj).2⟩
  have hGeometry := geometry_of_generated l hd hUnit hW floor policy rank y.mem (weightBase l)
    hFixed hSelector hHead hyRanks hyFixed hCacheY hGridY hRepairY
  have hGridEnd : y.regs gridEnd = endGrid := by
    calc
      _ = f.regs gridEnd := hyReg _ (bank_frame (h := by decide) (.inl (by decide)))
      _ = e.regs gridEnd := hfReg _ (bank_frame (h := by decide) (.inl (by decide)))
      _ = c.regs gridEnd := heReg _ (bank_frame (h := by decide) (.inl (by decide)))
      _ = b.regs gridEnd := hcReg _ (bank_frame (h := by decide) (.inl (by decide)))
      _ = a.regs gridEnd := (Data.set_regs_of_ne (by decide) _).trans (Data.set_regs_of_ne (by decide) _)
      _ = _ := haEnd
  have hSelectorEnd : y.regs selectorEnd = l.selectorDesc + dsel := by
    calc
      _ = f.regs selectorEnd := hyReg _ (bank_frame (h := by decide) (.inl (by decide)))
      _ = e.regs selectorEnd := hfReg _ (bank_frame (h := by decide) (.inl (by decide)))
      _ = l.selectorDesc + ws.length := heEnd
      _ = _ := congrArg (l.selectorDesc + ·) hWs
  have hRepairEnd : y.regs repairEnd = endRepair :=
    (hyReg _ (bank_frame (h := by decide) (.inl (by decide)))).trans hfEnd
  have hTime :
      73361 * (m + 1) ^ 2 + (2 + ((1586 * letters + 512400001099) * (m + 1) ^ 2 +
        (SelectorSetup.timeCoeff * (m + 1) ^ 2 + ((35 * (m * m) + 2) + (5 * m + 5 * letters + 4))))) ≤
        timeCoeff * (m + 1) ^ 2 := by
    let sq := (m + 1) ^ 2
    have hp : 0 < sq := pow_pos (Nat.succ_pos _) _
    have hm' : m * m ≤ sq := by unfold sq; rw [pow_two]; exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    have hside : m ≤ sq := (Nat.le_succ _).trans (by
      unfold sq
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hLetters := Nat.le_mul_of_pos_right (5 * letters) hp
    have hFixed := Nat.le_mul_of_pos_right 8 hp
    change 73361 * sq + (2 + ((1586 * letters + 512400001099) * sq +
      (SelectorSetup.timeCoeff * sq + ((35 * (m * m) + 2) + (5 * m + 5 * letters + 4))))) ≤ timeCoeff * sq
    unfold timeCoeff
    simp only [Nat.add_mul]
    omega
  exact ⟨y, (ha.seq (hb.seq (hc.seq (hE.seq (hf.seq hy))))).mono hTime,
    hGeometry, hGridEnd, hSelectorEnd, hRepairEnd, fun a ha => hUpper a (ha.trans_le hTable)⟩

end Rubik.Cube.Slotnet61.Lookahead.Setup
