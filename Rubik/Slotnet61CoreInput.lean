module

public import Rubik.Slotnet61CoreCorrect
public import Rubik.Slotnet61RAMBudgets
public import Rubik.Slotnet61GeometryEnumeration
import Mathlib.Tactic

/-! Dimension-dependent address allocation for the ordinary-center solver. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.CoreRAM

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

/-- Space for the fixed rank order and padding tags, followed by the compact
grid shapes and the stage weight tables. -/
def setupScratchWords (m : ℕ) : ℕ := letters + 61 + 427 * (m + 1) + 122 * (m + 1) + 2

noncomputable def selectorRoom (m d u W : ℕ) : ℕ :=
  if u = 0 then (SelectorInit.indices (gridSelection u W (activeDepths m d))).length
  else 6 * letters ^ 2 * m ^ 2

def gridRoom {m d : ℕ} (hd : d ≤ m) (u W : ℕ) : ℕ :=
  if W = 0 then (GridJobs.jobs hd u W).length else 305 * (m + 1)

theorem selectorRoom_covers (m d u W : ℕ) :
    (SelectorInit.indices (gridSelection u W (activeDepths m d))).length ≤ selectorRoom m d u W := by
  unfold selectorRoom
  split
  · exact le_rfl
  · rename_i h
    exact SelectorInit.indices_length_le (Nat.pos_of_ne_zero h) _

theorem gridRoom_covers {m d : ℕ} (hd : d ≤ m) (u W : ℕ) :
    (GridJobs.jobs hd u W).length ≤ gridRoom hd u W := by
  unfold gridRoom
  split
  · exact le_rfl
  · rename_i h
    exact GeometryEnumeration.gridJobs_length_le hd u (Nat.pos_of_ne_zero h)

/-- The ordinary-center layout reserves each stream by capacity. For
positive width units the starting addresses require only word arithmetic
on the dimensions and fixed table sizes. -/
noncomputable def allocate (m d raw floor : ℕ) (hd : d ≤ m) : Layout :=
  let u := integerWidthUnit (m + 1)
  let W := (176 * u) ^ 2
  let routeTable := floor
  let repairPointers := routeTable + OrbitLookup.tableLength
  let repairTable := repairPointers + OrbitLookup.tableLength
  let selectorDesc := repairTable + RepairRAM.templateWords + setupScratchWords m
  let gridDesc := selectorDesc + selectorRoom m d u W * SelectorInit.registers.length
  let repairDesc := gridDesc + gridRoom hd u W * GridHeaders.registers.length
  let origin := repairDesc + (m * m) * TablePacketStream.registers.length
  let mask := DepthPass.wordLimit origin m
  let offset := mask + (m + 1) * m
  let temp := offset + m * m
  let records := temp + 2 * m
  ⟨⟨m, d, W, u, mask, temp, records⟩, raw, routeTable, origin, selectorDesc, gridDesc, repairPointers,
    repairTable, repairDesc, offset, records + m⟩

def wordLimit (l : Layout) (hd : l.active ≤ l.side) :=
  l.output + gridTime l hd + 144 * (l.side * l.side) + 18 * (l.side + 1) + 246

noncomputable def wordWidth (l : Layout) (hd : l.active ≤ l.side) (w : ℕ) : ℕ :=
  max w (max ((wordLimit l hd).log2 + 1) (scoreWordWidth l.side l.unit + 1))

theorem allocate_descriptor_space {m d raw floor : ℕ} (hd : d ≤ m) :
    let l := allocate m d raw floor hd
    l.repairTable + RepairRAM.templateWords ≤ l.selectorDesc ∧
      l.selectorDesc + (SelectorInit.indices (blocks l)).length * SelectorInit.registers.length ≤ l.gridDesc ∧
      l.gridDesc + (jobs l hd).length * GridHeaders.registers.length ≤ l.repairDesc ∧
      l.repairDesc + (packets l).length * TablePacketStream.registers.length ≤ l.origin := by
  intro l
  refine ⟨Nat.le_add_right .., ?_, ?_, ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (selectorRoom_covers m d l.unit l.width)) _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (gridRoom_covers hd l.unit l.width)) _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (RepairRAM.items_length_le ..)) _

theorem allocate_space {m d raw floor w : ℕ} (hd : d ≤ m)
    (hraw : raw + 24 * (m * m) ≤ floor) :
    Space (allocate m d raw floor hd) hd (wordWidth (allocate m d raw floor hd) hd w) := by
  let l := allocate m d raw floor hd
  let b := wordWidth l hd w
  change Space l hd b
  have hFit : Fits b (wordLimit l hd) := by
    have h : Fits ((wordLimit l hd).log2 + 1) (wordLimit l hd) :=
      (Nat.log2_lt (by unfold wordLimit; omega)).mp (Nat.lt_succ_self _)
    exact h.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hOut : Fits b (l.output + gridTime l hd + 144 * (m * m)) :=
    hFit.of_le (show l.output + gridTime l hd + 144 * (m * m) ≤ wordLimit l hd from
      Nat.le_add_right .. |>.trans (Nat.le_add_right ..))
  obtain ⟨htemplates, hSel, hGrid, hOrigin⟩ := allocate_descriptor_space (raw := raw) (floor := floor) hd
  change l.repairTable + RepairRAM.templateWords ≤ l.selectorDesc at htemplates
  change l.selectorDesc + (SelectorInit.indices (blocks l)).length * SelectorInit.registers.length ≤ l.gridDesc at hSel
  change l.gridDesc + (jobs l hd).length * GridHeaders.registers.length ≤ l.repairDesc at hGrid
  change l.repairDesc + (packets l).length * TablePacketStream.registers.length ≤ l.origin at hOrigin
  have htable : l.routeTable + OrbitLookup.tableLength = l.repairPointers := rfl
  have hpointers : l.repairPointers + OrbitLookup.tableLength = l.repairTable := rfl
  have hmasks : l.grid.masks + (m + 1) * m = l.repairOffsets := rfl
  have hrepair : l.repairOffsets + m * m = l.grid.temp := rfl
  have htemp : l.grid.temp + 2 * m = l.grid.records := rfl
  have hrecords : l.grid.records + m = l.output := rfl
  have hroute : l.routeTable = floor := rfl
  have hlimit : DepthPass.wordLimit l.origin m = l.grid.masks := rfl
  have horig : l.origin + 4 * m ≤ l.grid.masks := by
    rw [← hlimit]
    unfold DepthPass.wordLimit DepthPass.termStart DepthPass.selectorStart DepthPass.cacheStart
    omega
  have hbelow : l.grid.temp ≤ l.output := by omega
  have hOF : Fits b l.output := hOut.of_le (by omega)
  have hscore : scoreWordWidth l.side l.unit < b :=
    (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨⟨?_, ?_, ?_, ?_, horig, ?_⟩, hscore, ⟨?_, htemp.le, hrecords.le, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, hmasks.le, hrepair.le, hOut⟩
  · exact hraw.trans (by change floor ≤ l.origin; omega)
  · omega
  · omega
  · change Fits b (DepthPass.wordLimit l.origin m)
    rw [hlimit]
    exact hOF.of_le (by omega)
  · have hmul := Nat.mul_le_mul_right m (Nat.le_succ m)
    exact hOF.of_le (by change l.grid.masks + m * m ≤ l.output; omega)
  · change l.grid.masks + (m + 1) * m ≤ l.grid.temp
    omega
  · omega
  · exact hOut.of_le (Nat.le_add_right _ _)
  · change Fits b (18 * (l.side + 1))
    exact hFit.of_le (by unfold wordLimit; omega)
  · exact hFit.of_le (by unfold wordLimit; omega)
  · intro i
    have hi : substripWidth i l.unit ≤ 11264 * l.unit := by
      unfold substripWidth
      split <;> rename_i h
      · exact Nat.mul_le_mul_right _ (by decide : 1489 ≤ 11264)
      · split <;> rename_i h'
        · exact le_rfl
        · split
          · exact Nat.mul_le_mul_right _ (by decide : 535 ≤ 11264)
          · exact Nat.mul_le_mul_right _ (by decide : 176 ≤ 11264)
    change GridJobs.bits l.side l.unit i < b
    apply lt_of_le_of_lt _ hscore
    unfold GridJobs.bits scoreWordWidth
    omega
  · omega
  · omega
  · omega
  · exact hOrigin

/-- Adequate address and score widths remain adequate on a wider RAM. -/
theorem Space.mono {l : Layout} {hd : l.active ≤ l.side} {w v : ℕ}
    (h : Space l hd w) (hw : w ≤ v) : Space l hd v := by
  refine ⟨?_, h.score.trans_le hw, ?_, h.gridHeaders, h.pointers, h.templates,
    h.repairHeaders, h.repairStart, h.repairEnd, h.outputFit.mono hw⟩
  · exact ⟨h.chooser.rawBelow, h.chooser.tableBelow, h.chooser.descriptorsBelow,
      h.chooser.selectorFits.mono hw, h.chooser.rankBelow, h.chooser.outputFits.mono hw⟩
  · exact ⟨h.grid.masks, h.grid.temp, h.grid.records, h.grid.header,
      h.grid.output.mono hw, h.grid.columns.mono hw, h.grid.tag.mono hw,
      fun i => (h.grid.keys i).trans_le hw⟩

def initialSlots : Fin 42 → Fin 265 := ![
  chooseBank (ChooseRoutesRAM.initBank SelectorInit.cursor),
  chooseBank (ChooseRoutesRAM.initBank SelectorInit.limit),
  chooseBank (ChooseRoutesRAM.initBank SelectorInit.one),
  chooseBank (ChooseRoutesRAM.greedyBank DepthHeaders.headers),
  chooseBank (ChooseRoutesRAM.greedyBank DepthHeaders.ranks),
  chooseBank (ChooseRoutesRAM.greedyBank DepthHeaders.alphabet),
  chooseBank (ChooseRoutesRAM.greedyBank DepthHeaders.ceiling),
  chooseBank (ChooseRoutesRAM.greedyBank DepthHeaders.one),
  chooseBank (ChooseRoutesRAM.greedyBank DepthHeaders.two),
  chooseBank (ChooseRoutesRAM.greedyBank DepthHeaders.three),
  chooseBank (ChooseRoutesRAM.greedyBank DepthHeaders.four),
  chooseBank (ChooseRoutesRAM.greedyBank DepthHeaders.cursor),
  chooseBank (ChooseRoutesRAM.greedyBank DepthHeaders.limit),
  chooseBank (ChooseRoutesRAM.routeBank (RoutePass.side)),
  chooseBank (ChooseRoutesRAM.routeBank (RoutePass.cells)),
  chooseBank (ChooseRoutesRAM.routeBank (RoutePass.source)),
  chooseBank (ChooseRoutesRAM.routeBank (RoutePass.choices)),
  chooseBank (ChooseRoutesRAM.routeBank (RoutePass.dest)),
  chooseBank (ChooseRoutesRAM.routeBank (RoutePass.one)),
  chooseBank (ChooseRoutesRAM.routeBank (RoutePass.colors)),
  chooseBank (ChooseRoutesRAM.routeBank (RoutePass.lookupBank OrbitLookup.alphabetSize)),
  chooseBank (ChooseRoutesRAM.routeBank (RoutePass.lookupBank OrbitLookup.orbitSize)),
  chooseBank (ChooseRoutesRAM.routeBank (RoutePass.lookupBank OrbitLookup.tableBase)),
  chooseBank (ChooseRoutesRAM.routeBank (RoutePass.cursor)),
  gridBank GridStep.cursor,
  gridBank GridStep.limit,
  gridBank GridStep.one,
  gridBank GridStep.output,
  repairBank (RepairRAM.routeBank (RoutePass.side)),
  repairBank (RepairRAM.routeBank (RoutePass.cells)),
  repairBank (RepairRAM.routeBank (RoutePass.source)),
  repairBank (RepairRAM.routeBank (RoutePass.choices)),
  repairBank (RepairRAM.routeBank (RoutePass.dest)),
  repairBank (RepairRAM.routeBank (RoutePass.one)),
  repairBank (RepairRAM.routeBank (RoutePass.colors)),
  repairBank (RepairRAM.routeBank (RoutePass.lookupBank OrbitLookup.alphabetSize)),
  repairBank (RepairRAM.routeBank (RoutePass.lookupBank OrbitLookup.orbitSize)),
  repairBank (RepairRAM.routeBank (RoutePass.lookupBank OrbitLookup.tableBase)),
  repairBank (RepairRAM.routeBank (RoutePass.cursor)),
  repairBank (RepairRAM.packetBank TablePacketStream.cursor),
  repairBank (RepairRAM.packetBank TablePacketStream.limit),
  repairBank (RepairRAM.packetBank TablePacketStream.one)]

def waitingValues (l : Layout) : Fin 42 → ℕ := ![
  l.selectorDesc,
  0,
  1,
  l.origin,
  l.origin + 3 * l.side,
  letters,
  2 ^ scoreWordWidth l.side l.unit,
  1,
  2,
  3,
  4,
  0,
  l.side,
  l.side,
  l.side * l.side,
  l.raw,
  l.origin + 3 * l.side,
  l.grid.masks,
  1,
  24,
  letters,
  6 ^ 24,
  l.routeTable,
  0,
  l.gridDesc,
  0,
  1,
  l.output,
  l.side,
  l.side * l.side,
  l.raw,
  l.origin + 3 * l.side,
  l.repairOffsets,
  1,
  24,
  letters,
  6 ^ 24,
  l.repairPointers,
  0,
  l.repairDesc,
  0,
  1]

noncomputable def initialValues (l : Layout) (hd : l.active ≤ l.side) : Fin 42 → ℕ :=
  Function.update (Function.update (Function.update (waitingValues l) 1
      (l.selectorDesc + (SelectorInit.indices (blocks l)).length * SelectorInit.registers.length)) 25
      (l.gridDesc + (jobs l hd).length * GridHeaders.registers.length)) 40
      (l.repairDesc + (packets l).length * TablePacketStream.registers.length)

private theorem initialSlots_injective : Function.Injective initialSlots := by decide

noncomputable def initialRegs (l : Layout) (hd : l.active ≤ l.side) : Fin 265 → ℕ :=
  Function.extend initialSlots (initialValues l hd) (fun _ => 0)

/-- The three descriptor limits are filled by the geometry generator. -/
noncomputable def waitingRegs (l : Layout) : Fin 265 → ℕ :=
  Function.extend initialSlots (waitingValues l) (fun _ => 0)

theorem set_descriptor_limits (l : Layout) (hd : l.active ≤ l.side) :
    Function.update (Function.update (Function.update (waitingRegs l) (initialSlots 1)
      (l.selectorDesc + (SelectorInit.indices (blocks l)).length * SelectorInit.registers.length))
      (initialSlots 25) (l.gridDesc + (jobs l hd).length * GridHeaders.registers.length))
      (initialSlots 40) (l.repairDesc + (packets l).length * TablePacketStream.registers.length) =
        initialRegs l hd := by
  unfold initialRegs initialValues waitingRegs
  simp only [initialSlots_injective.extend_update]

theorem initial_registers (l : Layout) (hd : l.active ≤ l.side) (rank : EvenWires ≃ Fin letters) (mem : ℕ → ℕ) :
    Registers l hd rank ⟨initialRegs l hd, mem⟩ := by
  have h (i : Fin 42) : initialRegs l hd (initialSlots i) = initialValues l hd i :=
    initialSlots_injective.extend_apply _ _ i
  exact ⟨⟨h 0, h 1, h 2, ⟨h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10⟩, h 11, h 12,
    ⟨h 13, h 14, h 15, h 16, h 17, h 18, h 19, h 20, h 21, h 22⟩, h 23⟩,
    h 24, h 25, h 26, h 27, ⟨h 28, h 29, h 30, h 31, h 32, h 33, h 34, h 35, h 36, h 37⟩,
    h 38, h 39, h 40, h 41⟩

theorem initial_registers_of_regs (l : Layout) (hd : l.active ≤ l.side) (rank : EvenWires ≃ Fin letters)
    (x : Data 265) (h : x.regs = initialRegs l hd) : Registers l hd rank x := by
  rcases x with ⟨regs, mem⟩
  change regs = initialRegs l hd at h
  subst regs
  exact initial_registers l hd rank mem

theorem append_registers_left {m n : ℕ} (left : Fin m → ℕ) (right : Fin n → ℕ) (mem : ℕ → ℕ) :
    ((⟨Fin.append left right, mem⟩ : Data (m + n)).comap (Fin.castAdd n)).regs = left :=
  funext (Fin.append_left left right)

theorem append_registers_right {m n : ℕ} (left : Fin m → ℕ) (right : Fin n → ℕ) (mem : ℕ → ℕ) :
    ((⟨Fin.append left right, mem⟩ : Data (m + n)).comap (Fin.natAdd m)).regs = right :=
  funext (Fin.append_right left right)

end Rubik.Cube.Slotnet61.CoreRAM
