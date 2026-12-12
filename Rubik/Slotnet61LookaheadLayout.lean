module

public import Rubik.Slotnet61LookaheadCore
public import Rubik.Slotnet61LookaheadSortTime
public import Rubik.Slotnet61GeometryStorage
import Mathlib.Tactic

/-! Allocate the lookahead solver's arrays from its dimensions. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Core

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass
open Rubik.Cube.Slotnet61.CoreRAM (Layout packets setupScratchWords)

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

def allocate (m d raw floor : ℕ) : Layout :=
  let u := integerWidthUnitFor defaultBits (m + 1)
  let W := (176 * integerWidthUnit (m + 1)) ^ 2
  let routeTable := floor + OrbitLookup.tableLength
  let repairPointers := routeTable + OrbitLookup.tableLength
  let repairTable := repairPointers + OrbitLookup.tableLength
  let selectorDesc := repairTable + RepairRAM.templateWords + setupScratchWords m
  let gridDesc := selectorDesc + (122 * letters ^ 2 * m ^ 2) * DepthPass.SelectorInit.registers.length
  let repairDesc := gridDesc + (305 * (m + 1)) * GridHeaders.registers.length
  let origin := repairDesc + (m * m) * TablePacketStream.registers.length
  let mask := SelectorLayout.wordLimit origin m
  let offset := mask + (m + 1) * m
  let temp := offset + m * m
  let records := temp + 2 * m
  ⟨⟨m, d, W, u, mask, temp, records⟩, raw, routeTable, origin, selectorDesc, gridDesc, repairPointers,
    repairTable, repairDesc, offset, records + m⟩

def wordLimit (l : Layout) (hd : l.active ≤ l.side) : ℕ :=
  l.output + gridTime l hd + 144 * (l.side * l.side) + 18 * (l.side + 1) + l.side + l.width + 246

def wordWidth (l : Layout) (hd : l.active ≤ l.side) (prior : ℕ) : ℕ :=
  max prior (max ((wordLimit l hd).log2 + 1) (Scores.wordWidth l.side l.unit))

theorem allocate_descriptor_space {m d raw floor : ℕ} (hd : d ≤ m)
    (hu : 0 < integerWidthUnitFor defaultBits (m + 1)) (hW : 0 < (176 * integerWidthUnit (m + 1)) ^ 2) :
    let l := allocate m d raw floor
    l.repairTable + RepairRAM.templateWords ≤ l.selectorDesc ∧
      l.selectorDesc + (DepthPass.SelectorInit.indices (blocks l)).length * DepthPass.SelectorInit.registers.length ≤ l.gridDesc ∧
      l.gridDesc + (jobs l hd).length * GridHeaders.registers.length ≤ l.repairDesc ∧
      l.repairDesc + (packets l).length * TablePacketStream.registers.length ≤ l.origin := by
  intro l
  refine ⟨Nat.le_add_right .., ?_, ?_, ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (SelectorInit.indices_length_le (W := l.width) hu (activeDepths m d))) _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (GeometryEnumeration.gridJobs_length_leFor hd (GridRAM.parameters l.unit).width hW)) _
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (RepairRAM.items_length_le ..)) _

theorem allocate_space {m d raw floor w : ℕ} (hd : d ≤ m)
    (hu : 0 < integerWidthUnitFor defaultBits (m + 1)) (hW : 0 < (176 * integerWidthUnit (m + 1)) ^ 2)
    (hraw : raw + 24 * (m * m) ≤ floor) :
    Space (allocate m d raw floor) floor hd (wordWidth (allocate m d raw floor) hd w) := by
  let l := allocate m d raw floor
  let b := wordWidth l hd w
  change Space l floor hd b
  have hFit : Fits b (wordLimit l hd) := by
    have h : Fits ((wordLimit l hd).log2 + 1) (wordLimit l hd) :=
      (Nat.log2_lt (by unfold wordLimit; omega)).mp (Nat.lt_succ_self _)
    exact h.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hOut : Fits b (l.output + gridTime l hd + 144 * (m * m)) :=
    hFit.of_le (show l.output + gridTime l hd + 144 * (m * m) ≤ wordLimit l hd from
      by change l.output + gridTime l hd + 144 * (m * m) ≤ _; unfold wordLimit; change _ ≤ l.output + gridTime l hd + 144 * (m * m) + 18 * (m + 1) + m + l.width + 246; omega)
  obtain ⟨htemplates, hSel, hGrid, hOrigin⟩ := allocate_descriptor_space (raw := raw) (floor := floor) hd hu hW
  change l.repairTable + RepairRAM.templateWords ≤ l.selectorDesc at htemplates
  change l.selectorDesc + (DepthPass.SelectorInit.indices (blocks l)).length * DepthPass.SelectorInit.registers.length ≤ l.gridDesc at hSel
  change l.gridDesc + (jobs l hd).length * GridHeaders.registers.length ≤ l.repairDesc at hGrid
  change l.repairDesc + (packets l).length * TablePacketStream.registers.length ≤ l.origin at hOrigin
  have htable : l.routeTable + OrbitLookup.tableLength = l.repairPointers := rfl
  have hpointers : l.repairPointers + OrbitLookup.tableLength = l.repairTable := rfl
  have hmasks : l.grid.masks + (m + 1) * m = l.repairOffsets := rfl
  have hrepair : l.repairOffsets + m * m = l.grid.temp := rfl
  have htemp : l.grid.temp + 2 * m = l.grid.records := rfl
  have hrecords : l.grid.records + m = l.output := rfl
  have hroute : l.routeTable = floor + OrbitLookup.tableLength := rfl
  have hlimit : SelectorLayout.wordLimit l.origin m = l.grid.masks := rfl
  have horig : l.origin + 4 * m ≤ l.grid.masks := by
    rw [← hlimit]
    unfold SelectorLayout.wordLimit SelectorLayout.termStart DepthPass.selectorStart DepthPass.cacheStart
    omega
  have hbelow : l.grid.temp ≤ l.output := by omega
  have hOF : Fits b l.output := hOut.of_le (by omega)
  have hscore : Scores.wordWidth l.side l.unit ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, horig, ?_⟩, hscore, ⟨?_, htemp.le, hrecords.le, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, hmasks.le, hrepair.le, hOut⟩
  · exact hraw.trans (by change floor ≤ l.origin; omega)
  · omega
  · omega
  · omega
  · change Fits b (SelectorLayout.wordLimit l.origin m)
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
    have hi := (default_width_bounds i l.unit).2
    change blockWidth i l.unit + (l.side + 1).log2 + 1 < b
    apply lt_of_lt_of_le _ hscore
    change blockWidth i l.unit ≤ Scores.exponent l.unit at hi
    unfold Scores.wordWidth
    omega
  · omega
  · omega
  · omega
  · exact hOrigin

/-- Adequate address and score widths remain adequate on a wider RAM. -/
theorem Space.mono {l : Layout} {floor : ℕ} {hd : l.active ≤ l.side} {w v : ℕ}
    (h : Space l floor hd w) (hw : w ≤ v) : Space l floor hd v := by
  refine ⟨?_, h.score.trans hw, ?_, h.gridHeaders, h.pointers, h.templates,
    h.repairHeaders, h.repairStart, h.repairEnd, h.outputFit.mono hw⟩
  · exact ⟨h.chooser.rawBelow, h.chooser.rareBelow, h.chooser.tableBelow, h.chooser.descriptorsBelow,
      h.chooser.selectorFits.mono hw, h.chooser.rankBelow, h.chooser.outputFits.mono hw⟩
  · exact ⟨h.grid.masks, h.grid.temp, h.grid.records, h.grid.header,
      h.grid.output.mono hw, h.grid.columns.mono hw, h.grid.tag.mono hw,
      fun i => (h.grid.keys i).trans_le hw⟩

end Rubik.Cube.Slotnet61.Lookahead.Core
