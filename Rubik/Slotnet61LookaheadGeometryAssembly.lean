module

public import Rubik.Slotnet61LookaheadCore
public import Rubik.Slotnet61LookaheadSelectorStream
public import Rubik.Slotnet61LookaheadCache
public import Rubik.Slotnet61GeometryAssembly
import Mathlib.Tactic

/-! Connect the generated geometry arrays to the lookahead core. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.GeometryAssembly

open Cslib.WordRAM IntegerScores DepthPass
open Rubik.Cube.Slotnet61.CoreRAM (Layout packets)
open Lookahead.Core (Geometry blocks jobs)

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

structure Fixed (l : Layout) (rareTable : ℕ) (policy : RoutingPolicy) (rank : EvenWires ≃ Fin letters)
    (mem : ℕ → ℕ) : Prop where
  routes : ∀ i < OrbitLookup.tableLength, mem (l.routeTable + i) = RouteRAM.table policy rank.symm i
  rare : ∀ i < OrbitLookup.tableLength, mem (rareTable + i) = TrialRecord.table policy rank.symm i
  pointers : ∀ k : OrbitLookup.Key, mem (l.repairPointers + k.index) = RepairRAM.offset k
  repairs : RepairRAM.TemplateMemory rank.symm l.repairTable mem

/-- Combine the computed descriptors and cache contents with the fixed lookup
tables. The initialized depth headers and ranks use the same addresses as
the greedy sweep. -/
theorem geometry_of_generated (l : Layout) (hd : l.active ≤ l.side) (hu : 0 < l.unit) (hW : 0 < l.width)
    (rareTable : ℕ) (policy : RoutingPolicy) (rank : EvenWires ≃ Fin letters) (mem : ℕ → ℕ) (weightBase : ℕ)
    (hfixed : Fixed l rareTable policy rank mem)
    (hselector : Block.HoldsList l.selectorDesc
      (SelectorSetup.words hd l.unit l.width l.raw rareTable l.origin rank) mem)
    (hheader : ∀ j : Fin l.side, Block.HoldsList (l.origin + 3 * j.val)
      (SelectorSetup.depthHeader l.grid l.origin j) mem)
    (hUnset : ∀ j : Fin l.side, mem (l.origin + 3 * l.side + j.val) = letters)
    (hRanks : ∀ k : Fin letters, mem (l.origin + 4 * l.side + k.val) = k.val)
    (hCache : ∀ s, Cache.Memory l.side l.active l.width l.unit
      (CacheSetup.weightBase l.side weightBase s) (CacheSetup.stageBase l.side l.origin s) s mem)
    (hGrid : ∀ k : Fin (Core.jobs l hd).length,
      Block.HoldsList (l.gridDesc + k.val * GridHeaders.registers.length)
        ((GridHeaders.fieldsFor (GridRAM.parameters l.unit) l.grid ((Core.jobs l hd).get k)).map Prod.snd) mem)
    (hRepair : ∀ k : Fin (packets l).length,
      Block.HoldsList (l.repairDesc + k.val * TablePacketStream.registers.length)
        ((TablePacketStream.fields l.repairTable ((packets l).get k)).map Prod.snd) mem) :
    Geometry l rareTable policy hd rank mem := by
  have hSelectors := hselector
  rw [SelectorWorker.full_stream_eq (u := l.unit) hd hu hW rank] at hSelectors
  refine ⟨⟨?_, hRanks, hUnset, ?_⟩, hfixed.routes, hfixed.rare, ?_, hGrid, hfixed.pointers, hfixed.repairs, hRepair⟩
  · intro j
    have h := hheader j
    have h0 := h.get 0 (by change 0 < 3; decide)
    rw [Nat.add_zero] at h0
    exact ⟨h0, h.get 1 (by change 1 < 3; decide), h.get 2 (by change 2 < 3; decide)⟩
  · intro policy scramble e he c
    rw [Scores.product_unset]
    let idx := ((firstRow e).val * l.side + e.column.val) * letters + (rank c).val
    have h := hCache e.stage
    obtain ⟨hIdx, hHeight⟩ := DenseCacheSetup.cacheValueFor selectionStages (fun i => blockWidth i l.unit)
      (fun i => width_positive i hu) hd hW rank e he c
    have hm := h.cache idx hIdx
    rw [hHeight] at hm
    have heq : (SelectorLayout.layout l.origin rank).cache (e, c) =
        CacheSetup.stageBase l.side l.origin e.stage + idx := by
      unfold SelectorLayout.layout CacheSetup.stageBase cacheIndex DenseCacheSetup.length idx
      dsimp only
      ring
    rw [heq]
    exact hm
  · let f (i : DepthPass.SelectorInit.Index (Core.blocks l)) :=
      (SelectorInit.fields l.unit l.raw rareTable l.origin rank i).map Prod.snd
    have hf (i : DepthPass.SelectorInit.Index (Core.blocks l)) : (f i).length = DepthPass.SelectorInit.registers.length := by
      change ((SelectorInit.fields l.unit l.raw rareTable l.origin rank i).map Prod.snd).length = _
      rw [List.length_map, ← SelectorInit.fields_registers l.unit l.raw rareTable l.origin rank i,
        List.length_map]
    exact (RAMDescriptorWriter.holds_records_iff f hf).mp hSelectors

end Rubik.Cube.Slotnet61.Lookahead.GeometryAssembly
