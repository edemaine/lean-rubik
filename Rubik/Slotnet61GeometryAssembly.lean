module

public import Rubik.Slotnet61GeometryImage
public import Rubik.Slotnet61SelectorSetup
public import Rubik.Slotnet61RankSetup
import Mathlib.Tactic

/-! Interpret the generated arrays as the geometry consumed by the solver. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.CoreRAM

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

private theorem sparse_entry (l : Layout) (hd : l.active ≤ l.side) (hW : 0 < l.width)
    (e : Entry l.side) (he : e ∈ entries (blocks l)) : e.stage ∈ sparseStages := by
  change e ∈ entries (gridSelection l.unit l.width (activeDepths l.side l.active)) at he
  rw [← GeometryEnumeration.blocks_eq hd l.unit hW] at he
  obtain ⟨bs, hb, he'⟩ := List.mem_flatMap.mp he
  obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
  obtain ⟨c, _, heq⟩ := List.mem_map.mp he'
  have heq' : b.stage = e.stage := congrArg Entry.stage heq
  rw [← heq']
  obtain ⟨k, _, h⟩ := List.mem_flatMap.mp hb'
  obtain ⟨i, hi, h'⟩ := List.mem_flatMap.mp h
  obtain ⟨a, _, hstage⟩ := List.mem_map.mp h'
  exact (congrArg GeometryEnumeration.Block.stage hstage) ▸ hi

/-- Combine the computed descriptors and cache contents with the fixed lookup
tables. The initialized depth headers and ranks use the same addresses as
the greedy sweep. -/
theorem geometry_of_generated (l : Layout) (hd : l.active ≤ l.side) (hu : 0 < l.unit) (hW : 0 < l.width)
    (rank : EvenWires ≃ Fin letters) (mem : ℕ → ℕ) (weightBase : ℕ)
    (hfixed : FixedGeometry l rank mem)
    (hselector : Block.HoldsList l.selectorDesc
      (SelectorSetup.words hd l.unit l.width l.raw l.routeTable l.origin rank) mem)
    (hheader : ∀ j : Fin l.side, Block.HoldsList (l.origin + 3 * j.val)
      (SelectorSetup.depthHeader l.grid l.origin j) mem)
    (hUnset : ∀ j : Fin l.side, mem (l.origin + 3 * l.side + j.val) = letters)
    (hRanks : ∀ k : Fin letters, mem (l.origin + 4 * l.side + k.val) = k.val)
    (hCache : ∀ s ∈ sparseStages, CacheSetup.Memory l.side l.active l.width l.unit
      (CacheSetup.weightBase l.side weightBase s) (CacheSetup.stageBase l.side l.origin s) s mem)
    (hGrid : ∀ k : Fin (jobs l hd).length,
      Block.HoldsList (l.gridDesc + k.val * GridHeaders.registers.length)
        ((GridHeaders.fields l.grid ((jobs l hd).get k)).map Prod.snd) mem)
    (hRepair : ∀ k : Fin (packets l).length,
      Block.HoldsList (l.repairDesc + k.val * TablePacketStream.registers.length)
        ((TablePacketStream.fields l.repairTable ((packets l).get k)).map Prod.snd) mem) :
    Geometry l hd rank mem := by
  have hSelectors := hselector
  unfold SelectorSetup.words at hSelectors
  rw [SelectorDepth.full_stream_eq (u := l.unit) hd hW rank] at hSelectors
  refine ⟨⟨?_, hRanks, hUnset, ?_⟩, hfixed.routes, ?_, hGrid, hfixed.pointers, hfixed.repairs, hRepair⟩
  · intro j
    have h := hheader j
    have h0 := h.get 0 (by change 0 < 3; decide)
    rw [Nat.add_zero] at h0
    exact ⟨h0, h.get 1 (by change 1 < 3; decide), h.get 2 (by change 2 < 3; decide)⟩
  · intro scramble e he c
    rw [product_unset]
    let idx := ((firstRow e).val * l.side + e.column.val) * letters + (rank c).val
    have h := hCache e.stage (sparse_entry l hd hW e he)
    obtain ⟨hIdx, hHeight⟩ := DenseCacheSetup.cacheValue hd hu hW rank e he c
    have hm := h.cache idx hIdx
    rw [hHeight] at hm
    have heq : (DepthPass.layout l.origin rank).cache (e, c) =
        CacheSetup.stageBase l.side l.origin e.stage + idx := by
      unfold DepthPass.layout CacheSetup.stageBase cacheIndex DenseCacheSetup.length idx
      dsimp only
      ring
    rw [heq]
    exact hm
  · let f (i : SelectorInit.Index (blocks l)) :=
      (SelectorInit.fields l.unit l.raw l.routeTable l.origin rank i).map Prod.snd
    have hf (i : SelectorInit.Index (blocks l)) : (f i).length = SelectorInit.registers.length := by
      change ((SelectorInit.fields l.unit l.raw l.routeTable l.origin rank i).map Prod.snd).length = _
      rw [List.length_map, ← SelectorInit.fields_registers l.unit l.raw l.routeTable l.origin rank i,
        List.length_map]
    exact (RAMDescriptorWriter.holds_records_iff f hf).mp hSelectors

end Rubik.Cube.Slotnet61.CoreRAM
