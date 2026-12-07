module

public import Rubik.Slotnet61LookaheadLayout
public import Rubik.Slotnet61GeometryImage
import all Rubik.Slotnet61CoreInput
import Mathlib.Tactic

/-! The geometry passes supply the three descriptor ends to the core. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Core

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass
open Rubik.Cube.Slotnet61.CoreRAM (Layout packets initialSlots initialSlots_injective)

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

def waitingValues (l : Layout) : Fin 42 → ℕ := ![
  l.selectorDesc,
  0,
  1,
  l.origin,
  l.origin + 3 * l.side,
  letters,
  Scores.ceiling l.side l.unit,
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
      (l.selectorDesc + (DepthPass.SelectorInit.indices (blocks l)).length * DepthPass.SelectorInit.registers.length)) 25
      (l.gridDesc + (jobs l hd).length * GridHeaders.registers.length)) 40
      (l.repairDesc + (packets l).length * TablePacketStream.registers.length)

noncomputable def initialRegs (l : Layout) (hd : l.active ≤ l.side) : Fin 265 → ℕ :=
  Function.extend initialSlots (initialValues l hd) (fun _ => 0)

/-- The three descriptor limits are filled by the geometry generator. -/
noncomputable def waitingRegs (l : Layout) : Fin 265 → ℕ :=
  Function.extend initialSlots (waitingValues l) (fun _ => 0)

theorem set_descriptor_limits (l : Layout) (hd : l.active ≤ l.side) :
    Function.update (Function.update (Function.update (waitingRegs l) (initialSlots 1)
      (l.selectorDesc + (DepthPass.SelectorInit.indices (blocks l)).length * DepthPass.SelectorInit.registers.length))
      (initialSlots 25) (l.gridDesc + (jobs l hd).length * GridHeaders.registers.length))
      (initialSlots 40) (l.repairDesc + (packets l).length * TablePacketStream.registers.length) =
        initialRegs l hd := by
  unfold initialRegs initialValues waitingRegs
  simp only [initialSlots_injective.extend_update]

theorem initial_registers (l : Layout) (floor : ℕ) (hd : l.active ≤ l.side) (rank : EvenWires ≃ Fin letters) (mem : ℕ → ℕ) :
    Registers l floor hd rank ⟨initialRegs l hd, mem⟩ := by
  have h (i : Fin 42) : initialRegs l hd (initialSlots i) = initialValues l hd i :=
    initialSlots_injective.extend_apply _ _ i
  exact ⟨⟨h 0, h 1, h 2, ⟨h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10⟩, h 11, h 12,
    ⟨h 13, h 14, h 15, h 16, h 17, h 18, h 19, h 20, h 21, h 22⟩, h 23⟩,
    h 24, h 25, h 26, h 27, ⟨h 28, h 29, h 30, h 31, h 32, h 33, h 34, h 35, h 36, h 37⟩,
    h 38, h 39, h 40, h 41⟩

theorem initial_registers_of_regs (l : Layout) (floor : ℕ) (hd : l.active ≤ l.side) (rank : EvenWires ≃ Fin letters)
    (x : Data 265) (h : x.regs = initialRegs l hd) : Registers l floor hd rank x := by
  rcases x with ⟨regs, mem⟩
  change regs = initialRegs l hd at h
  subst regs
  exact initial_registers l floor hd rank mem

theorem geometry_frame {m d raw floor : ℕ} (hd : d ≤ m) (policy : RoutingPolicy)
    (rank : EvenWires ≃ Fin letters) {mem memory : ℕ → ℕ}
    (hg : Geometry (allocate m d raw floor) floor policy hd rank mem)
    (hf : ∀ a, floor ≤ a → memory a = mem a) :
    Geometry (allocate m d raw floor) floor policy hd rank memory := by
  let l := allocate m d raw floor
  let lc := SelectorLayout.layout (m := m) l.origin rank
  have hRoute : floor ≤ l.routeTable := Nat.le_add_right ..
  have hPoint : floor ≤ l.repairPointers := hRoute.trans (Nat.le_add_right ..)
  have hRepair : floor ≤ l.repairTable := hPoint.trans (Nat.le_add_right ..)
  have hDesc : floor ≤ l.selectorDesc := hRepair.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have hGrid : floor ≤ l.gridDesc := hDesc.trans (Nat.le_add_right ..)
  have hPackets : floor ≤ l.repairDesc := hGrid.trans (Nat.le_add_right ..)
  have hOrigin : floor ≤ l.origin := hPackets.trans (Nat.le_add_right ..)
  have hRank : floor ≤ lc.ranks := hOrigin.trans (Nat.le_add_right ..)
  have hFixed : floor ≤ lc.fixedRanks := hOrigin.trans (Nat.le_add_right ..)
  have hCache : floor ≤ cacheStart l.origin m := hOrigin.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have hholds (b : ℕ) (xs : List ℕ) (hb : floor ≤ b) (hs : Block.HoldsList b xs mem) :
      Block.HoldsList b xs memory := hs.frame fun a hlo _ => hf a (hb.trans hlo)
  have hchooser : ChooseRoutes.GeometryMemory lc (blocks l) memory := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      obtain ⟨h₀, h₁, h₂⟩ := hg.chooser.header j
      refine ⟨?_, ?_, ?_⟩
      · exact (hf _ (hOrigin.trans (Nat.le_add_right ..))).trans h₀
      · exact (hf _ (hOrigin.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans h₁
      · exact (hf _ (hOrigin.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans h₂
    · intro i
      exact (hf _ (hFixed.trans (Nat.le_add_right ..))).trans (hg.chooser.fixed i)
    · intro j
      exact (hf _ (hRank.trans (Nat.le_add_right ..))).trans (hg.chooser.unsetRanks j)
    · intro policy q e he c
      exact (hf _ (hCache.trans (Nat.le_add_right ..))).trans (hg.chooser.cache policy q e he c)
  refine ⟨hchooser, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (hf _ (hRoute.trans (Nat.le_add_right ..))).trans (hg.routeTable i hi)
  · intro i hi
    exact (hf _ (Nat.le_add_right ..)).trans (hg.rare i hi)
  · intro k
    exact hholds _ _ (hDesc.trans (Nat.le_add_right ..)) (hg.selectorHeaders k)
  · intro k
    exact hholds _ _ (hGrid.trans (Nat.le_add_right ..)) (hg.gridHeaders k)
  · intro k
    exact (hf _ (hPoint.trans (Nat.le_add_right ..))).trans (hg.pointers k)
  · refine ⟨?_, ?_⟩
    · intro k
      exact (hf _ (hRepair.trans (Nat.le_add_right ..))).trans (hg.templates.count k)
    · intro k
      exact hholds _ _ (hRepair.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
        (hg.templates.encoded k)
  · intro k
    exact hholds _ _ (hPackets.trans (Nat.le_add_right ..)) (hg.repairHeaders k)

end Rubik.Cube.Slotnet61.Lookahead.Core
