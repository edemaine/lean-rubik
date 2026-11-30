module

public import Rubik.Slotnet61GeometryImage
public import Rubik.Slotnet61RepairDescriptors
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Prepend the repair header generator to a solver leaving those headers blank. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RepairSetup

open Cslib.WordRAM CoreRAM IntegerScores

def generatorBank {r : ℕ} (i : Fin 17) : Fin (17 + r) := Fin.castAdd r i
def solverBank {r : ℕ} (i : Fin r) : Fin (17 + r) := Fin.natAdd 17 i

def code {r : ℕ} (solver : Code .standard r) : Code .standard (17 + r) :=
  .seq (RepairDescriptors.code.rename generatorBank) (solver.rename solverBank)

def registers (l : Layout) : Fin 17 → ℕ :=
  ![0, l.side * l.side, l.repairDesc, l.side, l.active, l.width, l.repairOffsets,
    l.repairTable, 0, 1, 18, 0, 0, 0, 0, 0, 0]

noncomputable def stop (l : Layout) : ℕ :=
  l.repairDesc + (packets l).length * TablePacketStream.registers.length

noncomputable def prepare {r : ℕ} (l : Layout) (p : Data r) : Data (17 + r) :=
  ⟨Fin.append (registers l) p.regs, fun a =>
    if l.repairDesc ≤ a ∧ a < stop l then 0 else p.mem a⟩

private theorem banks_separate {r : ℕ} (i : Fin 17) (j : Fin r) : generatorBank i ≠ solverBank j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = 17 + j.val at he
  have := i.isLt
  omega

theorem prepare_exec {w r : ℕ} (l : Layout) (p : Data r)
    (hs : Fits w (l.repairOffsets + l.side * l.side))
    (hd : Fits w (l.repairDesc + 7 * (l.side * l.side)))
    (hheaders : ∀ i : Fin (packets l).length,
      Block.HoldsList (l.repairDesc + i.val * TablePacketStream.registers.length)
        ((TablePacketStream.fields l.repairTable ((packets l).get i)).map Prod.snd) p.mem) :
    ∃ y, ExecWithin w (RepairDescriptors.code.rename generatorBank)
      (prepare l p) y (35 * (l.side * l.side) + 2) ∧ y.comap solverBank = p := by
  let x := prepare l p
  have hr (i : Fin 17) : (x.comap generatorBank).regs i = registers l i :=
    congrFun (CoreRAM.append_registers_left (registers l) p.regs x.mem) i
  have hreg : RepairDescriptors.Registers (x.comap generatorBank)
      l.side l.active l.width l.repairOffsets l.repairTable :=
    ⟨hr 1, hr 3, hr 4, hr 5, hr 6, hr 7, hr 8, hr 9, hr 10⟩
  obtain ⟨z, hz, ⟨_, hmem, hframe⟩, hregs⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 17 r)
      (RepairDescriptors.exec_headers (out := l.repairDesc) (x.comap generatorBank) hreg
        (hr 0) (hr 2) hs hd)
  let f := fun i : TablePacketStream.Item l.side => (TablePacketStream.fields l.repairTable i).map Prod.snd
  have hlen (i : TablePacketStream.Item l.side) : (f i).length = TablePacketStream.registers.length := rfl
  let xs := (packets l).flatMap f
  have hxlen : xs.length = (packets l).length * TablePacketStream.registers.length :=
    RAMDescriptorWriter.records_length _ f hlen
  have hp : Block.HoldsList l.repairDesc xs p.mem :=
    (RAMDescriptorWriter.holds_records_iff f hlen).mpr hheaders
  have hq : Block.HoldsList l.repairDesc xs z.mem :=
    (RAMDescriptorWriter.holds_records_iff f hlen).mpr hmem
  refine ⟨z, hz, Data.ext ?_ ?_⟩
  · funext j
    exact (hregs (solverBank j) (fun i => banks_separate i j)).trans
      (congrFun (CoreRAM.append_registers_right (registers l) p.regs x.mem) j)
  · funext a
    change z.mem a = p.mem a
    by_cases h : l.repairDesc ≤ a ∧ a < stop l
    · let j := a - l.repairDesc
      have hh := h.2
      have he : l.repairDesc + j = a := Nat.add_sub_of_le h.1
      have hj : j < xs.length := by rw [hxlen]; unfold stop at hh; omega
      rw [← he]
      exact (hq.get j hj).trans (hp.get j hj).symm
    · have hh : a < l.repairDesc ∨ stop l ≤ a := by omega
      exact (hframe a hh).trans (ite_eq_right h)

/-- Run the same solver after generating its repair records. -/
theorem exec {w r t : ℕ} (l : Layout) (solver : Code .standard r) (p y : Data r)
    (hs : Fits w (l.repairOffsets + l.side * l.side))
    (hd : Fits w (l.repairDesc + 7 * (l.side * l.side)))
    (hheaders : ∀ i : Fin (packets l).length,
      Block.HoldsList (l.repairDesc + i.val * TablePacketStream.registers.length)
        ((TablePacketStream.fields l.repairTable ((packets l).get i)).map Prod.snd) p.mem)
    (hsolve : ExecWithin w solver p y t) :
    ∃ z, ExecWithin w (code solver) (prepare l p) z (35 * (l.side * l.side) + 2 + t) ∧
      z.comap solverBank = y := by
  obtain ⟨x, hx, he⟩ := prepare_exec l p hs hd hheaders
  have hinj : Function.Injective (solverBank (r := r)) :=
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  obtain ⟨z, hz, hp, _⟩ := ExecWithin.rename_post hinj
    (Q := fun result => result = y) ⟨y, he.symm ▸ hsolve, rfl⟩
  exact ⟨z, hx.seq hz, hp⟩

end Rubik.Cube.Slotnet61.RepairSetup
