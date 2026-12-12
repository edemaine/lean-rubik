module

public import Rubik.Slotnet61LookaheadSetupInput
public import Rubik.Slotnet61LookaheadCoreInput
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Run geometry generation before a solver, and hand over the actual ends
of its three descriptor arrays. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Prepend

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass
open Lookahead.Core
open Rubik.Cube.Slotnet61.CoreRAM (Layout packets initialSlots append_registers_left append_registers_right)

abbrev geometryBank {r : ℕ} (i : Fin 2677) : Fin (2677 + r) := Fin.castAdd r i
abbrev solverBank {r : ℕ} (i : Fin r) : Fin (2677 + r) := Fin.natAdd 2677 i

private theorem separate {r : ℕ} (i : Fin 2677) (j : Fin r) : geometryBank i ≠ solverBank j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 2677 + j.val at hv
  have := i.isLt
  omega

def install {r : ℕ} (coreBank : Fin 265 → Fin r) : Code .standard (2677 + r) :=
  let s := solverBank (coreBank (initialSlots 1))
  let g := solverBank (coreBank (initialSlots 25))
  let p := solverBank (coreBank (initialSlots 40))
  let se := geometryBank Setup.selectorEnd
  let ge := geometryBank Setup.gridEnd
  let pe := geometryBank Setup.repairEnd
  ram[s ← se; g ← ge; p ← pe]

def setup {r : ℕ} (coreBank : Fin 265 → Fin r) : Code .standard (2677 + r) :=
  .seq (Setup.code.rename geometryBank) (install coreBank)

def code {r : ℕ} (coreBank : Fin 265 → Fin r) (solver : Code .standard r) : Code .standard (2677 + r) :=
  .seq (setup coreBank) (solver.rename solverBank)

noncomputable def prepare {m d raw floor r : ℕ} (_hd : d ≤ m) (policy : RoutingPolicy) (rank : EvenWires ≃ Fin letters) (p : Data r) :
    Data (2677 + r) :=
  ⟨Fin.append (Setup.registers (allocate m d raw floor) floor) p.regs,
    Setup.inputMemory (allocate m d raw floor) floor policy rank p.mem⟩

def timeCoeff : ℕ := Setup.timeCoeff + 3

private theorem geometry_width_mono {l : Layout} {w v : ℕ}
    (h : Setup.Width l w) (hw : w ≤ v) : Setup.Width l v :=
  ⟨h.side.mono hw, h.block.mono hw, h.alloc.mono hw, h.score.trans hw,
    fun i => ⟨(h.grid i).dim.mono hw, (h.grid i).input.mono hw, (h.grid i).scratch.mono hw,
      (h.grid i).sentinel.mono hw, (h.grid i).dispatch.mono hw⟩,
    fun i => (h.bits i).mono hw⟩

set_option maxHeartbeats 1000000 in
theorem exec {m d raw floor prior r w : ℕ} (hd : d ≤ m) (hm : 488 ≤ m + 1)
    (hu : 0 < integerWidthUnitFor defaultBits (m + 1)) (hBase : 0 < integerWidthUnit (m + 1)) (policy : RoutingPolicy)
    (rank : EvenWires ≃ Fin letters) (coreBank : Fin 265 → Fin r) (hi : Function.Injective coreBank)
    (p : Data r) (hRegs : (p.comap coreBank).regs = waitingRegs (allocate m d raw floor))
    (hRaw : raw + 24 * (m * m) ≤ floor)
    (hw : Core.wordWidth (allocate m d raw floor) hd prior ≤ w) :
    let l := allocate m d raw floor
    ∃ y, ExecWithin w (setup coreBank) (prepare (raw := raw) (floor := floor) hd policy rank p) y
        (timeCoeff * (m + 1) ^ 2) ∧
      Core.Geometry l floor policy hd rank y.mem ∧ ((y.comap solverBank).comap coreBank).regs = initialRegs l hd ∧
      (∀ j : Fin r, (∀ i, coreBank i ≠ j) → (y.comap solverBank).regs j = p.regs j) ∧
      ∀ a < floor, y.mem a = p.mem a := by
  intro l
  let x := prepare (raw := raw) (floor := floor) hd policy rank p
  have hx : (x.comap geometryBank).regs = Setup.registers l floor :=
    append_registers_left (Setup.registers l floor) p.regs x.mem
  have hxP : (x.comap solverBank).regs = p.regs :=
    append_registers_right (Setup.registers l floor) p.regs x.mem
  obtain ⟨z, hz, ⟨hG, hg, hs, hp, hframe⟩, hzReg⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 2677 r)
      (Setup.exec hd hm hu hBase policy rank (x.comap geometryBank) (Setup.ready l floor _ hx)
        (Setup.input_tables m d raw floor policy rank p.mem) (geometry_width_mono (Setup.setup_width hd hu (pow_pos (Nat.mul_pos (by decide) hBase) _) hRaw) hw) hRaw)
  let c : Fin 265 → Fin (2677 + r) := solverBank ∘ coreBank
  let s := l.selectorDesc + (DepthPass.SelectorInit.indices (Core.blocks l)).length * DepthPass.SelectorInit.registers.length
  let g := l.gridDesc + (Core.jobs l hd).length * GridHeaders.registers.length
  let t := l.repairDesc + (packets l).length * TablePacketStream.registers.length
  let s' := c (initialSlots 1)
  let g' := c (initialSlots 25)
  let t' := c (initialSlots 40)
  let y := ((z.set s' s).set g' g).set t' t
  have hC : c.Injective := (Fin.natAdd_injective r 2677).comp hi
  have hzS : z.regs (geometryBank Setup.selectorEnd) = s := hs
  have hzG : z.regs (geometryBank Setup.gridEnd) = g := hg
  have hzT : z.regs (geometryBank Setup.repairEnd) = t := hp
  have hn₁ : geometryBank Setup.gridEnd ≠ solverBank (coreBank (initialSlots 1)) :=
    separate _ (coreBank (initialSlots 1))
  have hn₂ : geometryBank Setup.repairEnd ≠ solverBank (coreBank (initialSlots 1)) :=
    separate _ (coreBank (initialSlots 1))
  have hn₃ : geometryBank Setup.repairEnd ≠ solverBank (coreBank (initialSlots 25)) :=
    separate _ (coreBank (initialSlots 25))
  have he : ExecWithin w (install coreBank) z y 3 := by
    ram_eval [install, y, s', g', t', c, hzS, hzG, hzT, hn₁, hn₂, hn₃, Function.comp_apply]
  have hdyn : (z.comap c).regs = waitingRegs l := by
    rw [← hRegs]
    funext i
    exact (hzReg _ (fun j => separate j (coreBank i))).trans (congrFun hxP (coreBank i))
  have hInstalled : (y.comap c).regs = initialRegs l hd := by
    unfold y s' g' t'
    simp only [Data.comap_set hC, Data.set_regs, hdyn]
    exact set_descriptor_limits l hd
  refine ⟨y, (hz.seq he).mono ?_, hG, hInstalled, ?_, ?_⟩
  · have hsq : 1 ≤ (m + 1) ^ 2 := pow_pos (Nat.succ_pos _) _
    unfold timeCoeff
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_left 3 hsq
    omega
  · intro j hj
    have hne (i : Fin 265) : solverBank j ≠ c i :=
      fun he => hj i ((Fin.natAdd_injective r 2677 he).symm)
    exact (Data.set_regs_of_ne (hne _) _).trans ((Data.set_regs_of_ne (hne _) _).trans
      ((Data.set_regs_of_ne (hne _) _).trans
        ((hzReg _ (fun i => separate i j)).trans (congrFun hxP j))))
  · intro a ha
    exact (hframe a ha).trans (Setup.inputMemory_input l floor policy rank p.mem ha)

end Rubik.Cube.Slotnet61.Lookahead.Prepend
