module

public import Rubik.FlatFourChoiceEmitRAM
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Compose the even flat-cube solver from raw orbit words to physical
moves. The input uses dimension-dependent headers and fixed tables. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.EvenRAM

open Cslib.WordRAM

def coreBank (i : Fin 159) : Fin 387 := Fin.castLE (by decide) i
def emitBank (i : Fin 228) : Fin 387 := Fin.natAdd 159 i
private theorem coreBank_inj : Function.Injective coreBank := Fin.castLE_injective (by decide)
private theorem emitBank_inj : Function.Injective emitBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def code : Code .standard 387 :=
  .seq (CoreRAM.code.rename coreBank) (EmitRAM.code.rename emitBank)

structure Layout (m u : ℕ) where
  routes : CoreRAM.Layout m u
  moves : EmitRAM.Layout

structure Input {m u : ℕ} (l : Layout m u) (W : ℕ) (q : Board (Fin m) (Fin m)) (hu : 0 < u)
    (x : Data 387) : Prop where
  routes : CoreRAM.Input l.routes W q hu (x.comap coreBank)
  moves : ∀ y : Data 228, y.regs = (x.comap emitBank).regs →
    (∀ p < l.routes.prep.picks, y.mem p = x.mem p) →
    CoreRAM.Picks (u := u) q l.routes.prep.picks y.mem →
    CoreRAM.ReadyPlanes q hu l.routes.planes y.mem →
    EmitRAM.Input l.moves W q hu y

/-- With the geometric headers and lookup tables installed, a single
native program computes a solution from the raw orbit coloring. -/
theorem exec {m u W : ℕ} (l : Layout m u) (q : Board (Fin m) (Fin m))
    (x : Data 387) (hu : 0 < u) (h : Input l W q hu x) (hm : 0 < m) (hu64 : 64 ≤ u)
    (hw : wide u ≤ m) (hb : m.log2 + 1 ≤ 2 * dense u) (hq : ∀ i j, valid (q i j) = true) :
    ∃ y word, ExecWithin W code x y (16120 * m ^ 2 + 18) ∧
      y.regs (emitBank EmitRAM.dest) = l.moves.output + word.length ∧
      Block.HoldsList l.moves.output (word.map GroupedRAM.encodeMove) y.mem ∧
      execute word q = (fun _ _ => solved) ∧ (word.length : ℝ) ≤ budget m u := by
  obtain ⟨a, ha, ⟨haPicks, haPlanes, haFrame⟩, haReg⟩ := ExecWithin.rename_post coreBank_inj
    (CoreRAM.exec l.routes q (x.comap coreBank) hu h.routes hm hu64 hw)
  have har : (a.comap emitBank).regs = (x.comap emitBank).regs := funext (fun i =>
    haReg _ (fun j he => by have hv := congrArg Fin.val he; change j.val = 159 + i.val at hv; omega))
  obtain ⟨y, hy, ⟨hyOut, hyWord⟩, _⟩ := ExecWithin.rename_post emitBank_inj
    (EmitRAM.exec l.moves q (a.comap emitBank) hu (h.moves _ har haFrame haPicks haPlanes) hm hw hb)
  exact ⟨y, EmitRAM.moveWord q hm hu, (ha.seq hy).mono (by omega), hyOut, hyWord,
    EmitRAM.execute_moveWord q hm hu hq, EmitRAM.moveWord_length q hm hu hu64 hq⟩

end Rubik.Flat.FourChoice.EvenRAM
