module

public import Rubik.Slotnet61RawQuadratic
public import Rubik.Slotnet61LookaheadPrepend
public import Rubik.Slotnet61LookaheadEvenRAM
import all Rubik.Slotnet61EvenGeometryRAM
import Mathlib.Tactic

/-! The even solver starts from raw colors and size-independent lookup tables.
The running time accounts for writing the geometry descriptors. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.EvenSolver

open Cslib.WordRAM IntegerScores Filter
open Rubik.Cube.Slotnet61.EvenRAM (solveBank preprocessBank decodePrefix preprocessMemory)
open CoreRAM (dest append_registers_left append_registers_right)
open scoped Topology

def code : Code .standard 3065 := Prepend.code solveBank EvenRAM.code

/-- A logarithmic word width determined from the input dimensions and fixed table sizes. -/
def wordWidth (m n bound : ℕ) : ℕ :=
  (RawSolverRAM.constantWords n bound + 2).log2 + Core.extraWords.log2 + 179200000267 * ((m + 1).log2 + 1) + 67

noncomputable def prepare {m n : ℕ} (bound : ℕ) (e : Sticker 1 ≃ Fin n)
    (policy : RoutingPolicy) (rank : EvenWires ≃ Fin letters) (q : State m) : Data 3065 :=
  let pre := RawSolverRAM.prepare 1 bound e q
  let p := ⟨Fin.append pre.regs (Core.waitingRegs (EvenRAM.layout m n bound)),
    preprocessMemory (m := m) (n := n) bound pre⟩
  Prepend.prepare (raw := 0) (floor := RawSolverRAM.outputBase m 1 n bound) (le_rfl : m ≤ m) policy rank p

private theorem separate (i : Fin 265) (j : Fin 123) :
    solveBank i ≠ preprocessBank j := by
  intro h
  have hv := congrArg Fin.val h
  change 123 + i.val = j.val at hv
  have := j.isLt
  omega

/-- Quadratic native execution including the complete geometry setup. -/
theorem solve_eventually {n bound : ℕ} (e : Sticker 1 ≃ Fin n) (hb : exceptionalConstant ≤ bound)
    {policy : RoutingPolicy} (rates : CertifiedRates policy) (rank : EvenWires ≃ Fin letters) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      let l := EvenRAM.layout m n bound
      let q := execute scramble solved
      ∃ (y : Data 3065) (suffix : List (Move m)),
        ExecWithin (wordWidth m n bound) code (prepare bound e policy rank q) y
          ((Prepend.timeCoeff + EvenRAM.timeCoeff bound) * (m + 1) ^ 2) ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        let z := y.comap Prepend.solverBank
        z.regs (solveBank dest) = l.output + suffix.length ∧
        let word := decodePrefix m n bound z ++ sampleRows (EvenRAM.samples m n bound rank z) ++ suffix
        Solves word q ∧ (word.length : ℝ) ≤
          (1363744 / 100000 + ε) * (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  filter_upwards [EvenRAM.bounds_eventually n bound ε hε, eventually_ge_atTop (487 : ℕ)] with m hbnd hm
  intro scramble
  obtain ⟨hside, hu, hbase, htime, hw, hmoves⟩ := hbnd
  let l := EvenRAM.layout m n bound
  let q := execute scramble solved
  let pre := RawSolverRAM.prepare 1 bound e q
  let p : Data 388 := ⟨Fin.append pre.regs (Core.waitingRegs l),
    preprocessMemory (m := m) (n := n) bound pre⟩
  let f := RawSolverRAM.outputBase m 1 n bound
  have hp : (p.comap solveBank).regs = Core.waitingRegs l :=
    append_registers_right pre.regs (Core.waitingRegs l) p.mem
  have hp' : (p.comap preprocessBank).regs = pre.regs :=
    append_registers_left pre.regs (Core.waitingRegs l) p.mem
  have hc : 0 + 24 * (m * m) ≤ f := by
    simpa only [Nat.zero_add] using RawSolverRAM.colors_below_output m 1 n bound
  obtain ⟨x, hx, hg, hcore, hregs, hmem⟩ := Prepend.exec
    (prior := RawSolverRAM.wordWidth m 1 n bound) le_rfl (by omega) hu hbase policy rank solveBank
    (Fin.natAdd_injective 265 123) p hp hc hw
  let x' := x.comap Prepend.solverBank
  have hr : RawSolverRAM.InputRegisters m 1 n bound (x'.comap preprocessBank) :=
    (RawSolverRAM.prepared_registers e q).frame_registers (funext fun i =>
      (hregs _ (fun j => separate j i)).trans (congrFun hp' i))
  have hraw : RawSolverRAM.PreprocessMemory 1 bound e q x'.mem :=
    (RawSolverRAM.prepared_memory e q).preprocess.frame (fun a ha hf =>
      (hmem a hf).trans (ite_eq_left ha))
  obtain ⟨z, suffix, hz, hword, hdest, hsolve, hlength⟩ :=
    EvenRAM.exec_from hside hu hbase rates e hb rank hw scramble x' hr hraw hcore hg
  obtain ⟨y, hy, hproj, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 388 2677)
    (Q := fun y' => y' = z) ⟨z, hz, rfl⟩
  have ht := Nat.add_le_add_left htime (Prepend.timeCoeff * (m + 1) ^ 2)
  rw [← Nat.add_mul] at ht
  refine ⟨y, suffix, (hx.seq hy).mono ht, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Data.mem hproj).symm ▸ hword
  · simpa only [hproj] using hdest
  · simpa only [hproj] using hsolve
  · simpa only [hproj] using hlength.trans hmoves

end Rubik.Cube.Slotnet61.Lookahead.EvenSolver
