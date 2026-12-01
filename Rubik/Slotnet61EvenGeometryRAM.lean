module

public import Rubik.Slotnet61RawQuadratic
public import Rubik.Slotnet61PrependGeometry
import Mathlib.Tactic

/-! The even solver starts from raw colors and size-independent lookup tables.
The running time accounts for writing the geometry descriptors. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.EvenGeometryRAM

open Cslib.WordRAM IntegerScores CoreRAM Filter

def code : Code .standard 1115 := PrependGeometry.code EvenRAM.solveBank EvenRAM.code

/-- A logarithmic word width determined from the input dimensions and fixed table sizes. -/
def wordWidth (m n bound : ℕ) : ℕ :=
  (RawSolverRAM.constantWords n bound + 2).log2 + CoreRAM.extraWords.log2 + 3730 * ((m + 1).log2 + 1) + 67

noncomputable def prepare {m n : ℕ} (bound : ℕ) (e : Sticker 1 ≃ Fin n)
    (rank : EvenWires ≃ Fin letters) (q : State m) : Data 1115 :=
  let pre := RawSolverRAM.prepare 1 bound e q
  let p := ⟨Fin.append pre.regs (waitingRegs (EvenRAM.layout m n bound)),
    EvenRAM.preprocessMemory (m := m) (n := n) bound pre⟩
  PrependGeometry.prepare (raw := 0) (floor := RawSolverRAM.outputBase m 1 n bound) (le_rfl : m ≤ m) rank p

private theorem separate (i : Fin 265) (j : Fin 123) :
    EvenRAM.solveBank i ≠ EvenRAM.preprocessBank j := by
  intro h
  have hv := congrArg Fin.val h
  change 123 + i.val = j.val at hv
  have := j.isLt
  omega

/-- Quadratic native execution including the complete geometry setup. -/
theorem solve_eventually {n bound : ℕ} (e : Sticker 1 ≃ Fin n) (hb : exceptionalConstant ≤ bound)
    (rank : EvenWires ≃ Fin letters) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      let l := EvenRAM.layout m n bound
      let q := execute scramble solved
      ∃ (y : Data 1115) (suffix : List (Move m)),
        ExecWithin (wordWidth m n bound) code (prepare bound e rank q) y
          ((PrependGeometry.timeCoeff + EvenRAM.timeCoeff bound) * (m + 1) ^ 2) ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        let z := y.comap PrependGeometry.solverBank
        z.regs (EvenRAM.solveBank CoreRAM.dest) = l.output + suffix.length ∧
        let word := EvenRAM.decodePrefix m n bound z ++ sampleRows (EvenRAM.samples m n bound rank z) ++ suffix
        Solves word q ∧ (word.length : ℝ) ≤
          (13928 / 1000 + ε) * (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  filter_upwards [EvenRAM.bounds_eventually n bound ε hε, eventually_ge_atTop (87 : ℕ)] with m hbnd hm
  intro scramble
  obtain ⟨hside, hu, htime, hw, hmoves⟩ := hbnd
  let l := EvenRAM.layout m n bound
  let q := execute scramble solved
  let pre := RawSolverRAM.prepare 1 bound e q
  let p : Data 388 := ⟨Fin.append pre.regs (waitingRegs l),
    EvenRAM.preprocessMemory (m := m) (n := n) bound pre⟩
  let f := RawSolverRAM.outputBase m 1 n bound
  have hp : (p.comap EvenRAM.solveBank).regs = waitingRegs l :=
    append_registers_right pre.regs (waitingRegs l) p.mem
  have hp' : (p.comap EvenRAM.preprocessBank).regs = pre.regs :=
    append_registers_left pre.regs (waitingRegs l) p.mem
  have hc : 0 + 24 * (m * m) ≤ f := by
    simpa only [Nat.zero_add] using RawSolverRAM.colors_below_output m 1 n bound
  obtain ⟨x, hx, hg, hcore, hregs, hmem⟩ := PrependGeometry.exec
    (prior := RawSolverRAM.wordWidth m 1 n bound) le_rfl (by omega) hu rank EvenRAM.solveBank
    (Fin.natAdd_injective 265 123) p hp hc hw
  let x' := x.comap PrependGeometry.solverBank
  have hr : RawSolverRAM.InputRegisters m 1 n bound (x'.comap EvenRAM.preprocessBank) :=
    (RawSolverRAM.prepared_registers e q).frame_registers (funext fun i =>
      (hregs _ (fun j => separate j i)).trans (congrFun hp' i))
  have hraw : RawSolverRAM.PreprocessMemory 1 bound e q x'.mem :=
    (RawSolverRAM.prepared_memory e q).preprocess.frame (fun a ha hf =>
      (hmem a hf).trans (ite_eq_left ha))
  obtain ⟨z, suffix, hz, hword, hdest, hsolve, hlength⟩ :=
    EvenRAM.exec_from hside hu e hb rank hw scramble x' hr hraw hcore hg
  obtain ⟨y, hy, hproj, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 388 727)
    (Q := fun y' => y' = z) ⟨z, hz, rfl⟩
  have ht := Nat.add_le_add_left htime (PrependGeometry.timeCoeff * (m + 1) ^ 2)
  rw [← Nat.add_mul] at ht
  refine ⟨y, suffix, (hx.seq hy).mono ht, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Data.mem hproj).symm ▸ hword
  · simpa only [hproj] using hdest
  · simpa only [hproj] using hsolve
  · simpa only [hproj] using hlength.trans hmoves

end Rubik.Cube.Slotnet61.EvenGeometryRAM
