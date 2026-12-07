module

public import Rubik.Slotnet61GroupedCertificate24.All
public import Rubik.Slotnet61GroupedCertificate16.All
public import Rubik.Slotnet61LookaheadEvenSolver
public import Rubik.Slotnet61LookaheadOddSolver

/-! The checked lookahead tables give the asymptotic 13.63744 slice-turn bound. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Certified

open Filter Cslib.WordRAM
open scoped Topology

noncomputable def tables : PacketTable :=
  ⟨firstChoices, secondChoices, firstValid, secondValid⟩

theorem rates : CertifiedRates tables.policy :=
  tables.certifiedRates firstCounts secondCounts

theorem even_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (1363744 / 100000 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) :=
  even_cube_upper_of_rates rates ε hε

theorem odd_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      ∃ word : List (Odd.Move m), Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
        (word.length : ℝ) ≤ (1363744 / 100000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) :=
  odd_cube_upper_of_rates rates ε hε

/-- Even cubes admit the improved move bound in quadratic word-RAM time, including geometry setup. -/
theorem even_ram_quadratic (ε : ℝ) (hε : 0 < ε) :
    let e := Fintype.equivFin (Sticker 1)
    let n := Fintype.card (Sticker 1)
    let bound := exceptionalConstant
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      let l := EvenRAM.layout m n bound
      let q := execute scramble solved
      ∃ y suffix,
        ExecWithin (EvenSolver.wordWidth m n bound) EvenSolver.code
          (EvenSolver.prepare bound e tables.policy sampleRanking q) y ((Prepend.timeCoeff + EvenRAM.timeCoeff bound) * (m + 1) ^ 2) ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        let z := y.comap Prepend.solverBank
        z.regs (Rubik.Cube.Slotnet61.EvenRAM.solveBank CoreRAM.dest) = l.output + suffix.length ∧
        let word := Rubik.Cube.Slotnet61.EvenRAM.decodePrefix m n bound z ++ sampleRows (EvenRAM.samples m n bound sampleRanking z) ++ suffix
        Solves word q ∧ (word.length : ℝ) ≤
          (1363744 / 100000 + ε) * (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) :=
  EvenSolver.solve_eventually (bound := exceptionalConstant)
    (Fintype.equivFin (Sticker 1)) le_rfl rates sampleRanking ε hε

/-- Odd cubes admit the improved move bound in quadratic word-RAM time, including geometry and padding setup. -/
theorem odd_ram_quadratic (ε : ℝ) (hε : 0 < ε) :
    let e := Fintype.equivFin (Odd.Sticker 1)
    let n := Fintype.card (Odd.Sticker 1)
    let bound := Odd.exceptionalConstant
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      let l := OddRAM.layout m n bound
      let q := Odd.execute scramble Odd.solved
      ∃ (y : Data 3099) (suffix : List (Move (m + 1))),
        ExecWithin (OddSolver.wordWidth m n bound) OddSolver.code
          (OddSolver.prepare bound e tables.policy sampleRanking q) y ((Prepend.timeCoeff + 410 + OddRAM.timeCoeff bound) * (m + 2) ^ 2) ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        let z := (y.comap Prepend.solverBank).comap OddPaddingSetup.solverBank
        z.regs (Rubik.Cube.Slotnet61.OddRAM.solveBank CoreRAM.dest) = l.output + suffix.length ∧
        let word := Rubik.Cube.Slotnet61.OddRAM.decodePrefix m n bound z ++ sampleOddRows (OddRAM.samples m n bound sampleRanking z) ++
          suffix.map Odd.collapseMove
        Odd.execute word q = Odd.solved ∧ (word.length : ℝ) ≤ (1363744 / 100000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) :=
  OddSolver.solve_eventually (bound := Odd.exceptionalConstant)
    (Fintype.equivFin (Odd.Sticker 1)) le_rfl rates sampleRanking ε hε

end Rubik.Cube.Slotnet61.Lookahead.Certified
