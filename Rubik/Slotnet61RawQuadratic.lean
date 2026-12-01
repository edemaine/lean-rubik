module

public import Rubik.Slotnet61EvenRAM
public import Rubik.Slotnet61OddRAM

/-! Quadratic deterministic word-RAM solvers with the improved move
coefficient, for even and odd cubes. The initial encoding includes geometry
descriptors and fixed lookup tables. The output retains the preprocessing
packets and sample ranks and stores the remaining encoded turns contiguously. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open IntegerScores Filter Cslib.WordRAM

noncomputable def sampleRanking : EvenWires ≃ Fin letters :=
  Fintype.equivFinOfCardEq letters_eq.symm

/-- The improved even-cube solver with a fixed reference enumeration. -/
theorem even_raw_quadratic (ε : ℝ) (hε : 0 < ε) :
    let e := Fintype.equivFin (Sticker 1)
    let n := Fintype.card (Sticker 1)
    let bound := exceptionalConstant
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      let l := EvenRAM.layout m n bound
      let q := execute scramble solved
      ∃ y suffix,
        ExecWithin (EvenRAM.wordWidth m n bound) EvenRAM.code
          (EvenRAM.prepare bound e sampleRanking q) y (EvenRAM.timeCoeff bound * (m + 1) ^ 2) ∧
        EvenRAM.wordWidth m n bound ≤ (RawSolverRAM.constantWords n bound + 2).log2 + CoreRAM.extraWords.log2 +
          3730 * ((m + 1).log2 + 1) + 67 ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        y.regs (EvenRAM.solveBank CoreRAM.dest) = l.output + suffix.length ∧
        let word := EvenRAM.decodePrefix m n bound y ++ sampleRows (EvenRAM.samples m n bound sampleRanking y) ++ suffix
        Solves word q ∧ (word.length : ℝ) ≤
          (13884 / 1000 + ε) * (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) :=
  EvenRAM.solve_eventually (bound := exceptionalConstant)
    (Fintype.equivFin (Sticker 1)) le_rfl sampleRanking ε hε

/-- The improved odd-cube solver with a fixed reference enumeration. -/
theorem odd_raw_quadratic (ε : ℝ) (hε : 0 < ε) :
    let e := Fintype.equivFin (Odd.Sticker 1)
    let n := Fintype.card (Odd.Sticker 1)
    let bound := Odd.exceptionalConstant
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      let l := OddRAM.layout m n bound
      let q := Odd.execute scramble Odd.solved
      ∃ (y : Data 410) (suffix : List (Move (m + 1))),
        ExecWithin (OddRAM.wordWidth m n bound) OddRAM.code
          (OddRAM.prepare bound e sampleRanking q) y (OddRAM.timeCoeff bound * (m + 2) ^ 2) ∧
        OddRAM.wordWidth m n bound ≤ (Odd.RawSolverRAM.constantWords n bound + 3).log2 + CoreRAM.extraWords.log2 +
          3732 * ((m + 2).log2 + 1) + 75 ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        y.regs (OddRAM.solveBank CoreRAM.dest) = l.output + suffix.length ∧
        let word := OddRAM.decodePrefix m n bound y ++ sampleOddRows (OddRAM.samples m n bound sampleRanking y) ++
          suffix.map Odd.collapseMove
        Odd.execute word q = Odd.solved ∧ (word.length : ℝ) ≤ (13884 / 1000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) :=
  OddRAM.solve_eventually (bound := Odd.exceptionalConstant)
    (Fintype.equivFin (Odd.Sticker 1)) le_rfl sampleRanking ε hε

end Rubik.Cube.Slotnet61
