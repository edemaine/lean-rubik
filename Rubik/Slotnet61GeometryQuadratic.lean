module

public import Rubik.Slotnet61EvenGeometryRAM
public import Rubik.Slotnet61OddGeometryRAM

/-! The quadratic word-RAM bounds with geometry generation, using fixed
enumerations of the finite reference cubes and the sample alphabet. -/

public section

namespace Rubik.Cube.Slotnet61

open Cslib.WordRAM Filter

/-- Even cubes admit the improved move bound in quadratic word-RAM time, including geometry setup. -/
theorem even_raw_quadratic_with_geometry (ε : ℝ) (hε : 0 < ε) :
    let e := Fintype.equivFin (Sticker 1)
    let n := Fintype.card (Sticker 1)
    let bound := exceptionalConstant
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      let l := EvenRAM.layout m n bound
      let q := execute scramble solved
      ∃ y suffix,
        ExecWithin (EvenGeometryRAM.wordWidth m n bound) EvenGeometryRAM.code
          (EvenGeometryRAM.prepare bound e sampleRanking q) y ((PrependGeometry.timeCoeff + EvenRAM.timeCoeff bound) * (m + 1) ^ 2) ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        let z := y.comap PrependGeometry.solverBank
        z.regs (EvenRAM.solveBank CoreRAM.dest) = l.output + suffix.length ∧
        let word := EvenRAM.decodePrefix m n bound z ++ sampleRows (EvenRAM.samples m n bound sampleRanking z) ++ suffix
        Solves word q ∧ (word.length : ℝ) ≤
          (13884 / 1000 + ε) * (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) :=
  EvenGeometryRAM.solve_eventually (bound := exceptionalConstant)
    (Fintype.equivFin (Sticker 1)) le_rfl sampleRanking ε hε

/-- Odd cubes admit the improved move bound in quadratic word-RAM time, including geometry and padding setup. -/
theorem odd_raw_quadratic_with_geometry (ε : ℝ) (hε : 0 < ε) :
    let e := Fintype.equivFin (Odd.Sticker 1)
    let n := Fintype.card (Odd.Sticker 1)
    let bound := Odd.exceptionalConstant
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      let l := OddRAM.layout m n bound
      let q := Odd.execute scramble Odd.solved
      ∃ (y : Data 1149) (suffix : List (Move (m + 1))),
        ExecWithin (OddGeometryRAM.wordWidth m n bound) OddGeometryRAM.code
          (OddGeometryRAM.prepare bound e sampleRanking q) y ((PrependGeometry.timeCoeff + 410 + OddRAM.timeCoeff bound) * (m + 2) ^ 2) ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        let z := (y.comap PrependGeometry.solverBank).comap OddPaddingSetup.solverBank
        z.regs (OddRAM.solveBank CoreRAM.dest) = l.output + suffix.length ∧
        let word := OddRAM.decodePrefix m n bound z ++ sampleOddRows (OddRAM.samples m n bound sampleRanking z) ++
          suffix.map Odd.collapseMove
        Odd.execute word q = Odd.solved ∧ (word.length : ℝ) ≤ (13884 / 1000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) :=
  OddGeometryRAM.solve_eventually (bound := Odd.exceptionalConstant)
    (Fintype.equivFin (Odd.Sticker 1)) le_rfl sampleRanking ε hε

end Rubik.Cube.Slotnet61
