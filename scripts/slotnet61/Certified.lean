module

public import Rubik.Slotnet61GroupedCertificate24.All
public import Rubik.Slotnet61GroupedCertificate16.All
public import Rubik.Slotnet61LookaheadEvenSolver
public import Rubik.Slotnet61LookaheadOddSolver
public import Rubik.Counting
import Mathlib.Tactic

/-! The checked lookahead tables give the asymptotic 13.49133 slice-turn bound. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Certified

open Filter Cslib.WordRAM
open scoped Topology

noncomputable def tables : PacketTable :=
  ⟨firstChoices, secondChoices, firstValid, secondValid⟩

theorem rates : CertifiedRates tables.policy :=
  tables.certifiedRates firstCounts secondCounts

set_option maxRecDepth 32768 in
set_option exponentiation.threshold 2048 in
private theorem countingConstant_lower : (1855 / 144 : ℝ) < cubeCountingConstant := by
  have hb : (1 : ℝ) < 2 := one_lt_two
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1855 : ℕ) := pow_pos (zero_lt_two : (0 : ℝ) < 2) (1855 : ℕ)
  have hn : orbitColorCount = 3246670537110000 := by decide
  have hp : (2 : ℝ) ^ (1855 : ℕ) < (orbitColorCount : ℝ) ^ (36 : ℕ) := by
    rw [hn, show (1855 : ℕ) = 5 * 371 by decide, pow_mul]
    norm_num
  have h : Real.logb 2 ((2 : ℝ) ^ (1855 : ℕ)) < Real.logb 2 ((orbitColorCount : ℝ) ^ (36 : ℕ)) :=
    Real.logb_lt_logb hb hpos hp
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hb] at h
  norm_num at h
  unfold cubeCountingConstant lg
  linarith only [h]

/-- The leading move coefficient divided by the counting lower bound is below 1.04731. -/
theorem move_ratio_lt : moveCoefficient / cubeCountingConstant < 104731 / 100000 := by
  have hl := countingConstant_lower
  apply (div_lt_iff₀ (show 0 < cubeCountingConstant by linarith)).mpr
  unfold moveCoefficient
  linarith

theorem even_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (moveCoefficient + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) :=
  even_cube_upper_of_rates rates ε hε

theorem odd_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      ∃ word : List (Odd.Move m), Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
        (word.length : ℝ) ≤ (moveCoefficient + ε) *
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
          (moveCoefficient + ε) * (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) :=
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
        Odd.execute word q = Odd.solved ∧ (word.length : ℝ) ≤ (moveCoefficient + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) :=
  OddSolver.solve_eventually (bound := Odd.exceptionalConstant)
    (Fintype.equivFin (Odd.Sticker 1)) le_rfl rates sampleRanking ε hε

/-- With its first switch off, the first finisher accepts every four-of-eight
palette except three complementary pairs. The numbers encode the marked wires as bits. -/
theorem first_finisher_off_iff (x : BitVec 8) (hx : x.cpop.toNat = 4) :
    let off := (fun _ : Bool => refinedFinishFirst[0] false) :: refinedFinishFirst.tail
    TwoOptionNetwork.Routes (off.map fun options b => Rubik.eval Network.bitSwap (options b)) x 15#8 ↔
      min x.toNat (255 - x.toNat) ∉ ([60, 75, 78] : List Nat) := by
  dsimp only
  rw [← TwoOptionNetwork.binaryReachable_testBit]
  revert x
  decide +kernel

/-- The checked 24-wire routing table uses at most four splitter words at each cut. -/
theorem first_bank_uses_four (s : Fin 8) :
    ∃ t : Fin 8, t.val < 4 ∧ Certificate24.bank.split s = Certificate24.bank.split t := by
  by_cases h : s.val < 4
  · exact ⟨s, h, rfl⟩
  · refine ⟨0, by decide, ?_⟩
    have hs : s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
    rcases hs with rfl | rfl | rfl | rfl <;> rfl

end Rubik.Cube.Slotnet61.Lookahead.Certified
