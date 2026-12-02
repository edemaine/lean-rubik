module

public import Rubik.Slotnet61Certificate24.All
public import Rubik.Slotnet61Certificate16.All

/-! The checked lookahead tables give the asymptotic 13.63975 slice-turn bound. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Certified

open Filter
open scoped Topology

noncomputable def tables : PacketTable :=
  ⟨firstChoices, secondChoices, firstValid, secondValid⟩

theorem rates : CertifiedRates tables.policy :=
  tables.certifiedRates firstCounts secondCounts

theorem even_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (1363975 / 100000 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) :=
  even_cube_upper_of_rates rates ε hε

theorem odd_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      ∃ word : List (Odd.Move m), Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
        (word.length : ℝ) ≤ (1363975 / 100000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) :=
  odd_cube_upper_of_rates rates ε hε

end Rubik.Cube.Slotnet61.Lookahead.Certified
