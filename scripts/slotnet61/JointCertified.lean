module

public import Rubik.Slotnet61JointCertificate.Prefix
public import Rubik.Slotnet61JointCertificate.Second
public import Rubik.Slotnet61JointCertificate.MassChecked
public import Rubik.Slotnet61LookaheadBound

/-! The checked joint lookahead policy gives the asymptotic 13.49024 slice-turn bound. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.JointCertified

open Filter Finset Rubik.PackedDigits
open scoped Topology

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem mass_eq : jointPrefix.tail = expectedMass := by
  decide +kernel

private theorem certifiedFirst (i : Fin 61) (hi : i.val < 31)
    (active : (jointParameters i).limit < (jointParameters i).width) :
    digit 64 i.val jointPrefix.first ≤ (jointParameters i).numerator :=
  (by decide +kernel : ∀ i : Fin 61, i.val < 31 →
    (jointParameters i).limit < (jointParameters i).width →
    digit 64 i.val jointPrefix.first ≤ (jointParameters i).numerator) i hi active

noncomputable def policy : RoutingPolicy :=
  (prefixPolicy (windowRoots jointPrefix.rows jointPrefix.size_eq) valid
    (fun h => by rw [valid_bit, tailLane_weight]; decide)
    (windowRoots_checked valid jointPrefix.rows jointPrefix.size_eq jointPrefix.checked)
    jointSecondChoices jointSecondValid).cover.table.policy

theorem rates : @CertifiedRates jointBudget _ policy :=
  prefixWindowsRates valid jointPrefix.rows jointPrefix.size_eq valid_bit jointPrefix.checked
    jointSecondChoices jointSecondValid massBit
    (fun h => by rw [jointPrefix.tail_eq, mass_eq]; exact expectedMass_digit h)
    (fun i hi active => by rw [jointPrefix.first_eq]; exact certifiedFirst i hi active)
    jointSecondCounts

theorem even_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (1349024 / 100000 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) :=
  @even_cube_upper_of_rates_for jointBudget _ joint_width_coefficient _ rates ε hε

theorem odd_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      ∃ word : List (Odd.Move m), Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
        (word.length : ℝ) ≤ (1349024 / 100000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) :=
  @odd_cube_upper_of_rates_for jointBudget _ joint_width_coefficient _ rates ε hε

end Rubik.Cube.Slotnet61.Lookahead.JointCertified
