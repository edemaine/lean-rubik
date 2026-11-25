module

public import Rubik.OddHTMKernelPhaseExact

/-! The phase-one relabeling distinguishes exactly the cosets of the
ten-move subgroup, among reachable three-by-three positions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

theorem phaseCoordinates_injective : Function.Injective phaseCoordinates :=
  WordCertificate.phaseCoordinates_injective

theorem phaseCoordinates_card : Nat.card PhaseCoordinates = 19508428800 :=
  WordCertificate.phaseCoordinates_card

instance : Finite PhaseCoordinates := Nat.finite_of_card_ne_zero (by rw [phaseCoordinates_card]; decide)

theorem preservedPhase_order_le : Nat.card preservedPhase ≤ 19508428800 :=
  WordCertificate.preservedPhase_order_le

theorem phaseTwoGroup_eq : phaseTwoGroup = preservedPhase :=
  WordCertificate.phaseTwoGroup_eq

/-- All coordinate combinations occur, so one bitmap address per combination
suffices for the phase-two group. -/
theorem phaseCoordinates_bijective : Function.Bijective phaseCoordinates :=
  WordCertificate.phaseCoordinates_bijective

/-- Left multiplication updates the two permutations and the two middle-edge
images independently. -/
theorem phaseCoordinates_mul (a b : preservedPhase) :
    phaseCoordinates (a * b) =
      (markedPermutation a 3 .y * (phaseCoordinates b).1,
       markedPermutation a 2 .y * (phaseCoordinates b).2.1,
       (phaseCoordinates b).2.2.trans (markedPermutation a 2 .x).toEmbedding) := by
  rfl

/-- The phase key is the precise coset coordinate on reachable positions. -/
theorem phaseOne_eq_iff_phaseTwo {p q : PositionPerm} (hp : p ∈ cubeGroup) (hq : q ∈ cubeGroup) :
    phaseOne p = phaseOne q ↔ q⁻¹ * p ∈ phaseTwoGroup :=
  WordCertificate.phaseOne_eq_iff_phaseTwo hp hq

end Rubik.Cube.Odd.HTM
