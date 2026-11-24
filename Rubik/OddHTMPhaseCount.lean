module

public import Rubik.OddHTMPhaseTwo
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! The number of different phase-one keys in the full three-by-three group. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def phaseTwoInCube : Subgroup cubeGroup := phaseTwoGroup.subgroupOf cubeGroup

theorem phaseTwoInCube_index : phaseTwoInCube.index = 2217093120 := by
  have hle : phaseTwoGroup ≤ cubeGroup := fun _ h => (phaseTwo_le_preservedPhase h).1
  have h : Nat.card phaseTwoInCube = 19508428800 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans phaseTwoGroup_order
  have : Finite phaseTwoInCube := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  rw [Subgroup.index_eq_card_div, h, cubeGroup_order]

def reachablePhaseKeys : Set (List (Option Axis)) := Set.range fun p : cubeGroup => phaseOne p.val

def keyOfCoset : (cubeGroup ⧸ phaseTwoInCube) → reachablePhaseKeys :=
  Quotient.lift (fun p : cubeGroup => ⟨phaseOne p.val, p, rfl⟩) (by
    intro p q hpq
    have he := (QuotientGroup.leftRel_apply (s := phaseTwoInCube)).mp hpq
    change p.val⁻¹ * q.val ∈ phaseTwoGroup at he
    exact Subtype.ext ((phaseOne_eq_iff_phaseTwo q.property p.property).mpr he).symm)

theorem keyOfCoset_bijective : Function.Bijective keyOfCoset := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q hpq
    have he : phaseOne p.val = phaseOne q.val := congrArg Subtype.val hpq
    have hm := (phaseOne_eq_iff_phaseTwo q.property p.property).mp he.symm
    apply Quotient.sound
    exact (QuotientGroup.leftRel_apply (s := phaseTwoInCube)).mpr hm
  · rintro ⟨key, p, rfl⟩
    exact ⟨Quotient.mk _ p, rfl⟩

theorem reachablePhaseKeys_card : Nat.card reachablePhaseKeys = 2217093120 := by
  rw [← Nat.card_congr (Equiv.ofBijective keyOfCoset keyOfCoset_bijective),
    ← Subgroup.index_eq_card]
  exact phaseTwoInCube_index

end Rubik.Cube.Odd.HTM
