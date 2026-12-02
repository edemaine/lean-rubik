module

public import Rubik.Slotnet61LookaheadJointWord
public import Rubik.Slotnet61LookaheadJointParameters
import Mathlib.Tactic

/-! Translate certified finite counts for the joint policy to slice-turn rates. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

private theorem card_joint_domain (a b c : Nat) :
    Fintype.card ((Fin a × Fin b) × Fin c) = a * b * c := by
  simp only [Fintype.card_prod, Fintype.card_fin]

private theorem card_joint_domain_with_palettes (a b c : Nat) :
    Fintype.card (((Fin a × Fin b) × Fin c) × (Fin a × Fin a)) = a * b * c * (a * a) := by
  simp only [Fintype.card_prod, Fintype.card_fin]

theorem jointKey_card : Fintype.card JointKey = 662585823900 :=
  (card_joint_domain paletteSize firstPacketSize coarseSecondSize).trans
    (by norm_num [paletteSize, firstPacketSize, coarseSecondSize])

theorem jointColoring_card : Fintype.card BalancedColoring = 3246670537110000 :=
  (Fintype.card_congr jointDomain).symm.trans
    ((card_joint_domain_with_palettes paletteSize firstPacketSize coarseSecondSize).trans
      (by norm_num [paletteSize, firstPacketSize, coarseSecondSize]))

theorem JointTable.certifiedRates (p : JointTable)
    (first : ∀ i : Fin 61, i.val < 31 → (jointParameters i).limit < (jointParameters i).width →
      (Finset.univ.filter fun k => p.firstEvent i.val (jointParameters i).complement k).card ≤
        (jointParameters i).numerator)
    (tail : ∀ i : Fin 61, 31 ≤ i.val → (jointParameters i).limit < (jointParameters i).width →
      (∑ x : CoarseTail, p.outputMass x * p.tailCount (i.val - 31) (jointParameters i).complement x) ≤
        (jointParameters i).numerator) :
    @CertifiedRates jointBudget _ p.policy := by
  intro i hs
  change (jointParameters i).limit < (jointParameters i).width at hs
  by_cases hi : i.val < 31
  · have hd : (jointParameters i).denominator = Fintype.card JointKey :=
      ((by decide : ∀ j : Fin 61, j.val < 31 → (jointParameters j).limit < (jointParameters j).width →
        (jointParameters j).denominator = 662585823900) i hi hs).trans jointKey_card.symm
    exact @event_rate_from_count jointBudget i _ _ _ hd (first i hi hs) (@JointTable.count_first jointBudget p i hi)
  · have hh := Nat.le_of_not_gt hi
    have hd : (jointParameters i).denominator = Fintype.card BalancedColoring :=
      ((by decide : ∀ j : Fin 61, 31 ≤ j.val → (jointParameters j).limit < (jointParameters j).width →
        (jointParameters j).denominator = 3246670537110000) i hh hs).trans jointColoring_card.symm
    exact @event_rate_from_count jointBudget i _ _ _ hd (tail i hh hs) (congrArg (· * Fintype.card BalancedColoring)
      (@JointTable.count_second jointBudget p i hh))

end Rubik.Cube.Slotnet61.Lookahead
