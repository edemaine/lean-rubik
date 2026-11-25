module

public import Rubik.OddHTMPhaseCount
public import Rubik.OddHTMPhaseDecode
public meta import Rubik.OddHTMCoverTable
import Mathlib.Tactic

/-! The finite domain of valid job coordinates is exactly the reachable
phase-one space. In particular every selected key has a word representative. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

theorem cubeGroup_word {p : PositionPerm} (hp : p ∈ cubeGroup) :
    ∃ w : List Turn, eval action w = p := by
  let words : Subgroup PositionPerm :=
    { carrier := Set.range (eval action)
      one_mem' := ⟨[], eval_nil action⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨b ++ a, eval_append action b a⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨undo inverseTurn a, eval_undo action inverseTurn inverseTurn_action a⟩ }
  have hwords : cubeGroup ≤ words := by
    rw [cubeGroup, Subgroup.closure_le]
    intro g hg
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨[t], eval_singleton action t⟩
  exact hwords hp

abbrev ValidJobKey :=
  ↥middleMasks.toFinset × ↥flipMasks.toFinset × TwistKey

theorem decodeReachableKey_mem (k : reachablePhaseKeys) :
    (decodeJobKey k.val).1.1 ∈ middleMasks.toFinset ∧
      (decodeJobKey k.val).1.2 ∈ flipMasks.toFinset := by
  obtain ⟨p, hp⟩ := k.property
  change phaseOne p.val = k.val at hp
  obtain ⟨w, hw⟩ := cubeGroup_word p.property
  rw [← hp, ← hw, decodeJobKey_word]
  simp only [List.mem_toFinset]
  have hv := wordEdgePattern_valid w
  exact ⟨mem_middleMasks _ (packFamily_four _ hv .y), mem_flipMasks _ (packFlips_even _ hv)⟩

def decodeReachableKey (k : reachablePhaseKeys) : ValidJobKey :=
  let key := decodeJobKey k.val
  (⟨key.1.1, (decodeReachableKey_mem k).1⟩, ⟨key.1.2, (decodeReachableKey_mem k).2⟩, key.2)

def ValidJobKey.unpack (k : ValidJobKey) : CoverKey × TwistKey :=
  ((k.1.val, k.2.1.val), k.2.2)

theorem decodeReachableKey_injective : Function.Injective decodeReachableKey := by
  intro a b h
  obtain ⟨p, hp⟩ := a.property
  obtain ⟨q, hq⟩ := b.property
  change phaseOne p.val = a.val at hp
  change phaseOne q.val = b.val at hq
  obtain ⟨u, hu⟩ := cubeGroup_word p.property
  obtain ⟨v, hv⟩ := cubeGroup_word q.property
  have hk := congrArg ValidJobKey.unpack h
  change decodeJobKey a.val = decodeJobKey b.val at hk
  rw [← hp, ← hq, ← hu, ← hv, decodeJobKey_word, decodeJobKey_word] at hk
  apply Subtype.ext
  rw [← hp, ← hq, ← hu, ← hv]
  exact phaseOne_of_jobKey_eq hk

private theorem cover_mask_cardinalities :
    middleMasks.toFinset.card = 495 ∧ flipMasks.toFinset.card = 2048 := by
  rw [List.toFinset_card_of_nodup middleMasks_nodup,
    List.toFinset_card_of_nodup flipMasks_nodup, middleMasks_length, flipMasks_length]
  exact ⟨rfl, rfl⟩

theorem validJobKey_card : Nat.card ValidJobKey = 2217093120 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_coe, cover_mask_cardinalities.1, cover_mask_cardinalities.2,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]
  decide

theorem decodeReachableKey_bijective : Function.Bijective decodeReachableKey :=
  (Nat.bijective_iff_injective_and_card _).mpr
    ⟨decodeReachableKey_injective, reachablePhaseKeys_card.trans validJobKey_card.symm⟩

theorem exists_word_of_jobKey (k : ValidJobKey) : ∃ w : List Turn, jobKey w = k.unpack := by
  obtain ⟨p, h⟩ := decodeReachableKey_bijective.2 k
  obtain ⟨g, hg⟩ := p.property
  change phaseOne g.val = p.val at hg
  obtain ⟨w, hw⟩ := cubeGroup_word g.property
  have hk := congrArg ValidJobKey.unpack h
  change decodeJobKey p.val = k.unpack at hk
  rw [← hg, ← hw, decodeJobKey_word] at hk
  exact ⟨w, hk⟩

end Rubik.Cube.Odd.HTM
