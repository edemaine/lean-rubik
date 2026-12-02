module

public import Rubik.Slotnet61LookaheadPacketUse
public import Rubik.Slotnet61LookaheadCount
public import Rubik.Slotnet61LookaheadBound
import Mathlib.Tactic

/-! Use checked packets as a routing policy. Within a first-packet fiber,
the right group is changed by a fixed permutation. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network PackedChoose TwoOptionNetwork

structure PacketTable where
  first : Fin paletteSize → List Nat
  second : Fin paletteSize → List Nat
  first_ok : ∀ j, firstPacketCheck j.val (first j) = true
  second_ok : ∀ j, secondPacketCheck j.val (second j) = true

def PacketTable.firstWord (p : PacketTable) (key : FirstKey) : List Bool :=
  laneWord (p.first key.1) key.2.val

def PacketTable.secondWord (p : PacketTable) (key : SecondKey) : List Bool :=
  laneWord (p.second key.1) key.2.val

theorem PacketTable.firstWord_length (p : PacketTable) (key : FirstKey) :
    (p.firstWord key).length = 31 := by
  have h := (Bool.and_eq_true_iff.mp (p.first_ok key.1)).1
  exact (List.length_map _).trans (beq_iff_eq.mp h)

theorem PacketTable.secondWord_length (p : PacketTable) (key : SecondKey) :
    (p.secondWord key).length = 30 := by
  have h := (Bool.and_eq_true_iff.mp (p.second_ok key.1)).1
  exact (List.length_map _).trans (beq_iff_eq.mp h)

noncomputable def PacketTable.afterFirst (p : PacketTable) (key : FirstKey) (r : RightColoring) :
    Fin 24 → Color :=
  eval colorSwap (chosenSwaps firstPacketStages (p.firstWord key)) (firstDomain (key, r)).val

theorem PacketTable.afterFirst_code (p : PacketTable) (key : FirstKey) (r : RightColoring) :
    firstCode ∘ p.afterFirst key r = firstPacketTarget :=
  firstPacket_coded key r (p.first_ok key.1)

theorem PacketTable.afterFirst_flag (p : PacketTable) (key : FirstKey) (r : RightColoring) :
    firstFlag ∘ p.afterFirst key r = firstFlag ∘ orbitTarget := by
  have hf : firstFlag = (fun i : Fin 3 => decide (i < 2)) ∘ firstCode := by
    funext i
    fin_cases i <;> decide
  rw [hf, Function.comp_assoc, p.afterFirst_code]
  have he : firstCode ∘ orbitTarget = firstPacketTarget := by
    funext i
    fin_cases i <;> decide
  rw [Function.comp_assoc, he]

theorem PacketTable.afterFirst_reorders (p : PacketTable) (key : FirstKey) (r : RightColoring) :
    Reorders orbitTarget (p.afterFirst key r) :=
  (firstDomain (key, r)).property.trans ⟨_, colorSwap_word _ _⟩

noncomputable def PacketTable.remaining (p : PacketTable) (key : FirstKey) (r : RightColoring) :
    RightColoring :=
  ⟨p.afterFirst key r ∘ Fin.natAdd 8,
    ((p.afterFirst_reorders key r).restrict firstFlag firstLeftFlag firstRightFlag
      (p.afterFirst_flag key r)).2⟩

theorem PacketTable.first_finished (p : PacketTable) (key : FirstKey) (r : RightColoring) :
    (groups 8 16 Color) (p.afterFirst key r) = (pairTarget 0 1, (p.remaining key r).val) := by
  refine Prod.ext ?_ rfl
  funext i
  have hc := congrFun (p.afterFirst_code key r) (Fin.castAdd 16 i)
  have hd : ∀ c : Color, ∀ j : Fin 8,
      firstCode c = firstPacketTarget (Fin.castAdd 16 j) → c = pairTarget 0 1 j := by decide
  exact hd _ i hc

noncomputable def PacketTable.relative (p : PacketTable) (key : FirstKey) :
    Equiv.Perm (Fin 24) :=
  (wirePermutation (chosenSwaps firstPacketStages (p.firstWord key))).symm.trans
    (orderedPerm (n := 8) (m := 16) (unrank 24 8 (key.2.cast firstPacketSize_eq)))

theorem PacketTable.relative_action (p : PacketTable) (key : FirstKey) (r : RightColoring) :
    p.afterFirst key r = (joinColorings
      (paletteOrdinal (by decide : (0 : Color) ≠ 1) key.1, r)).val ∘ p.relative key := by
  rw [PacketTable.afterFirst, firstDomain_def, colorSwap_word]
  rfl

theorem PacketTable.relative_preserves (p : PacketTable) (key : FirstKey) (i : Fin 24) :
    ((p.relative key i).val < 8) ↔ i.val < 8 := by
  let y := paletteOrdinal (by decide : (0 : Color) ≠ 1) key.1
  have hy (j : Fin 8) : firstFlag (y.val j) = true := by
    rcases pair_values y j with he | he <;> rw [he] <;> decide
  have hr := congrFun (p.afterFirst_flag key referenceTail) i
  rw [p.relative_action] at hr
  change firstFlag (Fin.addCases y.val tailTarget (p.relative key i)) =
    firstFlag (Fin.addCases (pairTarget 0 1) tailTarget i) at hr
  rw [flag_of_group firstFlag hy firstRightFlag,
    flag_of_group firstFlag firstLeftFlag firstRightFlag] at hr
  exact decide_eq_decide.mp hr

theorem PacketTable.permuteRemaining (p : PacketTable) (key : FirstKey) :
    ∃ t : Equiv.Perm (Fin 16), ∀ r : RightColoring, p.remaining key r = permuteRight t r := by
  obtain ⟨_, t, _, ht⟩ := restrictWirePermutation (n := 8) (m := 16)
    (p.relative key) (p.relative_preserves key)
  refine ⟨t, fun r => Subtype.ext (funext fun i => ?_)⟩
  change p.afterFirst key r (Fin.natAdd 8 i) = r.val (t i)
  rw [p.relative_action, Function.comp_apply, ht]
  exact @Fin.addCases_right 8 16 (fun _ => Color)
    (paletteOrdinal (by decide : (0 : Color) ≠ 1) key.1).val r.val (t i)

noncomputable def PacketTable.pairedDomain (p : PacketTable) :
    BalancedColoring ≃ FirstKey × RightColoring :=
  firstDomain.symm.trans {
    toFun := fun (key, r) => (key, p.remaining key r)
    invFun := fun (key, r) => (key, (permuteRight (p.permuteRemaining key).choose).symm r)
    left_inv := fun (key, r) => Prod.ext rfl (by
      change (permuteRight (p.permuteRemaining key).choose).symm (p.remaining key r) = r
      rw [(p.permuteRemaining key).choose_spec r, Equiv.symm_apply_apply])
    right_inv := fun (key, r) => Prod.ext rfl (by
      change p.remaining key ((permuteRight (p.permuteRemaining key).choose).symm r) = r
      rw [(p.permuteRemaining key).choose_spec _, Equiv.apply_symm_apply]) }

noncomputable def PacketTable.policyWord (p : PacketTable) (q : BalancedColoring) : List Bool :=
  let key := p.pairedDomain q
  p.firstWord key.1 ++ p.secondWord (secondDomain.symm key.2)

theorem PacketTable.policyWord_length (p : PacketTable) (q : BalancedColoring) :
    (p.policyWord q).length = 61 := by
  rw [PacketTable.policyWord, List.length_append, p.firstWord_length, p.secondWord_length]

theorem packetStages_color :
    colorStages refinedOptions = colorStages firstPacketStages ++
      (colorStages secondPacketStages).map (fun t b => onRight (n := 8) (t b)) := by
  change colorStages (firstPacketStages ++ (secondPacketStages.map (liftOptions (Fin.natAdd 8)))) = _
  rw [show colorStages (firstPacketStages ++ secondPacketStages.map (liftOptions (Fin.natAdd 8))) =
    colorStages firstPacketStages ++ colorStages (secondPacketStages.map (liftOptions (Fin.natAdd 8))) from
      List.map_append]
  rw [colorStages_lift_right]

theorem PacketTable.policyWord_sorts (p : PacketTable) (q : BalancedColoring) :
    evalOptions (colorStages refinedOptions) (p.policyWord q) q.val = orbitTarget := by
  obtain ⟨⟨key, r⟩, rfl⟩ := firstDomain.surjective q
  have hp : p.pairedDomain (firstDomain (key, r)) = (key, p.remaining key r) := by
    simp only [PacketTable.pairedDomain, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [PacketTable.policyWord, hp, packetStages_color, evalOptions_append,
    Equiv.Perm.mul_apply, evalOptions_colorStages]
  · change evalOptions _
      (p.secondWord (secondDomain.symm (p.remaining key r))) (p.afterFirst key r) = _
    rw [← (groups 8 16 Color).symm_apply_apply (p.afterFirst key r),
      p.first_finished, evalOptions_right, evalOptions_colorStages]
    let z := secondDomain.symm (p.remaining key r)
    have hz := secondPacket_sorts z (p.second_ok z.1)
    change eval colorSwap (chosenSwaps secondPacketStages (p.secondWord z)) (secondDomain z).val =
      tailTarget at hz
    have he : secondDomain z = p.remaining key r := Equiv.apply_symm_apply _ _
    rw [he] at hz
    rw [hz]
    rfl
  · rw [show (colorStages firstPacketStages).length = 31 by decide, p.firstWord_length]

noncomputable def PacketTable.policy (p : PacketTable) : RoutingPolicy :=
  ⟨p.policyWord, p.policyWord_length, p.policyWord_sorts⟩


def packetEvent {size : Nat} (acts : Fin paletteSize → List Nat)
    (stage : Nat) (complement : Bool) (key : Fin paletteSize × Fin size) : Bool :=
  ((acts key.1)[stage]?.getD 0).testBit key.2.val ^^ complement

theorem laneWord_bit (acts : List Nat) (index stage : Nat) :
    ((laneWord acts index)[stage]?.getD false) = (acts[stage]?.getD 0).testBit index := by
  simp only [laneWord, List.getElem?_map]
  cases acts[stage]? <;> simp

def packetTotal (size : Nat) (acts : Fin paletteSize → List Nat)
    (stage : Nat) (complement : Bool) : Nat :=
  ∑ j : Fin paletteSize, packetBranchCount size ((acts j)[stage]?.getD 0) complement

theorem packetTotal_eq {size : Nat} (hs : (size + 23) / 24 < 2 ^ 24 - 1)
    (acts : Fin paletteSize → List Nat) (stage : Nat) (complement : Bool) :
    packetTotal size acts stage complement =
      (Finset.univ.filter fun k : Fin paletteSize × Fin size =>
        packetEvent acts stage complement k).card := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [packetTotal, packetBranchCount_eq hs, Finset.card_filter, packetEvent]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (((acts j)[stage]?.getD 0).testBit i.val ^^ complement) = true <;>
    simp only [h, ite_true, ite_false]

theorem PacketTable.event_first (p : PacketTable) (i : Fin 61) (hi : i.val < 31)
    (q : BalancedColoring) :
    rareEvent p.policy i q = packetEvent p.first i.val (parameters i).complement (p.pairedDomain q).1 := by
  simp only [rareEvent, bitAt, refinedStageNumber_refinedStageAt, PacketTable.policy, PacketTable.policyWord]
  rw [List.getElem?_append_left (hi.trans_eq (p.firstWord_length _).symm)]
  change (((laneWord _ _)[i.val]?.getD false) ^^ (parameters i).complement) = _
  rw [laneWord_bit]
  rfl

theorem PacketTable.event_second (p : PacketTable) (i : Fin 61) (hi : 31 ≤ i.val)
    (q : BalancedColoring) :
    rareEvent p.policy i q = packetEvent p.second (i.val - 31) (parameters i).complement
      (secondDomain.symm (p.pairedDomain q).2) := by
  simp only [rareEvent, bitAt, refinedStageNumber_refinedStageAt, PacketTable.policy, PacketTable.policyWord]
  rw [List.getElem?_append_right ((p.firstWord_length _).trans_le hi), p.firstWord_length]
  change (((laneWord _ _)[i.val - 31]?.getD false) ^^ (parameters i).complement) = _
  rw [laneWord_bit]
  rfl

theorem event_rate_from_count (i : Fin 61) {d c a : Nat} (hd : (parameters i).denominator = d)
    (hc : c ≤ (parameters i).numerator) (h : a * d = c * Fintype.card BalancedColoring) :
    (a : ℝ) ≤ rate i * Fintype.card BalancedColoring := by
  have hpos : (0 : ℝ) < d := by exact_mod_cast (hd ▸ denominator_positive i)
  have hr : (a : ℝ) * d = (c : ℝ) * Fintype.card BalancedColoring := by exact_mod_cast h
  unfold rate
  rw [hd, div_mul_eq_mul_div]
  apply (le_div_iff₀ hpos).mpr
  rw [hr]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

theorem PacketTable.certifiedRates (p : PacketTable)
    (firstCounts : ∀ i : Fin 61, i.val < 31 → (parameters i).limit < (parameters i).width →
      packetTotal firstPacketSize p.first i.val (parameters i).complement ≤ (parameters i).numerator)
    (secondCounts : ∀ i : Fin 61, 31 ≤ i.val → (parameters i).limit < (parameters i).width →
      packetTotal secondPacketSize p.second (i.val - 31) (parameters i).complement ≤
        (parameters i).numerator) :
    CertifiedRates p.policy := by
  intro i hs
  by_cases hi : i.val < 31
  · have hd : (parameters i).denominator = Fintype.card FirstKey :=
      ((by decide : ∀ j : Fin 61, j.val < 31 → (parameters j).limit < (parameters j).width →
        (parameters j).denominator = 51482970) i hi hs).trans (by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; decide)
    apply event_rate_from_count i hd (firstCounts i hi hs)
    rw [packetTotal_eq (by decide)]
    simpa only [← p.event_first i hi] using
      filter_first_card p.pairedDomain (packetEvent p.first i.val (parameters i).complement)
  · have hl := Nat.le_of_not_gt hi
    have hd : (parameters i).denominator = Fintype.card SecondKey :=
      (by decide : ∀ j : Fin 61, 31 ≤ j.val → (parameters j).limit < (parameters j).width →
        (parameters j).denominator = 63063000) i hl hs |>.trans (by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; decide)
    apply event_rate_from_count i hd (secondCounts i hl hs)
    rw [packetTotal_eq (by decide)]
    let e := p.pairedDomain.trans ((Equiv.prodComm FirstKey RightColoring).trans
      (secondDomain.symm.prodCongr (Equiv.refl FirstKey)))
    have he (q : BalancedColoring) : (e q).1 = secondDomain.symm (p.pairedDomain q).2 := rfl
    simpa only [he, ← p.event_second i hl] using
      filter_first_card e (packetEvent p.second (i.val - 31) (parameters i).complement)

end Rubik.Cube.Slotnet61.Lookahead
