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

/-- A word that finishes the first eight wires and leaves the other sixteen together. -/
structure FirstRoute (key : FirstKey) where
  firstWord : List Bool
  length_eq : firstWord.length = 31
  codes : ∀ r : RightColoring,
    firstCode ∘ eval colorSwap (chosenSwaps firstPacketStages firstWord)
      (firstDomain (key, r)).val = firstPacketTarget

/-- Correctness of the 24-wire word for every cut and every right coloring. -/
structure FirstPacketValid (j : Fin paletteSize) (acts : List Nat) : Prop where
  length_eq : acts.length = 31
  codes : ∀ (x : Fin firstPacketSize) (r : RightColoring),
    firstCode ∘ eval colorSwap (chosenSwaps firstPacketStages (laneWord acts x.val))
      (firstDomain ((j, x), r)).val = firstPacketTarget

theorem FirstPacketValid.ofCheck {j : Fin paletteSize} {acts : List Nat}
    (h : firstPacketCheck j.val acts = true) : FirstPacketValid j acts :=
  ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1, fun x r => firstPacket_coded (j, x) r h⟩

/-- Correctness of the 16-wire word for both palettes and every cut. -/
structure SecondPacketValid (j : Fin paletteSize) (acts : List Nat) : Prop where
  length_eq : acts.length = 30
  sorts : ∀ x : Fin secondPacketSize,
    eval colorSwap (chosenSwaps secondPacketStages (laneWord acts x.val))
      (secondDomain (j, x)).val = tailTarget

theorem SecondPacketValid.ofCheck {j : Fin paletteSize} {acts : List Nat}
    (h : secondPacketCheck j.val acts = true) : SecondPacketValid j acts :=
  ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1, fun x => secondPacket_sorts (j, x) h⟩

structure PacketTable where
  first : Fin paletteSize → List Nat
  second : Fin paletteSize → List Nat
  first_ok : ∀ j, FirstPacketValid j (first j)
  second_ok : ∀ j, SecondPacketValid j (second j)

def PacketTable.firstWord (p : PacketTable) (key : FirstKey) : List Bool :=
  laneWord (p.first key.1) key.2.val

def PacketTable.secondWord (p : PacketTable) (key : SecondKey) : List Bool :=
  laneWord (p.second key.1) key.2.val

theorem PacketTable.firstWord_length (p : PacketTable) (key : FirstKey) :
    (p.firstWord key).length = 31 :=
  (List.length_map _).trans (p.first_ok key.1).length_eq

theorem PacketTable.secondWord_length (p : PacketTable) (key : SecondKey) :
    (p.secondWord key).length = 30 :=
  (List.length_map _).trans (p.second_ok key.1).length_eq

def PacketTable.firstRoute (p : PacketTable) (key : FirstKey) : FirstRoute key :=
  ⟨p.firstWord key, p.firstWord_length key, (p.first_ok key.1).codes key.2⟩

noncomputable def FirstRoute.afterFirst {key : FirstKey} (p : FirstRoute key) (r : RightColoring) :
    Fin 24 → Color :=
  eval colorSwap (chosenSwaps firstPacketStages p.firstWord) (firstDomain (key, r)).val

theorem FirstRoute.afterFirst_code {key : FirstKey} (p : FirstRoute key) (r : RightColoring) :
    firstCode ∘ p.afterFirst r = firstPacketTarget :=
  p.codes r

theorem FirstRoute.afterFirst_flag {key : FirstKey} (p : FirstRoute key) (r : RightColoring) :
    firstFlag ∘ p.afterFirst r = firstFlag ∘ orbitTarget := by
  have hf : firstFlag = (fun i : Fin 3 => decide (i < 2)) ∘ firstCode := by
    funext i
    fin_cases i <;> decide
  rw [hf, Function.comp_assoc, p.afterFirst_code]
  have he : firstCode ∘ orbitTarget = firstPacketTarget := by
    funext i
    fin_cases i <;> decide
  rw [Function.comp_assoc, he]

theorem FirstRoute.afterFirst_reorders {key : FirstKey} (p : FirstRoute key) (r : RightColoring) :
    Reorders orbitTarget (p.afterFirst r) :=
  (firstDomain (key, r)).property.trans ⟨_, colorSwap_word _ _⟩

noncomputable def FirstRoute.remaining {key : FirstKey} (p : FirstRoute key) (r : RightColoring) :
    RightColoring :=
  ⟨p.afterFirst r ∘ Fin.natAdd 8,
    ((p.afterFirst_reorders r).restrict firstFlag firstLeftFlag firstRightFlag
      (p.afterFirst_flag r)).2⟩

theorem FirstRoute.first_finished {key : FirstKey} (p : FirstRoute key) (r : RightColoring) :
    (groups 8 16 Color) (p.afterFirst r) = (pairTarget 0 1, (p.remaining r).val) := by
  refine Prod.ext ?_ rfl
  funext i
  have hc := congrFun (p.afterFirst_code r) (Fin.castAdd 16 i)
  have hd : ∀ c : Color, ∀ j : Fin 8,
      firstCode c = firstPacketTarget (Fin.castAdd 16 j) → c = pairTarget 0 1 j := by decide
  exact hd _ i hc

noncomputable def FirstRoute.relative {key : FirstKey} (p : FirstRoute key) :
    Equiv.Perm (Fin 24) :=
  (wirePermutation (chosenSwaps firstPacketStages p.firstWord)).symm.trans
    (orderedPerm (n := 8) (m := 16) (unrank 24 8 (key.2.cast firstPacketSize_eq)))

theorem FirstRoute.relative_action {key : FirstKey} (p : FirstRoute key) (r : RightColoring) :
    p.afterFirst r = (joinColorings
      (paletteOrdinal (by decide : (0 : Color) ≠ 1) key.1, r)).val ∘ p.relative := by
  rw [FirstRoute.afterFirst, firstDomain_def, colorSwap_word]
  rfl

theorem FirstRoute.relative_preserves {key : FirstKey} (p : FirstRoute key) (i : Fin 24) :
    ((p.relative i).val < 8) ↔ i.val < 8 := by
  let y := paletteOrdinal (by decide : (0 : Color) ≠ 1) key.1
  have hy (j : Fin 8) : firstFlag (y.val j) = true := by
    rcases pair_values y j with he | he <;> rw [he] <;> decide
  have hr := congrFun (p.afterFirst_flag referenceTail) i
  rw [p.relative_action] at hr
  change firstFlag (Fin.addCases y.val tailTarget (p.relative i)) =
    firstFlag (Fin.addCases (pairTarget 0 1) tailTarget i) at hr
  rw [flag_of_group firstFlag hy firstRightFlag,
    flag_of_group firstFlag firstLeftFlag firstRightFlag] at hr
  exact decide_eq_decide.mp hr

theorem FirstRoute.permuteRemaining {key : FirstKey} (p : FirstRoute key) :
    ∃ t : Equiv.Perm (Fin 16), ∀ r : RightColoring, p.remaining r = permuteRight t r := by
  obtain ⟨_, t, _, ht⟩ := restrictWirePermutation (n := 8) (m := 16)
    p.relative p.relative_preserves
  refine ⟨t, fun r => Subtype.ext (funext fun i => ?_)⟩
  change p.afterFirst r (Fin.natAdd 8 i) = r.val (t i)
  rw [p.relative_action, Function.comp_apply, ht]
  exact @Fin.addCases_right 8 16 (fun _ => Color)
    (paletteOrdinal (by decide : (0 : Color) ≠ 1) key.1).val r.val (t i)

noncomputable def PacketTable.pairedDomain (p : PacketTable) :
    BalancedColoring ≃ FirstKey × RightColoring :=
  firstDomain.symm.trans {
    toFun := fun (key, r) => (key, (p.firstRoute key).remaining r)
    invFun := fun (key, r) => (key, (permuteRight (p.firstRoute key).permuteRemaining.choose).symm r)
    left_inv := fun (key, r) => Prod.ext rfl (by
      change (permuteRight (p.firstRoute key).permuteRemaining.choose).symm ((p.firstRoute key).remaining r) = r
      rw [(p.firstRoute key).permuteRemaining.choose_spec r, Equiv.symm_apply_apply])
    right_inv := fun (key, r) => Prod.ext rfl (by
      change (p.firstRoute key).remaining ((permuteRight (p.firstRoute key).permuteRemaining.choose).symm r) = r
      rw [(p.firstRoute key).permuteRemaining.choose_spec _, Equiv.apply_symm_apply]) }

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
  have hp : p.pairedDomain (firstDomain (key, r)) = (key, (p.firstRoute key).remaining r) := by
    simp only [PacketTable.pairedDomain, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [PacketTable.policyWord, hp, packetStages_color, evalOptions_append,
    Equiv.Perm.mul_apply, evalOptions_colorStages]
  · change evalOptions _
      (p.secondWord (secondDomain.symm ((p.firstRoute key).remaining r))) ((p.firstRoute key).afterFirst r) = _
    rw [← (groups 8 16 Color).symm_apply_apply ((p.firstRoute key).afterFirst r),
      (p.firstRoute key).first_finished, evalOptions_right, evalOptions_colorStages]
    let z := secondDomain.symm ((p.firstRoute key).remaining r)
    have hz := (p.second_ok z.1).sorts z.2
    change eval colorSwap (chosenSwaps secondPacketStages (p.secondWord z)) (secondDomain z).val =
      tailTarget at hz
    have he : secondDomain z = (p.firstRoute key).remaining r := Equiv.apply_symm_apply _ _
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

section

set_option linter.concreteInstances false

variable [BlockBudget]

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

end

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
