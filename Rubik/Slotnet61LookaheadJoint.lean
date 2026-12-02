module

public import Rubik.Slotnet61LookaheadTable
import Mathlib.Tactic

/-! Joint routing may inspect both split masks when selecting a first route.
The second splitter sees a biased mask, but its two palettes remain uniform
within each fiber of the route selection. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network PackedChoose TwoOptionNetwork

abbrev CoarseTail := Fin coarseSecondSize
abbrev TailPalettes := Fin paletteSize × Fin paletteSize
abbrev JointKey := FirstKey × CoarseTail

noncomputable def tailDomain : CoarseTail × TailPalettes ≃ RightColoring :=
  reorderSecond.symm.trans secondDomain

noncomputable def tailOrdinal (r : RightColoring) : CoarseTail := (tailDomain.symm r).1

theorem tailDomain_apply (x : CoarseTail) (p : TailPalettes) :
    tailDomain (x, p) = secondDomain (p.1, secondLanes (p.2, x)) := rfl

theorem tailDomain_pack (x : CoarseTail) (p : TailPalettes) :
    pack (secondFlag ∘ (tailDomain (x, p)).val) =
      (weightOrdinal 16 8 (x.cast coarseSecondSize_eq)).val := by
  rw [tailDomain_apply, secondDomain_def]
  exact ordinalColoring_pack secondFlag secondLeftFlag secondRightFlag _ _

theorem tailOrdinal_eq_iff (r s : RightColoring) :
    tailOrdinal r = tailOrdinal s ↔ secondFlag ∘ r.val = secondFlag ∘ s.val := by
  obtain ⟨⟨x, p⟩, rfl⟩ := tailDomain.surjective r
  obtain ⟨⟨y, t⟩, rfl⟩ := tailDomain.surjective s
  simp only [tailOrdinal, Equiv.symm_apply_apply]
  constructor
  · intro h
    subst y
    exact pack_inj ((tailDomain_pack x p).trans (tailDomain_pack x t).symm)
  · intro h
    have hmask := congrArg pack h
    rw [tailDomain_pack, tailDomain_pack] at hmask
    exact Fin.ext (congrArg Fin.val ((weightOrdinal 16 8).injective (Subtype.ext hmask)))

/-- Reordering the sixteen wires changes the coarse tail ordinal independently
of the palettes. -/
theorem permuteRight_tailOrdinal_eq (s : Equiv.Perm (Fin 16)) (a b : RightColoring) :
    tailOrdinal (permuteRight s a) = tailOrdinal (permuteRight s b) ↔
      tailOrdinal a = tailOrdinal b := by
  simp only [tailOrdinal_eq_iff]
  change (secondFlag ∘ a.val) ∘ s = (secondFlag ∘ b.val) ∘ s ↔ _
  exact ⟨fun h => funext fun i => by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (s.symm i),
    fun h => congrArg (fun f : Fin 16 → Bool => f ∘ s) h⟩

noncomputable def tailFiber (x : CoarseTail) :
    TailPalettes ≃ {r : RightColoring // tailOrdinal r = x} where
  toFun p := ⟨tailDomain (x, p), by simp [tailOrdinal]⟩
  invFun r := (tailDomain.symm r.val).2
  left_inv p := by simp
  right_inv r := Subtype.ext (by
    have h : (x, (tailDomain.symm r.val).2) = tailDomain.symm r.val :=
      Prod.ext r.property.symm rfl
    change tailDomain (x, (tailDomain.symm r.val).2) = r.val
    rw [h, Equiv.apply_symm_apply])

/-- Selecting a first route may depend on the first palette and both coarse masks. -/
structure JointTable where
  first : (k : JointKey) → FirstRoute k.1
  second : Fin paletteSize → List Nat
  second_ok : ∀ j, secondPacketCheck j.val (second j) = true

noncomputable def tailReference (x : CoarseTail) : RightColoring :=
  tailDomain (x, (⟨0, by decide⟩, ⟨0, by decide⟩))

private noncomputable def tailWireOrder (x : CoarseTail) : Equiv.Perm (Fin 16) :=
  orderedPerm (n := 8) (m := 8) (unrank 16 8 (x.cast coarseSecondSize_eq))

private noncomputable def leftPalette : Fin paletteSize ≃ PairColoring 2 3 :=
  paletteOrdinal (by decide)

private noncomputable def rightPalette : Fin paletteSize ≃ PairColoring 4 5 :=
  paletteOrdinal (by decide)

private theorem tailDomain_color (x : CoarseTail) (a b : Fin paletteSize) (i : Fin 16) :
    (tailDomain (x, a, b)).val i =
      Fin.addCases (leftPalette a).val (rightPalette b).val (tailWireOrder x i) := by
  rw [tailDomain_apply, secondDomain_def]
  rfl

private theorem tailDomain_flag (x : CoarseTail) (a b : Fin paletteSize) (i : Fin 16) :
    secondFlag ((tailDomain (x, a, b)).val i) = decide ((tailWireOrder x i).val < 8) := by
  rw [tailDomain_color]
  apply flag_of_group
  · intro j
    rcases pair_values (leftPalette a) j with h | h <;> rw [h] <;> decide
  · intro j
    rcases pair_values (rightPalette b) j with h | h <;> rw [h] <;> decide

/-- Reordering the tail wires transports each palette by its own bijection.
The output mask and the two bijections depend on the input mask and wire
permutation alone. In particular, either palette can be kept uniform while
the other is used to select a route. -/
theorem permuteRight_tail_palettes (p : Equiv.Perm (Fin 16)) (x : CoarseTail) :
    ∃ (y : CoarseTail) (l r : Equiv.Perm (Fin paletteSize)), ∀ a b,
      permuteRight p (tailDomain (x, a, b)) = tailDomain (y, l a, r b) := by
  let zero : Fin paletteSize := ⟨0, by decide⟩
  obtain ⟨⟨y, a₀, b₀⟩, href⟩ := tailDomain.surjective (permuteRight p (tailDomain (x, zero, zero)))
  have hflag (i : Fin 16) : (tailWireOrder x (p i)).val < 8 ↔ (tailWireOrder y i).val < 8 := by
    have he : secondFlag ((tailDomain (y, a₀, b₀)).val i) =
        secondFlag ((tailDomain (x, zero, zero)).val (p i)) :=
      congrArg (fun t : RightColoring => secondFlag (t.val i)) href
    rw [tailDomain_flag, tailDomain_flag] at he
    exact decide_eq_decide.mp he.symm
  let q : Equiv.Perm (Fin 16) := (tailWireOrder y).symm.trans (p.trans (tailWireOrder x))
  have hq (i : Fin 16) : (q i).val < 8 ↔ i.val < 8 := by
    simpa only [q, Equiv.trans_apply, Equiv.apply_symm_apply] using hflag ((tailWireOrder y).symm i)
  obtain ⟨l, r, hl, hr⟩ := restrictWirePermutation (n := 8) (m := 8) q hq
  refine ⟨y, leftPalette.trans ((reorderColors l).trans leftPalette.symm),
    rightPalette.trans ((reorderColors r).trans rightPalette.symm), fun a b => ?_⟩
  apply Subtype.ext
  funext i
  change (tailDomain (x, a, b)).val (p i) = _
  rw [tailDomain_color, tailDomain_color]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  have hq' : tailWireOrder x (p i) = q (tailWireOrder y i) := by
    simp only [q, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [hq']
  refine @Fin.addCases 8 8 (fun j =>
    @Fin.addCases 8 8 (fun _ => Color) (leftPalette a).val (rightPalette b).val (q j) =
      @Fin.addCases 8 8 (fun _ => Color) (reorderColors l (leftPalette a)).val
        (reorderColors r (rightPalette b)).val j) ?_ ?_ (tailWireOrder y i)
  · intro k
    rw [hl, Fin.addCases_left, Fin.addCases_left]
    rfl
  · intro k
    rw [hr, Fin.addCases_right, Fin.addCases_right]
    rfl

private theorem tailOrdinal_reference (x : CoarseTail) :
    tailOrdinal (tailReference x) = x :=
  congrArg Prod.fst (Equiv.symm_apply_apply tailDomain _)

noncomputable def JointTable.nextMask (p : JointTable) (k : JointKey) : CoarseTail :=
  tailOrdinal ((p.first k).remaining (tailReference k.2))

theorem JointTable.nextMask_eq_iff (p : JointTable) (k : JointKey) (r : RightColoring) :
    tailOrdinal ((p.first k).remaining r) = p.nextMask k ↔ tailOrdinal r = k.2 := by
  obtain ⟨s, hs⟩ := (p.first k).permuteRemaining
  unfold JointTable.nextMask
  rw [hs r, hs (tailReference k.2), permuteRight_tailOrdinal_eq, tailOrdinal_reference]

/-- With the joint key fixed, every pair of output palettes occurs exactly once. -/
noncomputable def JointTable.transport (p : JointTable) (k : JointKey) :
    TailPalettes ≃ {r : RightColoring // tailOrdinal r = p.nextMask k} :=
  (tailFiber k.2).trans
    (Equiv.subtypeEquiv (permuteRight ((p.first k).permuteRemaining.choose)) fun r => by
      change tailOrdinal r = k.2 ↔
        tailOrdinal (permuteRight (p.first k).permuteRemaining.choose r) = p.nextMask k
      rw [← (p.first k).permuteRemaining.choose_spec r]
      exact (p.nextMask_eq_iff k r).symm)

theorem JointTable.transport_apply (p : JointTable) (k : JointKey) (a : TailPalettes) :
    (p.transport k a).val = (p.first k).remaining (tailDomain (k.2, a)) :=
  ((p.first k).permuteRemaining.choose_spec _).symm

noncomputable def jointDomain : JointKey × TailPalettes ≃ BalancedColoring :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl FirstKey).prodCongr tailDomain) |>.trans firstDomain

theorem jointDomain_apply (k : JointKey) (a : TailPalettes) :
    jointDomain (k, a) = firstDomain (k.1, tailDomain (k.2, a)) := rfl

noncomputable def JointTable.palettes (p : JointTable) (k : JointKey) :
    Equiv.Perm TailPalettes :=
  (p.transport k).trans (tailFiber (p.nextMask k)).symm

theorem JointTable.palettes_apply (p : JointTable) (k : JointKey) (a : TailPalettes) :
    tailDomain (p.nextMask k, p.palettes k a) =
      (p.first k).remaining (tailDomain (k.2, a)) := by
  exact (congrArg Subtype.val (Equiv.apply_symm_apply (tailFiber _) (p.transport k a))).trans
    (p.transport_apply k a)

/-- A fixed first route reindexes the two residual palettes separately. -/
theorem JointTable.palettes_separate (p : JointTable) (k : JointKey) :
    ∃ l r : Equiv.Perm (Fin paletteSize), ∀ a b, p.palettes k (a, b) = (l a, r b) := by
  obtain ⟨perm, hperm⟩ := (p.first k).permuteRemaining
  obtain ⟨_, l, r, h⟩ := permuteRight_tail_palettes perm k.2
  refine ⟨l, r, fun a b => ?_⟩
  have eq := (p.palettes_apply k (a, b)).trans ((hperm _).trans (h a b))
  exact congrArg Prod.snd (tailDomain.injective eq)

/-- Label an input by its original joint key and its transported residual palettes. -/
noncomputable def JointTable.pairedDomain (p : JointTable) :
    BalancedColoring ≃ JointKey × TailPalettes :=
  jointDomain.symm.trans
    { toFun := fun (k, a) => (k, p.palettes k a)
      invFun := fun (k, a) => (k, (p.palettes k).symm a)
      left_inv := fun (_k, _a) => Prod.ext rfl (Equiv.symm_apply_apply _ _)
      right_inv := fun (_k, _a) => Prod.ext rfl (Equiv.apply_symm_apply _ _) }

def JointTable.secondWord (p : JointTable) (k : SecondKey) : List Bool :=
  laneWord (p.second k.1) k.2.val

theorem JointTable.secondWord_length (p : JointTable) (k : SecondKey) :
    (p.secondWord k).length = 30 := by
  have h := (Bool.and_eq_true_iff.mp (p.second_ok k.1)).1
  exact (List.length_map _).trans (beq_iff_eq.mp h)

noncomputable def JointTable.policyWord (p : JointTable) (q : BalancedColoring) : List Bool :=
  let (k, a) := p.pairedDomain q
  (p.first k).firstWord ++ p.secondWord (reorderSecond.symm (p.nextMask k, a))

theorem JointTable.policyWord_length (p : JointTable) (q : BalancedColoring) :
    (p.policyWord q).length = 61 := by
  obtain ⟨⟨k, a⟩, rfl⟩ := p.pairedDomain.symm.surjective q
  unfold JointTable.policyWord
  rw [Equiv.apply_symm_apply]
  rw [List.length_append, (p.first k).length_eq, p.secondWord_length]

theorem JointTable.pairedDomain_apply (p : JointTable) (k : JointKey) (a : TailPalettes) :
    p.pairedDomain (jointDomain (k, a)) = (k, p.palettes k a) := by
  unfold JointTable.pairedDomain
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem JointTable.policyWord_sorts (p : JointTable) (q : BalancedColoring) :
    evalOptions (colorStages refinedOptions) (p.policyWord q) q.val = orbitTarget := by
  obtain ⟨⟨k, a⟩, rfl⟩ := jointDomain.surjective q
  rw [JointTable.policyWord, p.pairedDomain_apply, jointDomain_apply,
    packetStages_color, evalOptions_append, Equiv.Perm.mul_apply, evalOptions_colorStages]
  · change evalOptions _ _ ((p.first k).afterFirst (tailDomain (k.2, a))) = _
    rw [← (groups 8 16 Color).symm_apply_apply ((p.first k).afterFirst (tailDomain (k.2, a))),
      (p.first k).first_finished, evalOptions_right, evalOptions_colorStages]
    let z := reorderSecond.symm (p.nextMask k, p.palettes k a)
    have hz := secondPacket_sorts z (p.second_ok z.1)
    change eval colorSwap (chosenSwaps secondPacketStages (p.secondWord z)) (secondDomain z).val =
      tailTarget at hz
    have he : secondDomain z = (p.first k).remaining (tailDomain (k.2, a)) :=
      p.palettes_apply k a
    rw [he] at hz
    rw [hz]
    rfl
  · rw [show (colorStages firstPacketStages).length = 31 by decide, (p.first k).length_eq]

noncomputable def JointTable.policy (p : JointTable) : RoutingPolicy :=
  ⟨p.policyWord, p.policyWord_length, p.policyWord_sorts⟩

/-- Branch choices in coordinates that keep the original joint key. -/
def JointTable.firstEvent (p : JointTable) (stage : Nat) (complement : Bool) (k : JointKey) : Bool :=
  ((p.first k).firstWord[stage]?.getD false) ^^ complement

/-- The number of palette pairs taking this branch at a fixed coarse output. -/
def JointTable.tailCount (p : JointTable) (stage : Nat) (complement : Bool)
    (x : CoarseTail) : Nat :=
  (Finset.univ.filter fun a : TailPalettes =>
    packetEvent p.second stage complement (reorderSecond.symm (x, a))).card

noncomputable def JointTable.outputMass (p : JointTable) (x : CoarseTail) : Nat :=
  (Finset.univ.filter fun k => p.nextMask k = x).card

section

set_option linter.concreteInstances false

variable [BlockBudget]

theorem JointTable.event_first (p : JointTable) (i : Fin 61) (hi : i.val < 31)
    (q : BalancedColoring) :
    rareEvent p.policy i q = p.firstEvent i.val (parameters i).complement (p.pairedDomain q).1 := by
  simp only [rareEvent, bitAt, refinedStageNumber_refinedStageAt, JointTable.policy,
    JointTable.policyWord, JointTable.firstEvent]
  rw [List.getElem?_append_left (hi.trans_eq (p.first (p.pairedDomain q).1).length_eq.symm)]
  rfl

theorem JointTable.event_second (p : JointTable) (i : Fin 61) (hi : 31 ≤ i.val)
    (q : BalancedColoring) :
    rareEvent p.policy i q = packetEvent p.second (i.val - 31) (parameters i).complement
      (reorderSecond.symm (p.nextMask (p.pairedDomain q).1, (p.pairedDomain q).2)) := by
  simp only [rareEvent, bitAt, refinedStageNumber_refinedStageAt, JointTable.policy,
    JointTable.policyWord]
  rw [List.getElem?_append_right ((p.first (p.pairedDomain q).1).length_eq.trans_le hi),
    (p.first (p.pairedDomain q).1).length_eq]
  exact congrArg (fun b => b ^^ (parameters i).complement) (laneWord_bit _ _ _)

theorem JointTable.count_first (p : JointTable) (i : Fin 61) (hi : i.val < 31) :
    (Finset.univ.filter fun q => rareEvent p.policy i q).card * Fintype.card JointKey =
      (Finset.univ.filter fun k => p.firstEvent i.val (parameters i).complement k).card *
        Fintype.card BalancedColoring := by
  simpa only [← p.event_first i hi] using
    filter_first_card p.pairedDomain (p.firstEvent i.val (parameters i).complement)

omit [BlockBudget] in
/-- A prefix that selects a cut state using only `r` and transports the remaining
coordinates by an equivalence preserves uniformity within each fiber. Count a
suffix statistic once per cut state and weight it by that state's multiplicity. -/
theorem sum_cut_fibers {R S A B M : Type*} [Fintype R] [Fintype S] [DecidableEq S]
    [Fintype A] [Fintype B] [AddCommMonoid M]
    (cut : R → S) (transport : R → A ≃ B) (value : S → B → M) :
    (∑ r : R, ∑ a : A, value (cut r) (transport r a)) =
      ∑ s : S, (Finset.univ.filter fun r => cut r = s).card • ∑ b : B, value s b := by
  calc
    _ = ∑ r : R, ∑ b : B, value (cut r) b :=
      Finset.sum_congr rfl fun r _ => Fintype.sum_equiv (transport r) _ _ (fun _ => rfl)
    _ = ∑ s : S, ∑ r ∈ Finset.univ with cut r = s, ∑ b : B, value s b :=
      (Finset.sum_fiberwise' Finset.univ cut fun s => ∑ b : B, value s b).symm
    _ = _ := by simp only [Finset.sum_const]

omit [BlockBudget] in
theorem sum_by_output {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (output : A → B) (count : B → Nat) :
    (∑ k : A, count (output k)) =
      ∑ x : B, (Finset.univ.filter fun k => output k = x).card * count x := by
  simpa only [Fintype.sum_unique, nsmul_eq_mul, Nat.cast_id] using
    sum_cut_fibers output (fun _ => Equiv.refl Unit) (fun b _ => count b)

open Finset in
omit [BlockBudget] in
/-- At a cut, the first palette may have a nonuniform weight. Both residual
palettes still range independently over their entire sets. -/
theorem sum_by_weighted_palette_profiles {A B C U V W : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq U] [DecidableEq V] [DecidableEq W]
    (first : A → U) (left : B → V) (right : C → W) (mass : A → Nat)
    (value : U × V × W → Nat) :
    (∑ k : A × B × C, mass k.1 * value (first k.1, left k.2.1, right k.2.2)) =
      ∑ u : U, ∑ v : V, ∑ w : W,
        (∑ a ∈ univ with first a = u, mass a) *
          (univ.filter fun b => left b = v).card *
          (univ.filter fun c => right c = w).card * value (u, v, w) := by
  let key (k : A × B × C) : U × V × W := (first k.1, left k.2.1, right k.2.2)
  have fiber (q : U × V × W) :
      (univ.filter fun k => key k = q) =
        (univ.filter fun a => first a = q.1) ×ˢ
          ((univ.filter fun b => left b = q.2.1) ×ˢ
            (univ.filter fun c => right c = q.2.2)) := by
    ext ⟨a, b, c⟩
    simp [key, Prod.ext_iff]
  calc
    _ = ∑ q : U × V × W, ∑ k ∈ univ with key k = q, mass k.1 * value q := by
      rw [← sum_fiberwise univ key (fun k => mass k.1 * value (key k))]
      exact sum_congr rfl fun q _ => sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
    _ = ∑ q : U × V × W,
        (∑ a ∈ univ with first a = q.1, mass a) *
          (univ.filter fun b => left b = q.2.1).card *
          (univ.filter fun c => right c = q.2.2).card * value q := by
      apply sum_congr rfl
      intro q _
      rw [fiber, sum_product]
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sum_mul, card_product]
      exact sum_congr rfl fun _ _ => by ac_rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

theorem JointTable.count_second (p : JointTable) (i : Fin 61) (hi : 31 ≤ i.val) :
    (Finset.univ.filter fun q => rareEvent p.policy i q).card =
      ∑ x : CoarseTail, p.outputMass x * p.tailCount (i.val - 31) (parameters i).complement x := by
  let event : JointKey × TailPalettes → Bool := fun (k, a) =>
    packetEvent p.second (i.val - 31) (parameters i).complement
      (reorderSecond.symm (p.nextMask k, a))
  have hc : (Finset.univ.filter fun q => rareEvent p.policy i q).card =
      (Finset.univ.filter fun t => event t).card :=
    calc
      _ = (Finset.univ.filter fun q => event (p.pairedDomain q)).card := by
        congr 1
        apply Finset.filter_congr
        intro q _
        rw [p.event_second i hi]
      _ = _ := filter_card_equiv p.pairedDomain event
  rw [hc, Finset.card_filter, Fintype.sum_prod_type]
  change (∑ k : JointKey, ∑ a : TailPalettes, if event (k, a) then 1 else 0) = _
  simp only [event, ← Finset.card_filter]
  exact sum_by_output p.nextMask (p.tailCount (i.val - 31) (parameters i).complement)

end

end Rubik.Cube.Slotnet61.Lookahead
