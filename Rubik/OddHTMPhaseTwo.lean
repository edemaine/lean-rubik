module

public import Rubik.OddHTMChainData
public meta import Rubik.OddHTMChainData
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.Finite.Perm
import Mathlib.Tactic

/-! The phase-one relabeling distinguishes exactly the cosets of the
ten-move subgroup, among reachable three-by-three positions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def pieceArity (s : Sticker 0) : ℕ :=
  s.val.1.1.isSome.toNat + s.val.1.2.1.isSome.toNat + s.val.1.2.2.isSome.toNat

def arityStabilizer : Subgroup PositionPerm where
  carrier := {p | ∀ s, pieceArity (p s) = pieceArity s}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb s => (ha (b s)).trans (hb s)
  inv_mem' := fun {p} h s => by
    have he := h (p.symm s)
    rw [Equiv.apply_symm_apply] at he
    exact he.symm

set_option maxRecDepth 4096 in
private theorem arityCheck :
    (turns.all fun t => referenceStickers.all (fun s => pieceArity (action t s) == pieceArity s)) = true := by
  decide +native

theorem cubeGroup_preserves_arity {p : PositionPerm} (hp : p ∈ cubeGroup) (s : Sticker 0) :
    pieceArity (p s) = pieceArity s := by
  have hs : cubeGroup ≤ arityStabilizer := by
    rw [cubeGroup, Subgroup.closure_le]
    rintro a ha
    change a ∈ turns.map action at ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact fun x => beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp arityCheck t ht)
      x (mem_referenceStickers x))
  exact hs hp s

def preservedPhase : Subgroup PositionPerm := cubeGroup ⊓ phaseStabilizer

theorem phaseTwo_le_preservedPhase : phaseTwoGroup ≤ preservedPhase := by
  rw [phaseTwoGroup, Subgroup.closure_le]
  intro p hp
  change p ∈ phaseTwoMoves.map action at hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  exact ⟨Subgroup.subset_closure (List.mem_map.mpr ⟨t, mem_turns t, rfl⟩), phaseTwo_preserves ht⟩

def markedStickers (arity : ℕ) (label : Axis) : List (Sticker 0) :=
  referenceStickers.filter fun s => pieceArity s == arity && phaseLabel s == some label

abbrev Mark (arity : ℕ) (label : Axis) := {s : Sticker 0 // s ∈ markedStickers arity label}

theorem mark_mem_iff {arity : ℕ} {label : Axis} {s : Sticker 0} :
    s ∈ markedStickers arity label ↔ pieceArity s = arity ∧ phaseLabel s = some label := by
  simp only [markedStickers, List.mem_filter, mem_referenceStickers, true_and, Bool.and_eq_true, beq_iff_eq]

theorem marked_image {arity : ℕ} {label : Axis} {s : Sticker 0}
    (p : preservedPhase) (hs : s ∈ markedStickers arity label) :
    p.val s ∈ markedStickers arity label := by
  obtain ⟨h₁, h₂⟩ := mark_mem_iff.mp hs
  exact mark_mem_iff.mpr ⟨(cubeGroup_preserves_arity p.property.1 s).trans h₁, (p.property.2 s).trans h₂⟩

def markedPermutation (p : preservedPhase) (arity : ℕ) (label : Axis) :
    Equiv.Perm (Mark arity label) where
  toFun s := ⟨p.val s.val, marked_image p s.property⟩
  invFun s := ⟨p.val.symm s.val, marked_image p⁻¹ s.property⟩
  left_inv s := Subtype.ext (p.val.symm_apply_apply s.val)
  right_inv s := Subtype.ext (p.val.apply_symm_apply s.val)

instance oddThreeStickerDecEq : DecidableEq (Sticker 0) :=
  fun a b => decidable_of_iff (a.val == b.val) (beq_iff_eq.trans Subtype.ext_iff.symm)

set_option maxRecDepth 4096 in
private theorem reference_nodup : referenceStickers.Nodup := by decide +native

private theorem marked_nodup (arity : ℕ) (label : Axis) : (markedStickers arity label).Nodup :=
  reference_nodup.filter _

set_option maxRecDepth 4096 in
theorem marked_sizes :
    (markedStickers 3 .y).length = 8 ∧ (markedStickers 2 .y).length = 8 ∧
    (markedStickers 2 .x).length = 4 := by
  decide +native

theorem mark_card (arity : ℕ) (label : Axis) :
    Nat.card (Mark arity label) = (markedStickers arity label).length := by
  rw [Nat.card_congr ((marked_nodup arity label).getEquiv _).symm, Nat.card_fin]

def middleWitness (i : Fin 2) : Mark 2 .x :=
  let h : i.val < (markedStickers 2 .x).length := i.isLt.trans_le (by rw [marked_sizes.2.2]; decide)
  ⟨(markedStickers 2 .x)[i.val], List.getElem_mem h⟩

theorem middleWitness_injective : Function.Injective middleWitness := by
  intro a b h
  apply Fin.ext
  apply (marked_nodup 2 .x).getElem_inj.mp
  exact congrArg Subtype.val h

def middleImages (p : preservedPhase) : Fin 2 ↪ Mark 2 .x :=
  ⟨fun i => markedPermutation p 2 .x (middleWitness i),
   (markedPermutation p 2 .x).injective.comp middleWitness_injective⟩

abbrev PhaseCoordinates :=
  Equiv.Perm (Mark 3 .y) × Equiv.Perm (Mark 2 .y) × (Fin 2 ↪ Mark 2 .x)

def phaseCoordinates (p : preservedPhase) : PhaseCoordinates :=
  (markedPermutation p 3 .y, markedPermutation p 2 .y, middleImages p)

set_option maxRecDepth 8192 in
private theorem cubePrefixPivots :
    ((cubeChain.take 18).map StabilizerLevel.pivot) =
      markedStickers 3 .y ++ markedStickers 2 .y ++ (markedStickers 2 .x).take 2 := by
  decide +native

set_option maxRecDepth 8192 in
private theorem cubeTail :
    (cubeChain.drop 18).length = 1 ∧
      (StabilizerChain.representatives (cubeChain.drop 18)).all (fun r =>
        if phaseOne r = phaseOne 1 then stickerSignature r == stickerSignature 1 else true) = true := by
  decide +native

private theorem cubeMarks_faithful (p : preservedPhase)
    (hfixed : ∀ l ∈ cubeChain.take 18, p.val l.pivot = l.pivot) :
    p = 1 := by
  have hv := cubeChain_verified
  simp only [verifies, Bool.and_eq_true] at hv
  have hp := StabilizerChain.products_drop_of_fixes 18 cubeChain p.val hv.1.1.1 hv.1.1.2
    ((cubeGroup_products p.val).mp p.property.1) hfixed
  have hone := cubeTail.1
  have htail : p.val ∈ StabilizerChain.representatives (cubeChain.drop 18) := by
    generalize hdrop : cubeChain.drop 18 = tail at hp hone ⊢
    cases tail with
    | nil => simp at hone
    | cons row rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hone)
      subst rest
      obtain ⟨r, hr, u, hu, he⟩ := hp
      change u = 1 at hu
      subst u
      simpa only [StabilizerChain.representatives, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, mul_one] using he ▸ hr
  have hr := List.all_eq_true.mp cubeTail.2 p.val htail
  rw [ite_eq_left (phaseOne_solved_iff.mpr p.property.2)] at hr
  exact Subtype.ext (stickerSignature_inj (beq_iff_eq.mp hr))

set_option maxHeartbeats 1000000 in
theorem phaseCoordinates_injective : Function.Injective phaseCoordinates := by
  intro p q h
  have hc₁ : markedPermutation p 3 .y = markedPermutation q 3 .y := congrArg Prod.fst h
  have hc₂ : markedPermutation p 2 .y = markedPermutation q 2 .y := congrArg (Prod.fst ∘ Prod.snd) h
  have hc₃ : middleImages p = middleImages q := congrArg (Prod.snd ∘ Prod.snd) h
  have hmark : ∀ s ∈ markedStickers 3 .y ++ markedStickers 2 .y ++ (markedStickers 2 .x).take 2,
      p.val s = q.val s := by
    intro s hs
    simp only [List.mem_append] at hs
    rcases hs with (h₁ | h₂) | h₃
    · exact congrArg (fun f : Equiv.Perm (Mark 3 .y) => (f ⟨s, h₁⟩).val) hc₁
    · exact congrArg (fun f : Equiv.Perm (Mark 2 .y) => (f ⟨s, h₂⟩).val) hc₂
    · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h₃
      have hpos : i < 2 := hi.trans_le (by rw [List.length_take]; exact min_le_left _ _)
      let j : Fin 2 := ⟨i, hpos⟩
      have hval : (middleWitness j).val = s := by
        simpa only [List.getElem_take, middleWitness, j] using he
      have hf := congrArg (fun f : Fin 2 ↪ Mark 2 .x => (f j).val) hc₃
      change p.val (middleWitness j).val = q.val (middleWitness j).val at hf
      simpa only [hval] using hf
  let d := q⁻¹ * p
  have he : d = 1 := cubeMarks_faithful d (by
    intro l hl
    have hm : l.pivot ∈ (cubeChain.take 18).map StabilizerLevel.pivot :=
      List.mem_map.mpr ⟨l, hl, rfl⟩
    rw [cubePrefixPivots] at hm
    change q.val.symm (p.val l.pivot) = l.pivot
    rw [hmark l.pivot hm, Equiv.symm_apply_apply])
  exact (inv_mul_eq_one.mp he).symm

theorem phaseCoordinates_card : Nat.card PhaseCoordinates = 19508428800 := by
  classical
  have h₁ := (mark_card 3 .y).trans marked_sizes.1
  have h₂ := (mark_card 2 .y).trans marked_sizes.2.1
  let e : Mark 2 .x ≃ Fin 4 := ((marked_nodup 2 .x).getEquiv _).symm.trans (finCongr marked_sizes.2.2)
  have hmid : Nat.card (Fin 2 ↪ Mark 2 .x) = 12 := by
    rw [Nat.card_congr (Equiv.embeddingCongr (Equiv.refl _) e), Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    decide
  unfold PhaseCoordinates
  rw [Nat.card_prod, Nat.card_prod, Nat.card_perm, Nat.card_perm, h₁, h₂, hmid]
  decide

instance : Finite PhaseCoordinates := Nat.finite_of_card_ne_zero (by rw [phaseCoordinates_card]; decide)

theorem preservedPhase_order_le : Nat.card preservedPhase ≤ 19508428800 := by
  rw [← phaseCoordinates_card]
  exact Nat.card_le_card_of_injective _ phaseCoordinates_injective

theorem phaseTwoGroup_eq : phaseTwoGroup = preservedPhase := by
  have : Finite preservedPhase := Finite.of_injective _ phaseCoordinates_injective
  exact Subgroup.eq_of_le_of_card_ge phaseTwo_le_preservedPhase
    (phaseTwoGroup_order.symm ▸ preservedPhase_order_le)

/-- All coordinate combinations occur, so one bitmap address per combination
suffices for the phase-two group. -/
theorem phaseCoordinates_bijective : Function.Bijective phaseCoordinates := by
  classical
  have : Finite preservedPhase := Finite.of_injective _ phaseCoordinates_injective
  have := Fintype.ofFinite preservedPhase
  have := Fintype.ofFinite PhaseCoordinates
  have h : Fintype.card preservedPhase = Fintype.card PhaseCoordinates := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← phaseTwoGroup_eq,
      phaseTwoGroup_order, phaseCoordinates_card]
  let e := Fintype.equivOfCardEq h
  exact ⟨phaseCoordinates_injective, (Finite.injective_iff_surjective_of_equiv e).mp phaseCoordinates_injective⟩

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
    phaseOne p = phaseOne q ↔ q⁻¹ * p ∈ phaseTwoGroup := by
  rw [phaseTwoGroup_eq, phaseOne_eq_iff]
  exact ⟨fun h => ⟨cubeGroup.mul_mem (cubeGroup.inv_mem hq) hp, h⟩, fun h => h.2⟩

end Rubik.Cube.Odd.HTM
