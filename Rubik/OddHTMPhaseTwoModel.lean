module

public import Rubik.OddHTMChainData
public meta import Rubik.OddHTMChainData
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.Finite.Perm
import Mathlib.Tactic

/-! Marked stickers and their permutations in the phase-two model. -/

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
  decide +kernel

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
private theorem reference_nodup : referenceStickers.Nodup := by decide +kernel

private theorem marked_nodup (arity : ℕ) (label : Axis) : (markedStickers arity label).Nodup :=
  reference_nodup.filter _

set_option maxRecDepth 4096 in
theorem marked_sizes :
    (markedStickers 3 .y).length = 8 ∧ (markedStickers 2 .y).length = 8 ∧
    (markedStickers 2 .x).length = 4 := by
  decide +kernel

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

end Rubik.Cube.Odd.HTM
