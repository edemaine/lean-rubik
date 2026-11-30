module

public import Rubik.Slotnet61RareChoices
public import Rubik.Slotnet59RowEncoding
public import Rubik.SparseRowConcentration
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Convert the marked-mask counts into proportions and check the
exponential tail inequalities for the three sparse widths. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Finset Network

abbrev EightMask (n : ℕ) := {x : BitVec n // x.cpop.toNat = 8}

def eightMaskEquiv (n : ℕ) :
    EightMask n ≃ ↥((univ : Finset (Fin n)).powersetCard 8) where
  toFun x := ⟨Slotnet59.marked x.val, mem_powersetCard.mpr
    ⟨subset_univ _, (Slotnet59.marked_card x.val).trans x.property⟩⟩
  invFun s := ⟨pack fun i => decide (i ∈ s.val), by
    rw [cpop_pack]
    simpa using (mem_powersetCard.mp s.property).2⟩
  left_inv x := by
    apply Subtype.ext
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (pack fun j => decide (j ∈ Slotnet59.marked x.val)).getLsbD (⟨i, hi⟩ : Fin n).val =
      x.val.getLsbD i
    rw [getLsbD_pack]
    simp only [Slotnet59.marked, mem_filter, mem_univ, true_and]
    cases x.val.getLsbD i <;> rfl
  right_inv s := by
    apply Subtype.ext
    ext i
    simp only [Slotnet59.marked, mem_filter, mem_univ, true_and, getLsbD_pack,
      decide_eq_true_eq]

instance eightMaskFintype (n : ℕ) : Fintype (EightMask n) :=
  Fintype.ofEquiv _ (eightMaskEquiv n).symm

theorem eightMask_card (n : ℕ) : Fintype.card (EightMask n) = n.choose 8 := by
  rw [Fintype.card_congr (eightMaskEquiv n), Fintype.card_coe, card_powersetCard,
    card_univ, Fintype.card_fin]

def markedMasks (n : ℕ) (bits : ℕ) : Finset (EightMask n) :=
  univ.filter fun x => bits.testBit x.val.toNat

theorem markedMasks_card_le (n bits : ℕ) : (markedMasks n bits).card ≤ bitmapCard n bits := by
  rw [bitmapCard_eq_card]
  apply card_le_card_of_injOn (fun x : EightMask n => x.val.toFin)
  · intro x hx
    have hbit : bits.testBit x.val.toNat = true := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, hbit⟩
  · intro x _ y _ h
    exact Subtype.ext (BitVec.eq_of_toNat_eq (congrArg Fin.val h))

theorem split24_first_rate :
    ((markedMasks 24 split24FirstOn).card : ℝ) ≤
      (10511 / 735471 : ℝ) * Fintype.card (EightMask 24) := by
  have hc := (markedMasks_card_le 24 split24FirstOn).trans_eq split24_first_on_card
  have hs : (24 : ℕ).choose 8 = 735471 := by decide
  rw [eightMask_card, hs]
  convert (Nat.cast_le.mpr hc : ((markedMasks 24 split24FirstOn).card : ℝ) ≤ 10511) using 1; norm_num

theorem split24_second_rate :
    ((markedMasks 24 split24SecondOn).card : ℝ) ≤
      (483 / 735471 : ℝ) * Fintype.card (EightMask 24) := by
  have hc := (markedMasks_card_le 24 split24SecondOn).trans_eq split24_second_on_card
  have hs : (24 : ℕ).choose 8 = 735471 := by decide
  rw [eightMask_card, hs]
  convert (Nat.cast_le.mpr hc : ((markedMasks 24 split24SecondOn).card : ℝ) ≤ 483) using 1; norm_num

theorem split16_first_rate :
    ((markedMasks 16 split16FirstOn).card : ℝ) ≤
      (722 / 12870 : ℝ) * Fintype.card (EightMask 16) := by
  have hc := (markedMasks_card_le 16 split16FirstOn).trans_eq split16_first_on_card
  have hs : (16 : ℕ).choose 8 = 12870 := by decide
  rw [eightMask_card, hs]
  convert (Nat.cast_le.mpr hc : ((markedMasks 16 split16FirstOn).card : ℝ) ≤ 722) using 1; norm_num

theorem first_tail_margin : (1 + (10511 / 735471) / 16 : ℝ) ^ 64 < 17 / 16 := by
  have h : (1 + (10511 / 735471) / 16 : ℚ) ^ 64 < 17 / 16 := by decide +kernel
  have hcast := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hcast
  exact hcast

theorem second_tail_margin : (1 + (483 / 735471) / 16 : ℝ) ^ 1024 < 17 / 16 := by
  have h : (1 + (483 / 735471) / 16 : ℚ) ^ 1024 < 17 / 16 := by decide +kernel
  have hcast := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hcast
  exact hcast

theorem third_tail_margin : (1 + (722 / 12870) / 16 : ℝ) ^ 32 < (17 / 16) ^ 2 := by
  have h : (1 + (722 / 12870) / 16 : ℚ) ^ 32 < (17 / 16) ^ 2 := by decide +kernel
  have hcast := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hcast
  exact hcast

end Rubik.Cube.Slotnet61
