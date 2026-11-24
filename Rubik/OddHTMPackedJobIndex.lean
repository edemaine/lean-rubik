module

public import Rubik.OddHTMJobReachable
public import Mathlib.Data.Nat.Digits.Defs
public meta import Rubik.OddHTMCoverTable
import Mathlib.Tactic

/-! Dense indices for all reachable phase-one keys. A coverage bitmap
needs only one bit for each of the 2,217,093,120 possible keys. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def twistDigits (twists : TwistKey) : List Nat := List.ofFn fun i => (twists i).val

theorem twistDigits_lt (twists : TwistKey) : ∀ d ∈ twistDigits twists, d < 3 := by
  intro d hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  exact ZMod.val_lt _

def twistRank (twists : TwistKey) : Fin 2187 :=
  ⟨Nat.ofDigits 3 (twistDigits twists), by
    simpa only [twistDigits, List.length_ofFn, show (3 : Nat) ^ 7 = 2187 by decide] using
      Nat.ofDigits_lt_base_pow_length (b := 3) (by decide) (twistDigits_lt twists)⟩

theorem twistRank_injective : Function.Injective twistRank := by
  intro a b h
  have hd : twistDigits a = twistDigits b :=
    Nat.ofDigits_inj_of_len_eq (by decide : 1 < 3)
      (by simp only [twistDigits, List.length_ofFn]) (twistDigits_lt a) (twistDigits_lt b)
      (congrArg Fin.val h)
  funext i
  apply ZMod.val_injective 3
  have he := congrArg (fun ds : List Nat => ds[i.val]?) hd
  simpa only [twistDigits, List.getElem?_ofFn, i.isLt, dite_true, Option.some.injEq] using he

set_option maxRecDepth 8192 in
theorem packedMaskCounts : middleMasks.length = 495 ∧ flipMasks.length = 2048 := by
  decide +native

def coverMiddleRank (m : ↥middleMasks.toFinset) : Fin 495 :=
  ⟨middleMasks.idxOf m.val, by
    rw [← packedMaskCounts.1]
    exact List.idxOf_lt_length_of_mem (List.mem_toFinset.mp m.property)⟩

def coverFlipRank (f : ↥flipMasks.toFinset) : Fin 2048 :=
  ⟨flipMasks.idxOf f.val, by
    rw [← packedMaskCounts.2]
    exact List.idxOf_lt_length_of_mem (List.mem_toFinset.mp f.property)⟩

def ValidJobKey.rank (key : ValidJobKey) : Fin 2217093120 :=
  finProdFinEquiv (finProdFinEquiv (coverMiddleRank key.1, coverFlipRank key.2.1), twistRank key.2.2)

set_option maxRecDepth 8192 in
theorem ValidJobKey.rank_injective : Function.Injective ValidJobKey.rank := by
  intro a b h
  have ht := (finProdFinEquiv (m := 495 * 2048) (n := 2187)).injective h
  have he := (finProdFinEquiv (m := 495) (n := 2048)).injective (congrArg Prod.fst ht)
  apply Prod.ext
  · apply Subtype.ext
    exact (List.idxOf_inj (List.mem_toFinset.mp a.1.property)).mp (congrArg (fun p => p.1.val) he)
  · apply Prod.ext
    · apply Subtype.ext
      exact (List.idxOf_inj (List.mem_toFinset.mp a.2.1.property)).mp
        (congrArg (fun p => p.2.val) he)
    · exact twistRank_injective (congrArg Prod.snd ht)

theorem ValidJobKey.rank_bijective : Function.Bijective ValidJobKey.rank :=
  (Nat.bijective_iff_injective_and_card _).mpr ⟨ValidJobKey.rank_injective, by
    rw [validJobKey_card, Nat.card_fin]⟩

def coverMiddleRanks : Array Nat := maskTable middleMasks.idxOf
def coverFlipRanks : Array Nat := maskTable flipMasks.idxOf

private theorem maskRank_lookup {n : Nat} (f : BitVec n → Nat) (m : BitVec n) :
    (maskTable f)[m.toNat]?.getD 0 = f m := by
  unfold maskTable
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact m.isLt), Array.getElem_ofFn,
    Option.getD_some]
  rfl

def packedJobAddress (key : CoverKey × TwistKey) : Nat :=
  let c := (twistRank key.2).val
  let m := coverMiddleRanks[key.1.1.toNat]?.getD 0
  let f := coverFlipRanks[key.1.2.toNat]?.getD 0
  c + 2187 * (f + 2048 * m)

set_option maxRecDepth 8192 in
theorem ValidJobKey.rank_val (key : ValidJobKey) : key.rank.val = packedJobAddress key.unpack := by
  simp only [packedJobAddress, ValidJobKey.unpack, coverMiddleRanks, coverFlipRanks, maskRank_lookup]
  rfl

end Rubik.Cube.Odd.HTM
