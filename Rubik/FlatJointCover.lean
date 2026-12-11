module

public import Rubik.FlatJointRouting
public import Rubik.JointCoverMoments
public import Rubik.NetworkColor
import Mathlib.Tactic

/-! From the orbit checks to fixed palettes for whole blocks of rows. -/

@[expose] public section

namespace Rubik.Flat.JointRouting

open Finset
open JointCover (Pattern)

def bitCode (u : Pattern) : Fin 512 := (Network.pack u).toFin

def readBits (a : ℕ) : Pattern := fun k => a.testBit k.val

@[simp] theorem bitCode_bit (u : Pattern) (k : JointCover.Pass) :
    (bitCode u).val.testBit k.val = u k :=
  Network.getLsbD_pack u k

@[simp] private theorem bitCode_readBits {a : ℕ} (ha : a < 512) :
    (bitCode (readBits a)).val = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 9
  · exact bitCode_bit (readBits a) ⟨i, hi⟩
  · rw [Nat.testBit_lt_two_pow, Nat.testBit_lt_two_pow]
    all_goals
      exact (show _ < 2 ^ 9 from by first | exact ha | exact (bitCode (readBits a)).isLt).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))

private theorem agrees_iff (k mask a b : ℕ) (hm : mask < 2 ^ k) :
    agrees k mask a b = true ↔ ∀ i < k, mask.testBit i = true → a.testBit i = b.testBit i := by
  induction k generalizing mask with
  | zero => simp [agrees]
  | succ k ih =>
    by_cases hl : mask < 2 ^ k
    · rw [agrees, ite_eq_left hl, ih _ hl]
      refine ⟨fun h i hi hbit => ?_, fun h i hi => h i (by omega)⟩
      have hik : i < k := by
        by_contra! hn
        have hf := Nat.testBit_lt_two_pow (hl.trans_le (Nat.pow_le_pow_right (by decide) hn))
        simp [hf] at hbit
      exact h i hik hbit
    · let d := mask - 2 ^ k
      have he : mask = 2 ^ k + d := by omega
      have hd : d < 2 ^ k := by rw [pow_succ, Nat.mul_two] at hm; omega
      have hb : mask.testBit k = true := by
        rw [he, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]
        rfl
      have hs (i : ℕ) (hi : i < k) : mask.testBit i = d.testBit i := by
        rw [he, Nat.testBit_two_pow_add_gt hi]
      rw [agrees, ite_eq_right hl, Bool.and_eq_true, beq_iff_eq, ih _ hd]
      refine ⟨fun ⟨h, hh⟩ i hi hi' => ?_, fun h => ⟨h k (by omega) hb, ?_⟩⟩
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hil
        · exact h
        · exact hh i hil ((hs i hil).symm.trans hi')
      · intro i hi hi'
        exact h i (by omega) ((hs i hi).trans hi')

def good (p : Bool) (q : Orbit) : Finset Pattern :=
  univ.filter fun u => run p (bitCode u) q = solved

private theorem successful_nodup (p : Bool) (q : Orbit) : (successful p q).Nodup := by
  exact ((List.nodup_finRange _).filter _).map Fin.val_injective

@[simp] private theorem mem_successful (p : Bool) (q : Orbit) (a : ℕ) :
    a ∈ successful p q ↔ ∃ ha : a < 512, run p ⟨a, ha⟩ q = solved := by
  simp only [successful, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
  constructor
  · rintro ⟨⟨a', ha'⟩, h, rfl⟩
    exact ⟨ha', h⟩
  · rintro ⟨ha, h⟩
    exact ⟨⟨a, ha⟩, h, rfl⟩

private theorem successful_image (p : Bool) (q : Orbit) :
    (good p q).image (fun u => (bitCode u).val) = (successful p q).toFinset := by
  ext a
  simp only [mem_image, good, mem_filter, mem_univ, true_and, List.mem_toFinset, mem_successful]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(bitCode u).isLt, hu⟩
  · rintro ⟨ha, h⟩
    have hb := bitCode_readBits ha
    have hfin : bitCode (readBits a) = (⟨a, ha⟩ : Fin 512) := Fin.ext hb
    exact ⟨readBits a, hfin.symm ▸ h, hb⟩

private theorem bitCode_injective : Function.Injective (fun u => (bitCode u).val) := by
  intro u v h
  funext k
  simpa using congrArg (fun a : ℕ => a.testBit k.val) h

theorem good_card (p : Bool) (q : Orbit) : (good p q).card = (successful p q).length := by
  rw [← card_image_of_injective _ bitCode_injective, successful_image,
    List.toFinset_card_of_nodup (successful_nodup p q)]

private theorem pairCount_card (mask : ℕ) (xs : List ℕ) (hn : xs.Nodup) :
    pairCount 9 mask xs xs = ((xs.toFinset ×ˢ xs.toFinset).filter
      (fun ab => agrees 9 mask ab.1 ab.2 = true)).card := by
  let l := (xs.product xs).filter fun ab => agrees 9 mask ab.1 ab.2
  have hh : l.toFinset = (xs.toFinset ×ˢ xs.toFinset).filter
      (fun ab => agrees 9 mask ab.1 ab.2 = true) := by
    ext ab
    rcases ab with ⟨a, b⟩
    simp [l, and_assoc]
  rw [← hh, List.toFinset_card_of_nodup (show l.Nodup from (hn.product hn).filter _)]
  simp [l, pairCount, List.product, List.filter_flatMap, List.length_flatMap,
    List.countP_eq_length_filter, List.filter_map, Function.comp_def]

private theorem maskSize_card (s : Finset JointCover.Pass) :
    maskSize (bitCode (fun k => decide (k ∈ s))).val = s.card := by
  let mask := (bitCode (fun k => decide (k ∈ s))).val
  have he : ((List.range 9).filter fun i => mask.testBit i).toFinset = s.image Fin.val := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, mem_image]
    constructor
    · rintro ⟨hi, ht⟩
      have ht' := bitCode_bit (fun k => decide (k ∈ s)) ⟨i, hi⟩
      change mask.testBit i = decide (⟨i, hi⟩ ∈ s) at ht'
      exact ⟨⟨i, hi⟩, of_decide_eq_true (ht'.symm.trans ht), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k.isLt, by simpa [mask] using hk⟩
  rw [maskSize, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _), he,
    card_image_of_injective _ Fin.val_injective]

set_option maxRecDepth 2048 in
theorem overlap_card (p : Bool) (q : Orbit) (s : Finset JointCover.Pass) :
    (JointCover.agreeing s (good p q)).card =
      pairCount 9 (bitCode (fun k => decide (k ∈ s))).val (successful p q) (successful p q) := by
  let mask := bitCode (fun k => decide (k ∈ s))
  let enc := fun uv : Pattern × Pattern => ((bitCode uv.1).val, (bitCode uv.2).val)
  have hi : Function.Injective enc := fun _ _ h =>
    Prod.ext (bitCode_injective (congrArg Prod.fst h)) (bitCode_injective (congrArg Prod.snd h))
  have hrel (u v : Pattern) :
      (∀ k ∈ s, u k = v k) ↔ agrees 9 mask.val (bitCode u).val (bitCode v).val = true := by
    rw [agrees_iff _ _ _ _ mask.isLt]
    refine ⟨fun h i hi hbit => ?_, fun h k hk => ?_⟩
    · have hm := bitCode_bit (fun k => decide (k ∈ s)) ⟨i, hi⟩
      change mask.val.testBit i = decide (⟨i, hi⟩ ∈ s) at hm
      have hh : (⟨i, hi⟩ : JointCover.Pass) ∈ s := of_decide_eq_true (hm.symm.trans hbit)
      rw [bitCode_bit u ⟨i, hi⟩, bitCode_bit v ⟨i, hi⟩]
      exact h ⟨i, hi⟩ hh
    · simpa only [bitCode_bit] using h k.val k.isLt (by simpa [mask] using hk)
  rw [pairCount_card _ _ (successful_nodup p q), ← card_image_of_injective _ hi]
  congr 1
  ext ab
  simp only [JointCover.agreeing, mem_image, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, rfl⟩
    change (((bitCode u).val ∈ (successful p q).toFinset) ∧
      ((bitCode v).val ∈ (successful p q).toFinset)) ∧
      agrees 9 mask.val (bitCode u).val (bitCode v).val = true
    have hmem (z : Pattern) (hz : z ∈ good p q) : (bitCode z).val ∈ (successful p q).toFinset :=
      successful_image p q ▸ mem_image_of_mem (fun u => (bitCode u).val) hz
    exact ⟨⟨hmem u hu, hmem v hv⟩, (hrel u v).mp huv⟩
  · rintro ⟨⟨ha, hb⟩, hab⟩
    rw [← successful_image] at ha hb
    obtain ⟨u, hu, hea⟩ := mem_image.mp ha
    obtain ⟨v, hv, heb⟩ := mem_image.mp hb
    have hab' : agrees 9 mask.val (bitCode u).val (bitCode v).val = true :=
      hea.symm ▸ heb.symm ▸ hab
    exact ⟨(u, v), ⟨⟨hu, hv⟩, (hrel u v).mpr hab'⟩, Prod.ext hea heb⟩

def rate : ℚ := 12209 / 10000

theorem good_nonempty (p : Bool) (q : Orbit) (hq : valid q = true) : (good p q).Nonempty := by
  rw [← card_pos, good_card]
  exact (by decide : 0 < 85).trans_le (overlap_bound p q hq 0).1

theorem rate_bound (p : Bool) (q : Orbit) (hq : valid q = true) (s : Finset JointCover.Pass) :
    ((JointCover.agreeing s (good p q)).card : ℚ) * 2 ^ s.card ≤
      ((good p q).card : ℚ) ^ 2 * rate ^ s.card := by
  have h := (overlap_bound p q hq (bitCode (fun k => decide (k ∈ s)))).2
  rw [maskSize_card, ← overlap_card, ← good_card] at h
  unfold rate
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_assoc, ← mul_pow]
  exact_mod_cast h

end Rubik.Flat.JointRouting
