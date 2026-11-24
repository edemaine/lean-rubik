module

public import Rubik.OddHTMCanonicalCover
public import Rubik.OddHTMPackedPublishedCover
import Mathlib.Tactic

/-! The published job order distinguishes valid phase-one coordinates. This
allows canonical coset rosters to be checked by cardinality. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 4096 in
private theorem middleAt_middleOrder_check :
    ((List.range 4096).all fun i =>
      let m := BitVec.ofNat 12 i
      middleAt (middleOrder m) == m) = true := by
  decide +native

private theorem middleAt_middleOrder (m : EdgeMask) : middleAt (middleOrder m) = m := by
  have h := List.all_eq_true.mp middleAt_middleOrder_check m.toNat (List.mem_range.mpr m.isLt)
  have he : BitVec.ofNat 12 m.toNat = m := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m.isLt]
  exact beq_iff_eq.mp (by simpa only [he] using h)

private theorem completeFlips_low {i : ℕ} (hi : i < 2048) :
    (completeFlips i).toNat % 2048 = i := by
  simp only [completeFlips, Nat.mod_eq_of_lt hi, BitVec.toNat_ofNat]
  omega

private theorem completeFlips_of_mem {f : EdgeMask} (hf : f ∈ flipMasks) :
    completeFlips (f.toNat % 2048) = f := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
  rw [completeFlips_low (List.mem_range.mp hi)]

theorem CoverKey.eq_of_code {a b : CoverKey} (ha : a.2 ∈ flipMasks) (hb : b.2 ∈ flipMasks)
    (h : a.code = b.code) : a = b := by
  have ha' := (middleOrder a.1).isLt
  have hb' := (middleOrder b.1).isLt
  unfold CoverKey.code at h
  have hm : (middleOrder a.1).toNat = (middleOrder b.1).toNat := by omega
  have hf : a.2.toNat % 2048 = b.2.toNat % 2048 := by omega
  apply Prod.ext
  · have e := congrArg middleAt (BitVec.eq_of_toNat_eq hm)
    simpa only [middleAt_middleOrder] using e
  · rw [← completeFlips_of_mem ha, ← completeFlips_of_mem hb, hf]

private theorem foldl_twistCode (digits : List ℕ) (n : ℕ) :
    digits.foldl (fun acc digit => 3 * acc + digit) n =
      Nat.ofDigits 3 digits.reverse + 3 ^ digits.length * n := by
  induction digits generalizing n with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih, Nat.ofDigits_reverse_cons, List.length_cons, pow_succ]
    ring

theorem twistCode_eq_ofDigits (b : TwistKey) :
    twistCode b = Nat.ofDigits 3 (twistDigits b).reverse := by
  unfold twistCode
  change (twistDigits b).foldl (fun n d => 3 * n + d) 0 = _
  simp only [foldl_twistCode, mul_zero, add_zero]

theorem twistCode_lt (b : TwistKey) : twistCode b < 2187 := by
  rw [twistCode_eq_ofDigits]
  have h := Nat.ofDigits_lt_base_pow_length (b := 3) (l := (twistDigits b).reverse)
    (by decide) (fun n hn => twistDigits_lt b n (List.mem_reverse.mp hn))
  simpa only [twistDigits, List.length_reverse, List.length_ofFn,
    show (3 : ℕ) ^ 7 = 2187 by decide] using h

theorem twistCode_injective : Function.Injective twistCode := by
  intro a b h
  rw [twistCode_eq_ofDigits, twistCode_eq_ofDigits] at h
  have hr := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 3)
    (by simp only [twistDigits, List.length_reverse, List.length_ofFn])
    (fun n hn => twistDigits_lt a n (List.mem_reverse.mp hn))
    (fun n hn => twistDigits_lt b n (List.mem_reverse.mp hn)) h
  apply twistRank_injective
  exact Fin.ext (congrArg (Nat.ofDigits 3) (List.reverse_injective hr))

theorem jobOrder_eq_of_valid {a b : CoverKey × TwistKey} (ha : ValidPackedKey a) (hb : ValidPackedKey b)
    (h : jobOrder a = jobOrder b) : a = b := by
  have ha' := twistCode_lt a.2
  have hb' := twistCode_lt b.2
  unfold jobOrder at h
  have he : a.1.code = b.1.code := by omega
  have ht : twistCode a.2 = twistCode b.2 := by omega
  exact Prod.ext (CoverKey.eq_of_code ha.2 hb.2 he) (twistCode_injective ht)


private theorem jobKey_eq_of_eval {u v : List Turn} (h : eval action u = eval action v) :
    jobKey u = jobKey v := by
  simpa only [decodeJobKey_word] using congrArg (fun g => decodeJobKey (phaseOne g)) h

theorem axialJobKey_one_word (w : List Turn) :
    axialJobKey 1 (jobKey w).1 (jobKey w).2 = jobKey w := by
  obtain ⟨v, hv, hk⟩ := exists_axialWord identity_mem_axialSymmetries w
  exact hk.symm.trans (jobKey_eq_of_eval (by simpa using hv))

theorem axialJobKey_mul_word (w : List Turn) {a b : PositionPerm}
    (ha : a ∈ axialSymmetries) (hb : b ∈ axialSymmetries) :
    let k := axialJobKey a (jobKey w).1 (jobKey w).2
    axialJobKey b k.1 k.2 = axialJobKey (a * b) (jobKey w).1 (jobKey w).2 := by
  obtain ⟨u, hu, hku⟩ := exists_axialWord ha w
  obtain ⟨v, hv, hkv⟩ := exists_axialWord hb u
  obtain ⟨uv, huv, hkuv⟩ := exists_axialWord (axialSymmetries_mul ha hb) w
  have h : eval action v = eval action uv := by
    rw [hv, hu, huv]
    group
  dsimp only
  rw [← hku, ← hkv, ← hkuv]
  exact jobKey_eq_of_eval h

theorem axialJobKey_inv_word (w : List Turn) {a : PositionPerm} (ha : a ∈ axialSymmetries) :
    let k := axialJobKey a (jobKey w).1 (jobKey w).2
    axialJobKey a⁻¹ k.1 k.2 = jobKey w := by
  simpa only [mul_inv_cancel, axialJobKey_one_word] using
    axialJobKey_mul_word w ha (axialSymmetries_inv ha)

def IsSelectedCanonicalJob (k : CoverKey × TwistKey) : Prop :=
  publishedCover.selected k.1 = true ∧
    ∀ a ∈ axialSymmetries, publishedCover.selected (axialJobKey a k.1 k.2).1 = true →
      jobOrder k ≤ jobOrder (axialJobKey a k.1 k.2)

theorem selectedCanonicalJob_eq_of_axial {u v : List Turn} {a : PositionPerm}
    (ha : a ∈ axialSymmetries)
    (h : axialJobKey a (jobKey u).1 (jobKey u).2 = jobKey v)
    (hu : IsSelectedCanonicalJob (jobKey u)) (hv : IsSelectedCanonicalJob (jobKey v)) :
    jobKey u = jobKey v := by
  have hback : axialJobKey a⁻¹ (jobKey v).1 (jobKey v).2 = jobKey u := by
    rw [← h]
    exact axialJobKey_inv_word u ha
  apply jobOrder_eq_of_valid (validPackedKey_word u) (validPackedKey_word v)
  apply le_antisymm
  · simpa only [h] using hu.2 a ha (h.symm ▸ hv.1)
  · simpa only [hback] using hv.2 a⁻¹ (axialSymmetries_inv ha) (hback.symm ▸ hu.1)

noncomputable def selectedCanonicalJobs : Finset (CoverKey × TwistKey) := by
  classical
  let edges := middleMasks.toFinset ×ˢ flipMasks.toFinset
  exact (edges ×ˢ (Finset.univ : Finset TwistKey)).filter IsSelectedCanonicalJob

theorem mem_selectedCanonicalJobs (k : CoverKey × TwistKey) :
    k ∈ selectedCanonicalJobs ↔ ValidPackedKey k ∧ IsSelectedCanonicalJob k := by
  classical
  simp [selectedCanonicalJobs, ValidPackedKey]

set_option linter.constructorNameAsVariable false in
/-- A roster of solved canonical jobs suffices once its cardinality reaches the
cardinality of the selected domain. -/
theorem diameter20_of_selectedCanonicalJobs_card (solved : Finset (CoverKey × TwistKey))
    (hkeys : solved ⊆ selectedCanonicalJobs)
    (hsolve : ∀ w : List Turn, jobKey w ∈ solved → SolvedBy 20 (eval action w))
    (hcount : selectedCanonicalJobs.card ≤ solved.card) : OuterDiameterLE 20 := by
  have he := Finset.eq_of_subset_of_card_le hkeys hcount
  apply diameter20_of_remaining_canonical_published_cosets
  intro w hselected _ hcanonical
  have hcanonicalJob : IsSelectedCanonicalJob (jobKey w) := by
    constructor
    · exact hselected
    · exact hcanonical
  have hm : jobKey w ∈ selectedCanonicalJobs := by
    rw [mem_selectedCanonicalJobs]
    exact ⟨validPackedKey_word w, hcanonicalJob⟩
  rw [← he] at hm
  exact hsolve w hm

end Rubik.Cube.Odd.HTM
