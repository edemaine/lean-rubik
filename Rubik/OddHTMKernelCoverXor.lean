module

public import Rubik.PackedBitRows
import Mathlib.Tactic

/-! Translate a bitmap indexed by twelve-bit masks by an XOR constant. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network

def flipStage (i : Fin 12) : BitRouteStage :=
  ⟨2 ^ i.val, spreadRows (2 * 2 ^ i.val) (2 ^ (11 - i.val)) ((2 : Nat) ^ (2 ^ i.val) - 1)⟩

private theorem flipStage_width (i : Fin 12) :
    (2 * 2 ^ i.val) * 2 ^ (11 - i.val) = 4096 := by
  fin_cases i <;> decide

private theorem flipStage_valid (i : Fin 12) :
    (flipStage i).valid = true ∧ ((flipStage i).lower <<< (flipStage i).distance) < 2 ^ 4096 := by
  fin_cases i <;> decide +kernel

private theorem xor_one_eq (n : Nat) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  have h1 := Nat.div_add_mod (n ^^^ 1) 2
  have h2 := Nat.div_add_mod n 2
  have hm := Nat.mod_two_eq_zero_or_one n
  have hdiv : (n ^^^ 1) / 2 = n / 2 := by
    simp only [Nat.xor_div_two, show 1 / 2 = 0 by decide, Nat.xor_zero]
  have hl : (n ^^^ 1) % 2 = n % 2 ^^^ 1 := by
    have h := Nat.xor_mod_two_pow (a := n) (b := 1) (n := 1)
    simpa only [pow_one, Nat.mod_eq_of_lt (by decide : 1 < 2)] using h
  rw [hdiv, hl] at h1
  rcases hm with hm | hm <;> rw [hm] at h1 h2 ⊢ <;> simp at * <;> omega

private theorem xor_pow_eq (n k : Nat) :
    n ^^^ 2 ^ k = if n / 2 ^ k % 2 = 0 then n + 2 ^ k else n - 2 ^ k := by
  let d := 2 ^ k
  have hd : 0 < d := Nat.two_pow_pos k
  have ha := Nat.div_add_mod (n ^^^ d) d
  have hb := Nat.div_add_mod n d
  change n ^^^ d = if n / d % 2 = 0 then n + d else n - d
  have he : (n ^^^ d) / d = n / d ^^^ 1 := by
    rw [show d = 2 ^ k from rfl, Nat.xor_div_two_pow, Nat.div_self hd]
  have hm : (n ^^^ d) % d = n % d := by
    rw [show d = 2 ^ k from rfl, Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  rw [he, hm, xor_one_eq] at ha
  by_cases hn : n / d % 2 = 0
  · rw [ite_eq_left hn, Nat.mul_add, Nat.mul_one] at ha
    rw [ite_eq_left hn]
    omega
  · rw [ite_eq_right hn] at ha ⊢
    have hq : 1 ≤ n / d := Nat.one_le_iff_ne_zero.mpr fun h => hn (by rw [h])
    rw [Nat.mul_sub_left_distrib, Nat.mul_one] at ha
    have hpos := Nat.mul_le_mul_left d hq
    omega

private theorem flipStage_testBit (i : Fin 12) (n : Nat) (hn : n < 4096) :
    (flipStage i).lower.testBit n = decide (n / 2 ^ i.val % 2 = 0) := by
  let d := 2 ^ i.val
  let w := 2 * d
  have hd : 0 < d := Nat.two_pow_pos _
  have hw : 0 < w := by dsimp [w]; omega
  have hk : n / w < 2 ^ (11 - i.val) := by
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    rw [Nat.mul_comm]
    exact (flipStage_width i).symm ▸ hn
  have hl : n % w < w := Nat.mod_lt n hw
  have hv := Nat.div_add_mod n w
  have he : decide (n % w < d) = decide (n / d % 2 = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have h1 : n % w = n % d + d * (n / d % 2) := by
      have hdvd : d ∣ w := ⟨2, Nat.mul_comm _ _⟩
      have hmod := Nat.mod_mod_of_dvd n hdvd
      have hdiv : n % w / d = n / d % 2 := by
        simp only [w]
        rw [Nat.mul_comm 2 d, Nat.mod_mul_right_div_self]
      have hsplit := Nat.div_add_mod (n % w) d
      rw [hmod, hdiv] at hsplit
      omega
    rw [h1]
    rcases Nat.mod_two_eq_zero_or_one (n / d) with hz | hb
    · simp [hz, Nat.mod_lt _ hd]
    · simp [hb]
  change (spreadRows w (2 ^ (11 - i.val)) (2 ^ d - 1)).testBit n = _
  conv_lhs => rw [← hv]
  rw [spreadRows_testBit _ _ _ _ _ hk hl, Nat.testBit_two_pow_sub_one, he]

private theorem flipStage_pull (i : Fin 12) (n : Nat) (hn : n < 4096) :
    (flipStage i).pull n = n ^^^ 2 ^ i.val := by
  let d : Nat := 2 ^ i.val
  rw [BitRouteStage.pull, flipStage_testBit _ _ hn, xor_pow_eq]
  have hd : (flipStage i).distance = d := rfl
  simp only [hd, decide_eq_true_eq]
  by_cases h : n / d % 2 = 0
  · have h' : n / 2 ^ i.val % 2 = 0 := h
    simp only [ite_eq_left h']
    rfl
  · have hge : d ≤ n := by
      by_contra! hn
      simp [Nat.div_eq_of_lt hn] at h
    have n' : n - d < 4096 := (Nat.sub_le _ _).trans_lt hn
    have h' : ¬ n / 2 ^ i.val % 2 = 0 := h
    simp only [ite_eq_right h', flipStage_testBit _ _ n']
    have he : (n - d) / d = n / d - 1 := by
      simpa only [Nat.mul_one] using Nat.sub_mul_div n d 1
    have hmod : (n - d) / d % 2 = 0 := by rw [he]; omega
    have hmod' : (n - d) / 2 ^ i.val % 2 = 0 := hmod
    simp only [hge, hmod', decide_true, Bool.true_and, ite_true]
    rfl

def xorIndices (delta : Nat) : List (Fin 12) :=
  (List.finRange 12).filter fun i => delta.testBit i.val

def xorValue (indices : List (Fin 12)) : Nat :=
  indices.foldr (fun i acc => (2 ^ i.val) ^^^ acc) 0

private theorem xorValue_lt (indices : List (Fin 12)) : xorValue indices < 4096 := by
  induction indices with
  | nil => decide
  | cons i is ih =>
    change (2 ^ i.val ^^^ xorValue is) < 2 ^ 12
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ih

private theorem xorValue_bit (indices : List (Fin 12)) (h : indices.Nodup) (n : Nat) :
    (xorValue indices).testBit n = (indices.any fun j => j.val == n) := by
  induction indices with
  | nil => simp [xorValue]
  | cons i is ih =>
    obtain ⟨hm, hn⟩ := List.nodup_cons.mp h
    change ((2 ^ i.val) ^^^ xorValue is).testBit n = _
    rw [Nat.testBit_xor, Nat.testBit_two_pow, ih hn, List.any_cons]
    by_cases he : n = i.val
    · subst n
      have hb : (is.any fun j => j.val == i.val) = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        obtain ⟨j, hj, hji⟩ := List.any_eq_true.mp ht
        have heq : j = i := Fin.ext (beq_iff_eq.mp hji)
        exact hm (heq ▸ hj)
      simp [hb]
    · have he' : i.val ≠ n := Ne.symm he
      simp [he']

private theorem xorValue_xorIndices (delta : Nat) (hdelta : delta < 4096) :
    xorValue (xorIndices delta) = delta := by
  apply Nat.eq_of_testBit_eq
  intro n
  have hnd : (xorIndices delta).Nodup := (List.nodup_finRange _).filter _
  rw [xorValue_bit _ hnd]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, xorIndices, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, he⟩
    exact he ▸ hi
  · intro hb
    have hn : n < 12 := by
      by_contra! hbig
      have hl := hdelta.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hbig)
      rw [Nat.testBit_lt_two_pow hl] at hb
      contradiction
    exact ⟨⟨n, hn⟩, hb, rfl⟩

private theorem xorRoute_index (indices : List (Fin 12)) (n : Nat) (hn : n < 4096) :
    routeIndex (indices.map flipStage) n = n ^^^ xorValue indices := by
  induction indices with
  | nil => simp [routeIndex, xorValue]
  | cons i is ih =>
    change (flipStage i).pull (routeIndex (is.map flipStage) n) = n ^^^ (2 ^ i.val ^^^ xorValue is)
    rw [ih, flipStage_pull _ _ (Nat.xor_lt_two_pow (n := 12) hn (xorValue_lt is)), Nat.xor_assoc,
      Nat.xor_comm (xorValue is) (2 ^ i.val)]

def pullXor (delta bits : Nat) : Nat :=
  applyRowsRoute 4096 1 ((xorIndices delta).map flipStage) bits

theorem pullXor_testBit (delta bits n : Nat) (hd : delta < 4096) (hn : n < 4096) :
    (pullXor delta bits).testBit n = bits.testBit (n ^^^ delta) := by
  let stages := (xorIndices delta).map flipStage
  have hv (s : BitRouteStage) (hs : s ∈ stages) :=
    let ⟨i, _, h⟩ := List.mem_map.mp hs
    h ▸ flipStage_valid i
  have he := applyRowsRoute_testBit 4096 1 stages
    (fun s hs => (hv s hs).1) (fun s hs => (hv s hs).2) bits 0 n (by decide) hn
  simp only [Nat.mul_zero, Nat.zero_add] at he
  exact he.trans (congrArg (bits.testBit ·)
    ((xorRoute_index (xorIndices delta) n hn).trans (congrArg (n ^^^ ·) (xorValue_xorIndices delta hd))))

end Rubik.Cube.Odd.HTM.KernelCover
