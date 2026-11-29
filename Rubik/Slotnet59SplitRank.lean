module

public import Rubik.PackedChoose
import Mathlib.Tactic

/-! A fixed-weight mask's rank splits into the contribution of its upper half
and the rank of its lower half at that half's own weight. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open PackedChoose

def rankUpper (lower : Nat) : (upper weight : Nat) → BitVec upper → Nat
  | 0, _, _ => 0
  | n + 1, k, x =>
    if x.msb then Nat.fast_choose (n + lower) k + rankUpper lower n (k - 1) (x.setWidth n)
    else rankUpper lower n k (x.setWidth n)

@[simp] theorem rankBits_cast {n m : Nat} (h : n = m) (k : Nat) (bits : BitVec n) :
    rankBits m k (bits.cast h) = rankBits n k bits := by subst m; rfl

theorem rankBits_append_upper {m n : Nat} (lower : BitVec m) (upper : BitVec n) (k : Nat) :
    rankBits (n + m) k (upper ++ lower) =
      rankUpper m n k upper + rankBits m (k - upper.cpop.toNat) lower := by
  induction upper generalizing k with
  | nil => simp [rankUpper]
  | cons bit tail ih =>
    rw [BitVec.cons_append]
    simp only [rankBits_cast, rankBits, rankUpper, BitVec.msb_cons, BitVec.setWidth_cons,
      BitVec.toNat_cpop_cons]
    cases bit
    · simpa using ih k
    · simp only [Bool.toNat_true, ite_true]
      rw [ih (k - 1)]
      have h : k - (1 + tail.cpop.toNat) = k - 1 - tail.cpop.toNat := by omega
      rw [h, Nat.add_assoc]

def rankLookup (table width index : Nat) : Nat :=
  (table >>> (width * index)) % (2 ^ width)

structure SplitRank (lower upper weight width : Nat) where
  low : Nat
  high : Nat
  lowExact : ∀ x : BitVec lower,
    rankLookup low width x.toNat = rankBits lower x.cpop.toNat x
  highExact : ∀ x : BitVec upper,
    rankLookup high width x.toNat = rankUpper lower upper weight x

def SplitRank.rank {m n k w : Nat} (table : SplitRank m n k w) (x : BitVec (n + m)) : Nat :=
  rankLookup table.high w (x.extractLsb' m n).toNat +
    rankLookup table.low w (x.extractLsb' 0 m).toNat

theorem SplitRank.rank_eq {m n k w : Nat} (table : SplitRank m n k w) (x : BitVec (n + m))
    (weight : x.cpop.toNat = k) : table.rank x = rankBits (n + m) k x := by
  generalize eUpper : x.extractLsb' m n = upper
  generalize eLower : x.extractLsb' 0 m = lower
  have eq : upper ++ lower = x := by
    rw [← eUpper, ← eLower]
    exact BitVec.extractLsb'_append_extractLsb'
  have count : k - upper.cpop.toNat = lower.cpop.toNat := by
    have h := congrArg (fun bits : BitVec (n + m) => bits.cpop.toNat) eq
    rw [BitVec.toNat_cpop_append, weight] at h
    omega
  unfold rank
  rw [eUpper, eLower, table.highExact, table.lowExact, ← eq, rankBits_append_upper, count]

def checkRankTable {bits : Nat} (table width start count : Nat) (rank : BitVec bits → Nat) : Bool :=
  (List.range count).all fun offset =>
    let v := start + offset
    rankLookup table width v == rank (BitVec.ofNat bits v)

theorem checkRankTable_sound {bits : Nat} (table width start count : Nat) (rank : BitVec bits → Nat)
    (checked : checkRankTable table width start count rank = true)
    (v : BitVec bits) (lo : start ≤ v.toNat) (hi : v.toNat < start + count) :
    rankLookup table width v.toNat = rank v := by
  let offset := v.toNat - start
  have lt : offset < count := by dsimp [offset]; omega
  have h := beq_iff_eq.mp (List.all_eq_true.mp checked offset (List.mem_range.mpr lt))
  have eq : start + offset = v.toNat := by dsimp [offset]; omega
  rwa [eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

theorem checkRankChunks_sound {bits : Nat} (table width stride chunks : Nat)
    (rank : BitVec bits → Nat) (positive : 0 < stride) (enough : 2 ^ bits ≤ stride * chunks)
    (checked : ∀ i : Fin chunks, checkRankTable table width (stride * i.val) stride rank = true)
    (x : BitVec bits) : rankLookup table width x.toNat = rank x := by
  let i := x.toNat / stride
  have hi : i < chunks := (Nat.div_lt_iff_lt_mul positive).2 (by
    rw [Nat.mul_comm]
    exact x.isLt.trans_le enough)
  have lower : stride * i ≤ x.toNat := Nat.mul_div_le _ _
  have upper : x.toNat < stride * i + stride := by
    have hmod := Nat.mod_lt x.toNat positive
    have hdiv := Nat.div_add_mod x.toNat stride
    dsimp [i]
    omega
  exact checkRankTable_sound _ _ _ _ _ (checked ⟨i, hi⟩) x lower upper

end Rubik.Cube.Slotnet59
