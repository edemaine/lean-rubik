module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

/-! Colexicographic ordinals for the fixed-popcount masks used to address
the rows and columns of the routing bitmap. -/

@[expose] public section

namespace Rubik.PackedChoose

/-- A bit string indexed by its width and population count. The constructors
append a new most significant bit. -/
inductive Mask : Nat → Nat → Type
  | zero : Mask 0 0
  | skip {n k : Nat} : Mask n k → Mask (n + 1) k
  | take {n k : Nat} : Mask n k → Mask (n + 1) (k + 1)

def Mask.bits {n k : Nat} : Mask n k → Nat
  | .zero => 0
  | .skip mask => mask.bits
  | @Mask.take n _ mask => 2 ^ n + mask.bits

def Mask.rank {n k : Nat} : Mask n k → Nat
  | .zero => 0
  | .skip mask => mask.rank
  | @Mask.take n k mask => n.choose (k + 1) + mask.rank

theorem Mask.bits_lt {n k : Nat} (mask : Mask n k) : mask.bits < 2 ^ n := by
  induction mask with
  | zero => exact Nat.zero_lt_one
  | skip mask ih =>
    simp only [Mask.bits, pow_succ]
    omega
  | take mask ih =>
    simp only [Mask.bits, pow_succ]
    omega

theorem Mask.rank_lt {n k : Nat} (mask : Mask n k) : mask.rank < n.choose k := by
  induction mask with
  | zero => decide
  | @skip n k mask ih =>
    exact ih.trans_le (Nat.choose_le_choose k (Nat.le_succ n))
  | @take n k mask ih =>
    simp only [Mask.rank, Nat.choose_succ_succ']
    omega

def Mask.ordinal {n k : Nat} (mask : Mask n k) : Fin (n.choose k) :=
  ⟨mask.rank, mask.rank_lt⟩

/-- Unrank by splitting the interval at the masks whose high bit is off. -/
def unrank : (n k : Nat) → Fin (n.choose k) → Mask n k
  | 0, 0, _ => .zero
  | 0, k + 1, i => Fin.elim0 i
  | n + 1, 0, _ => .skip (unrank n 0 ⟨0, by simp⟩)
  | n + 1, k + 1, i =>
    if h : i.val < n.choose (k + 1) then
      .skip (unrank n (k + 1) ⟨i.val, h⟩)
    else
      .take (unrank n k ⟨i.val - n.choose (k + 1), by
        have hi := i.isLt
        have hpas := Nat.choose_succ_succ' n k
        omega⟩)

private theorem zero_rank (n : Nat) (mask : Mask n 0) : mask.rank = 0 := by
  have h := mask.rank_lt
  rw [Nat.choose_zero_right] at h
  omega

theorem unrank_rank : ∀ {n k : Nat} (mask : Mask n k), unrank n k mask.ordinal = mask := by
  intro n k mask
  induction mask with
  | zero => rfl
  | @skip n k mask ih =>
    cases k with
    | zero =>
      rw [unrank]
      have he : (⟨0, by simp⟩ : Fin (n.choose 0)) = mask.ordinal :=
        Fin.ext (zero_rank n mask).symm
      rw [he, ih]
    | succ k =>
      have h : (Mask.ordinal (.skip mask)).val < n.choose (k + 1) := mask.rank_lt
      simp only [unrank, dite_eq_left h]
      exact congrArg Mask.skip ih
  | @take n k mask ih =>
    have h : ¬ (Mask.ordinal (.take mask)).val < n.choose (k + 1) := by
      change ¬ n.choose (k + 1) + mask.rank < n.choose (k + 1)
      omega
    simp only [unrank, dite_eq_right h]
    apply congrArg Mask.take
    trans unrank n k mask.ordinal
    · apply congrArg (unrank n k)
      apply Fin.ext
      change n.choose (k + 1) + mask.rank - n.choose (k + 1) = mask.rank
      omega
    · exact ih

theorem rank_unrank : ∀ {n k : Nat} (i : Fin (n.choose k)), (unrank n k i).ordinal = i := by
  intro n
  induction n with
  | zero =>
    intro k i
    cases k with
    | zero =>
      have hi := i.isLt
      have ho := (unrank _ _ i).rank_lt
      apply Fin.ext
      simp only [Nat.choose_zero_right] at hi ho
      change (unrank _ 0 i).rank = i.val
      omega
    | succ k => exact Fin.elim0 i
  | succ n ih =>
    intro k i
    cases k with
    | zero =>
      have hi := i.isLt
      have ho := (unrank _ _ i).rank_lt
      apply Fin.ext
      simp only [Nat.choose_zero_right] at hi ho
      change (unrank _ 0 i).rank = i.val
      omega
    | succ k =>
      unfold unrank
      split
      · rename_i h
        have he := congrArg (fun j : Fin (n.choose (k + 1)) => j.val)
          (ih (k := k + 1) ⟨i.val, h⟩)
        exact Fin.ext he
      · rename_i h
        have he := congrArg Fin.val (ih (k := k) ⟨i.val - n.choose (k + 1), by
          have hi := i.isLt
          have hpas := Nat.choose_succ_succ' n k
          omega⟩)
        apply Fin.ext
        change n.choose (k + 1) + (unrank n k _).rank = i.val
        change (unrank n k _).rank = i.val - n.choose (k + 1) at he
        omega

def maskEquiv (n k : Nat) : Mask n k ≃ Fin (n.choose k) where
  toFun := Mask.ordinal
  invFun := unrank n k
  left_inv := unrank_rank
  right_inv := rank_unrank

/-- Realize a fixed-weight mask as a bit vector. -/
def Mask.asBitVec {n k : Nat} : Mask n k → BitVec n
  | .zero => 0
  | .skip mask => BitVec.cons false mask.asBitVec
  | .take mask => BitVec.cons true mask.asBitVec

theorem Mask.asBitVec_cpop {n k : Nat} (mask : Mask n k) :
    mask.asBitVec.cpop.toNat = k := by
  induction mask with
  | zero => decide
  | skip mask ih => simp [Mask.asBitVec, BitVec.toNat_cpop_cons, ih]
  | take mask ih => simp [Mask.asBitVec, BitVec.toNat_cpop_cons, ih, Nat.add_comm]

theorem Mask.asBitVec_toNat {n k : Nat} (mask : Mask n k) :
    mask.asBitVec.toNat = mask.bits := by
  induction mask with
  | zero => rfl
  | skip mask ih => simp [Mask.asBitVec, Mask.bits, ih]
  | take mask ih =>
    rw [Mask.asBitVec, BitVec.toNat_cons', ih, Mask.bits]
    simp [Nat.shiftLeft_eq]

private theorem splitHigh {n : Nat} (x : BitVec (n + 1)) :
    BitVec.cons x.msb (x.setWidth n) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cons]
  by_cases h : i = n
  · subst i
    simp only [ite_true, BitVec.msb_eq_getLsbD_last, Nat.add_sub_cancel]
  · have hil : i < n := by omega
    rw [ite_eq_right h, BitVec.getLsbD_setWidth]
    simp [hil]

/-- Every bit vector of weight k has a corresponding rank witness. -/
theorem Mask.exists_asBitVec {n : Nat} (x : BitVec n) :
    ∃ mask : Mask n x.cpop.toNat, mask.asBitVec = x := by
  induction n with
  | zero =>
    have he : x = 0 := Subsingleton.elim ..
    subst x
    exact ⟨.zero, rfl⟩
  | succ n ih =>
    obtain ⟨tail, htail⟩ := ih (x.setWidth n)
    have hx := splitHigh x
    cases h : x.msb with
    | false =>
      rw [h] at hx
      have hc := (congrArg (fun y : BitVec (n + 1) => y.cpop.toNat) hx).symm
      rw [BitVec.toNat_cpop_cons, Bool.toNat_false, zero_add] at hc
      refine ⟨hc.symm ▸ tail.skip, ?_⟩
      have he (k₁ k₂ : Nat) (he : k₁ = k₂) (m : Mask (n + 1) k₁) :
          (he ▸ m).asBitVec = m.asBitVec := by cases he; rfl
      rw [he, Mask.asBitVec, htail, hx]
    | true =>
      rw [h] at hx
      have hc : x.cpop.toNat = (x.setWidth n).cpop.toNat + 1 := by
        have he := congrArg (fun y : BitVec (n + 1) => y.cpop.toNat) hx
        rw [BitVec.toNat_cpop_cons, Bool.toNat_true, Nat.add_comm] at he
        exact he.symm
      refine ⟨hc.symm ▸ tail.take, ?_⟩
      have he (k₁ k₂ : Nat) (he : k₁ = k₂) (m : Mask (n + 1) k₁) :
          (he ▸ m).asBitVec = m.asBitVec := by cases he; rfl
      rw [he, Mask.asBitVec, htail, hx]

/-- Compute the ordinal of a packed fixed-weight mask by peeling its high bits. -/
def rankBits : (n k : Nat) → BitVec n → Nat
  | 0, _, _ => 0
  | n + 1, k, x =>
    if x.msb then Nat.fast_choose n k + rankBits n (k - 1) (x.setWidth n)
    else rankBits n k (x.setWidth n)

theorem rankBits_asBitVec {n k : Nat} (mask : Mask n k) :
    rankBits n k mask.asBitVec = mask.rank := by
  induction mask with
  | zero => rfl
  | skip mask ih =>
    simp [rankBits, Mask.asBitVec, Mask.rank, BitVec.setWidth_cons, ih]
  | take mask ih =>
    simp [rankBits, Mask.asBitVec, Mask.rank, BitVec.setWidth_cons, ← Nat.choose_eq_fast_choose, ih]

/-- Executable unranking uses the fast binomial formula at every branch. -/
def unrankBits : (n k ordinal : Nat) → BitVec n
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | n + 1, k + 1, ordinal =>
    let border := Nat.fast_choose n (k + 1)
    if ordinal < border then BitVec.cons false (unrankBits n (k + 1) ordinal)
    else BitVec.cons true (unrankBits n k (ordinal - border))

theorem unrankBits_spec {n k : Nat} (i : Fin (n.choose k)) :
    unrankBits n k i.val = (unrank n k i).asBitVec := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => exact Fin.elim0 i
  | succ n ih =>
    cases k with
    | zero =>
      simp only [unrankBits, unrank, Mask.asBitVec, ← ih]
      have hz : unrankBits n 0 0 = 0 := by cases n <;> rfl
      rw [hz]
      apply BitVec.eq_of_toNat_eq
      simp
    | succ k =>
      simp only [unrankBits, unrank, ← Nat.choose_eq_fast_choose]
      split
      · simp only [Mask.asBitVec]
        congr 1
        exact ih (i := ⟨i.val, ‹i.val < n.choose (k + 1)›⟩)
      · simp only [Mask.asBitVec]
        congr 1
        exact ih ⟨i.val - n.choose (k + 1), by
          have hpas := Nat.choose_succ_succ' n k
          have hi := i.isLt
          omega⟩

theorem unrankBits_rankBits {n k : Nat} (x : BitVec n) (hx : x.cpop.toNat = k) :
    unrankBits n k (rankBits n k x) = x := by
  obtain ⟨m, hm⟩ : ∃ m : Mask n k, m.asBitVec = x := by
    rw [← hx]
    exact Mask.exists_asBitVec x
  rw [← hm, rankBits_asBitVec]
  have h := unrankBits_spec m.ordinal
  rwa [unrank_rank] at h

theorem rankBits_lt {n k : Nat} (x : BitVec n) (hx : x.cpop.toNat = k) :
    rankBits n k x < n.choose k := by
  obtain ⟨m, hm⟩ : ∃ m : Mask n k, m.asBitVec = x := by
    rw [← hx]
    exact Mask.exists_asBitVec x
  rw [← hm, rankBits_asBitVec]
  exact m.rank_lt

theorem unrankBits_cpop {n k : Nat} (i : Fin (n.choose k)) :
    (unrankBits n k i.val).cpop.toNat = k := by
  rw [unrankBits_spec, Mask.asBitVec_cpop]

private theorem castMask_bits {n k l : Nat} (h : k = l) (m : Mask n k) :
    (h ▸ m : Mask n l).bits = m.bits := by cases h; rfl
private theorem castMask_rank {n k l : Nat} (h : k = l) (m : Mask n k) :
    (h ▸ m : Mask n l).rank = m.rank := by cases h; rfl

/-- Complementing a fixed-weight mask reverses its colexicographic rank. -/
theorem Mask.exists_complement {n k : Nat} (m : Mask n k) :
    ∃ c : Mask n (n - k), c.bits + m.bits + 1 = 2 ^ n ∧
      c.rank + m.rank + 1 = n.choose k := by
  induction m with
  | zero => exact ⟨.zero, rfl, rfl⟩
  | @skip n k m ih =>
    obtain ⟨c, bits, rank⟩ := ih
    have hk : k ≤ n := by
      by_contra! h
      have bad := m.rank_lt
      rw [Nat.choose_eq_zero_of_lt h] at bad
      exact Nat.not_lt_zero _ bad
    have shift : n - k + 1 = n + 1 - k := by omega
    refine ⟨shift ▸ c.take, ?_, ?_⟩
    · simp only [castMask_bits, Mask.bits, pow_succ]
      omega
    · simp only [castMask_rank, Mask.rank]
      cases k with
      | zero =>
        simp only [Nat.sub_zero, Nat.choose_zero_right,
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_add] at rank ⊢
        exact rank
      | succ k =>
        have eq : n - (k + 1) + 1 = n - k := by omega
        rw [eq, Nat.choose_symm (show k ≤ n by omega), Nat.choose_succ_succ']
        omega
  | @take n k m ih =>
    obtain ⟨c, bits, rank⟩ := ih
    have shift : n - k = (n + 1) - (k + 1) := by omega
    refine ⟨shift ▸ c.skip, ?_, ?_⟩
    · simp only [castMask_bits, Mask.bits, pow_succ]
      omega
    · simp only [castMask_rank, Mask.rank, Nat.choose_succ_succ']
      omega

theorem unrankBits_complement {n k : Nat} (h : n - k = k) (r : Fin (n.choose k)) :
    (unrankBits n k (n.choose k - 1 - r.val)).toNat =
      2 ^ n - 1 - (unrankBits n k r.val).toNat := by
  obtain ⟨c, bits, rank⟩ := (unrank n k r).exists_complement
  let m : Mask n k := h ▸ c
  let j : Fin (n.choose k) := m.ordinal
  have mr : (unrank n k r).rank = r.val := congrArg Fin.val (rank_unrank r)
  have jr : j.val = n.choose k - 1 - r.val := by
    change m.rank = _
    rw [show m.rank = c.rank from castMask_rank h c]
    omega
  rw [← jr, unrankBits_spec j, unrankBits_spec r, unrank_rank m, Mask.asBitVec_toNat,
    Mask.asBitVec_toNat, show m.bits = c.bits from castMask_bits h c]
  omega

end Rubik.PackedChoose
