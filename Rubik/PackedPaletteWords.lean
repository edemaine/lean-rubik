module

public import Rubik.NetworkBitmap
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Rank ternary words with fixed counts of the first and second marked
symbols. A fixed prefix determines a contiguous block, and interchanging
two adjacent symbols permutes such blocks without changing their suffixes. -/

@[expose] public section

namespace Rubik.PackedPaletteWords

/-- A word with `a` first-colored wires and `b` second-colored wires. -/
inductive Word : Nat → Nat → Nat → Type
  | nil : Word 0 0 0
  | other {n a b : Nat} : Word n a b → Word (n + 1) a b
  | first {n a b : Nat} : Word n a b → Word (n + 1) (a + 1) b
  | second {n a b : Nat} : Word n a b → Word (n + 1) a (b + 1)

def firstWidth (n a b : Nat) (width : Nat → Nat → Nat → Nat) : Nat :=
  if a = 0 then 0 else width n (a - 1) b

def secondWidth (n a b : Nat) (width : Nat → Nat → Nat → Nat) : Nat :=
  if b = 0 then 0 else width n a (b - 1)

/-- Number of lanes, including zero-width blocks for infeasible counts. -/
def width (n a b : Nat) : Nat :=
  (n.descFactorial (a + b) / (a + b).factorial) *
    ((a + b).descFactorial a / a.factorial)

theorem width_eq_choose (n a b : Nat) :
    width n a b = n.choose (a + b) * (a + b).choose a := by
  simp only [width, ← Nat.choose_eq_descFactorial_div_factorial]

theorem width_succ (n a b : Nat) :
    width (n + 1) a b = width n a b + firstWidth n a b width + secondWidth n a b width := by
  cases a <;> cases b
  · simp [width_eq_choose, firstWidth, secondWidth]
  · simp [width_eq_choose, firstWidth, secondWidth, Nat.choose_succ_succ', Nat.add_comm]
  · simp [width_eq_choose, firstWidth, secondWidth, Nat.choose_succ_succ', Nat.add_comm]
  · rename_i a b
    let k := a + b + 1
    have h₁ : a + 1 + (b + 1) = k + 1 := by dsimp [k]; omega
    have h₂ : a + (b + 1) = k := by dsimp [k]; omega
    have h₃ : a + 1 + b = k := by dsimp [k]; omega
    simp only [width_eq_choose, firstWidth, secondWidth, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      h₁, h₂, h₃, Nat.choose_succ_succ']
    ring

def Word.rank {n a b : Nat} : Word n a b → Nat
  | .nil => 0
  | .other tail => tail.rank
  | @Word.first m c d tail => width m (c + 1) d + tail.rank
  | @Word.second m c d tail => width m c (d + 1) + firstWidth m c (d + 1) width + tail.rank

theorem Word.rank_lt {n a b : Nat} (word : Word n a b) : word.rank < width n a b := by
  induction word with
  | nil => decide
  | other tail ih =>
    simp only [Word.rank, width_succ]
    omega
  | first tail ih =>
    simp only [Word.rank, width_succ, firstWidth, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    omega
  | second tail ih =>
    simp only [Word.rank, width_succ, secondWidth, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    omega

/-- The packed lane range has no unused indices within its width. -/
theorem exists_rank (n a b : Nat) (i : Nat) (hi : i < width n a b) :
    ∃ word : Word n a b, word.rank = i := by
  induction n generalizing a b i with
  | zero =>
    by_cases h : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      have : i = 0 := by simpa [width_eq_choose, Nat.lt_one_iff] using hi
      exact ⟨.nil, this.symm⟩
    · have hs : 0 < a + b := by omega
      simp [width_eq_choose, Nat.choose_eq_zero_of_lt hs] at hi
  | succ n ih =>
    rw [width_succ] at hi
    by_cases h₀ : i < width n a b
    · obtain ⟨w, hw⟩ := ih a b i h₀
      exact ⟨w.other, hw⟩
    · by_cases h₁ : i < width n a b + firstWidth n a b width
      · cases a with
        | zero => simp [firstWidth, h₀] at h₁
        | succ a =>
          simp only [firstWidth, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h₁
          obtain ⟨w, hw⟩ := ih a b (i - width n (a + 1) b) (by omega)
          exact ⟨w.first, by simp only [Word.rank, hw]; omega⟩
      · cases b with
        | zero => simp [secondWidth, h₁] at hi
        | succ b =>
          simp only [secondWidth, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hi
          obtain ⟨w, hw⟩ := ih a b
            (i - (width n a (b + 1) + firstWidth n a (b + 1) width)) (by omega)
          exact ⟨w.second, by simp only [Word.rank, hw]; omega⟩

theorem Word.rank_injective (n a b : Nat) : Function.Injective (Word.rank (n := n) (a := a) (b := b)) := by
  induction n generalizing a b with
  | zero =>
    intro x y _
    cases x
    cases y
    rfl
  | succ n ih =>
    intro x y eq
    cases x with
    | other x =>
      have hx := x.rank_lt
      cases y with
      | other y => exact congrArg Word.other (ih _ _ eq)
      | first y => simp only [Word.rank] at eq; omega
      | second y => simp only [Word.rank] at eq; omega
    | first x =>
      have hx := x.rank_lt
      cases y with
      | other y =>
        have hy := y.rank_lt
        simp only [Word.rank] at eq
        omega
      | first y =>
        apply congrArg Word.first (ih _ _ ?_)
        simp only [Word.rank] at eq
        omega
      | second y =>
        simp only [Word.rank, firstWidth, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at eq
        omega
    | second x =>
      cases y with
      | other y =>
        have hy := y.rank_lt
        simp only [Word.rank] at eq
        omega
      | first y =>
        have hy := y.rank_lt
        simp only [Word.rank, firstWidth, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at eq
        omega
      | second y =>
        apply congrArg Word.second (ih _ _ ?_)
        simp only [Word.rank] at eq
        omega

/-- Both the source and destination of an adjacent interchange have the
same suffix after the first two symbols. -/
def swapHead {n a b : Nat} : Word n a b → Word n a b
  | .nil => .nil
  | .other (.first w) => .first (.other w)
  | .other (.second w) => .second (.other w)
  | .first (.other w) => .other (.first w)
  | .first (.second w) => .second (.first w)
  | .second (.other w) => .other (.second w)
  | .second (.first w) => .first (.second w)
  | .other (.other w) => .other (.other w)
  | .first (.first w) => .first (.first w)
  | .second (.second w) => .second (.second w)
  | .other .nil => .other .nil
  | .first .nil => .first .nil
  | .second .nil => .second .nil

def swapAdjacent {n a b : Nat} : Nat → Word n a b → Word n a b
  | 0, w => swapHead w
  | k + 1, .other tail => .other (swapAdjacent k tail)
  | k + 1, .first tail => .first (swapAdjacent k tail)
  | k + 1, .second tail => .second (swapAdjacent k tail)
  | _ + 1, .nil => .nil

private theorem swapHead_involutive {n a b : Nat} (word : Word n a b) :
    swapHead (swapHead word) = word := by
  cases word with
  | nil => rfl
  | other w | first w | second w => cases w <;> simp only [swapHead]

theorem swapAdjacent_involutive {n a b : Nat} (k : Nat) (word : Word n a b) :
    swapAdjacent k (swapAdjacent k word) = word := by
  induction word generalizing k with
  | nil => cases k <;> rfl
  | other tail ih | first tail ih | second tail ih =>
    cases k with
    | zero => exact swapHead_involutive _
    | succ k => simp only [swapAdjacent, ih]

open Rubik.Network

/-- Read either physical mask. With `both = true`, both marked colors
set a wire, while the other mask identifies only the first color. -/
def Word.mask (both : Bool) {n a b : Nat} : Word n a b → BitVec n
  | .nil => 0
  | .other tail => BitVec.cons false (tail.mask both)
  | .first tail => BitVec.cons true (tail.mask both)
  | .second tail => BitVec.cons both (tail.mask both)

theorem Word.mask_injective (n a b : Nat) :
    Function.Injective (fun w : Word n a b => (w.mask true, w.mask false)) := by
  induction n generalizing a b with
  | zero =>
    intro x y _
    cases x
    cases y
    rfl
  | succ n ih =>
    intro x y h
    have marked := congrArg (fun p : BitVec (n + 1) × BitVec (n + 1) => p.1.msb) h
    have first := congrArg (fun p : BitVec (n + 1) × BitVec (n + 1) => p.2.msb) h
    have tail := congrArg (fun p : BitVec (n + 1) × BitVec (n + 1) =>
      (p.1.setWidth n, p.2.setWidth n)) h
    cases x <;> cases y <;>
      simp only [Word.mask, BitVec.msb_cons, BitVec.setWidth_cons, Bool.false_eq_true,
        Bool.true_eq_false] at marked first tail
    · exact congrArg Word.other (ih _ _ tail)
    · exact congrArg Word.first (ih _ _ tail)
    · exact congrArg Word.second (ih _ _ tail)

private theorem swapBits_extend {n : Nat} (a b : Fin n) (s : Bool) (x : BitVec n) :
    swapBits (Fin.castSucc a) (Fin.castSucc b) (BitVec.cons s x) =
      BitVec.cons s (swapBits a b x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < n
  · let j : Fin n := ⟨i, h⟩
    change (swapBits _ _ _).getLsbD (Fin.castSucc j).val = _
    rw [getLsbD_swapBits]
    have hj : Equiv.swap (Fin.castSucc a) (Fin.castSucc b) (Fin.castSucc j) =
        Fin.castSucc (Equiv.swap a b j) := by
      by_cases ha : j = a
      · rw [ha, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hb : j = b
        · rw [hb, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne ha hb,
            Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective _ |>.ne ha) (Fin.castSucc_injective _ |>.ne hb)]
    rw [hj]
    simp only [BitVec.getLsbD_cons, Fin.val_castSucc,
      ite_eq_right (Nat.ne_of_lt (Equiv.swap a b j).isLt), ite_eq_right (Nat.ne_of_lt h)]
    exact (getLsbD_swapBits a b j x).symm
  · have he : i = n := by omega
    subst i
    change (swapBits _ _ _).getLsbD (Fin.last n).val = _
    have ha : Fin.last n ≠ Fin.castSucc a := fun h => (Nat.ne_of_gt a.isLt) (congrArg Fin.val h)
    have hb : Fin.last n ≠ Fin.castSucc b := fun h => (Nat.ne_of_gt b.isLt) (congrArg Fin.val h)
    rw [getLsbD_swapBits, Equiv.swap_apply_of_ne_of_ne ha hb]
    simp only [Fin.val_last, BitVec.getLsbD_cons, ite_true]

private theorem swapBits_twoTop {n : Nat} (a b : Bool) (x : BitVec n) :
    swapBits (Fin.last (n + 1)) (Fin.castSucc (Fin.last n))
      (BitVec.cons a (BitVec.cons b x)) = BitVec.cons b (BitVec.cons a x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases ha : i = n + 1
  · subst i
    change (swapBits _ _ _).getLsbD (Fin.last (n + 1)).val = _
    rw [getLsbD_swapBits, Equiv.swap_apply_left]
    simp only [Fin.val_last, Fin.val_castSucc, BitVec.getLsbD_cons,
      show n ≠ n + 1 by omega, ite_false, ite_true]
  · by_cases hb : i = n
    · subst i
      change (swapBits _ _ _).getLsbD (Fin.castSucc (Fin.last n)).val = _
      rw [getLsbD_swapBits, Equiv.swap_apply_right]
      simp only [Fin.val_last, BitVec.getLsbD_cons, ha, ite_false, ite_true]
    · let j : Fin (n + 2) := ⟨i, hi⟩
      change (swapBits _ _ _).getLsbD j.val = _
      rw [getLsbD_swapBits, Equiv.swap_apply_of_ne_of_ne
        (fun h => ha (congrArg Fin.val h)) (fun h => hb (congrArg Fin.val h))]
      simp [BitVec.getLsbD_cons, j, ha, hb]

/-- The packed adjacent operation interchanges the same two physical wires
in both masks. Position zero refers to the two most significant wires. -/
theorem swapAdjacent_mask {n a b : Nat} (word : Word n a b) (both : Bool)
    (k : Nat) (hk : k + 1 < n) :
    (swapAdjacent k word).mask both =
      swapBits ⟨n - 1 - k, by omega⟩ ⟨n - 2 - k, by omega⟩ (word.mask both) := by
  induction word generalizing k with
  | nil => omega
  | other tail ih | first tail ih | second tail ih =>
    cases k with
    | zero =>
      cases tail with
      | nil => omega
      | other w | first w | second w =>
        simp only [swapAdjacent, swapHead, Word.mask]
        exact (swapBits_twoTop _ _ _).symm
    | succ k =>
      have h := ih k (by omega)
      simp only [swapAdjacent, Word.mask, h]
      rw [← swapBits_extend]
      congr 1 <;> apply Fin.ext <;> simp only [Fin.val_castSucc] <;> omega

def lowerBits (count data : Nat) : Nat := data &&& ((1 <<< count) - 1)

theorem lowerBits_eq_mod (count data : Nat) : lowerBits count data = data % 2 ^ count := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lowerBits, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  exact Bool.and_comm _ _

/-- Extract one of the three contiguous blocks for the leading symbol. -/
def block (n a b : Nat) (data : Nat) : Fin 3 → Nat
  | 0 => lowerBits (width n a b) data
  | 1 => lowerBits (firstWidth n a b width) (data >>> width n a b)
  | _ => lowerBits (secondWidth n a b width) (data >>> (width n a b + firstWidth n a b width))

/-- Assemble the three leading-symbol blocks in physical rank order. -/
def join (n a b : Nat) (data : Fin 3 → Nat) : Nat :=
  appendBitmap (width n a b + firstWidth n a b width)
    (appendBitmap (width n a b) (data 0) (data 1)) (data 2)

def childCounts (a b : Nat) (symbol : Fin 3) : Nat × Nat :=
  (a - (if symbol = 1 then 1 else 0), b - (if symbol = 2 then 1 else 0))

/-- Evaluate a branch only when its leading symbol has positive count. -/
def child (f : Nat → Nat → Nat) (a b : Nat) (symbol : Fin 3) : Nat :=
  if (symbol = 1 ∧ a = 0) ∨ (symbol = 2 ∧ b = 0) then 0
  else f (childCounts a b symbol).1 (childCounts a b symbol).2

def swapLeadingBlocks (n a b : Nat) (data : Nat) : Nat :=
  join (n + 1) a b fun p => child (fun a' b' =>
    join n a' b' fun q => child (fun _ _ =>
      let c := childCounts a b q
      block n c.1 c.2 (block (n + 1) a b data q) p) a' b' q) a b p

/-- Apply an adjacent interchange to every lane of a packed bitmap. -/
def swapBitmap : Nat → Nat → Nat → Nat → Nat → Nat
  | n + 2, a, b, 0, data => swapLeadingBlocks n a b data
  | n + 1, a, b, k + 1, data =>
    if data = 0 then 0 else
      join n a b fun p => child (fun a' b' => swapBitmap n a' b' k (block n a b data p)) a b p
  | _, _, _, _, data => data

private theorem join_other {n a b : Nat} (f : Fin 3 → Nat) (w : Word n a b) :
    (join n a b f).testBit (Word.other w).rank = (f 0).testBit w.rank := by
  simp only [Word.rank, join]
  exact (appendBitmap_testBit_low _ _ _ _ (by have h := w.rank_lt; omega)).trans
    (appendBitmap_testBit_low _ _ _ _ w.rank_lt)

private theorem join_first {n a b : Nat} (f : Fin 3 → Nat) (w : Word n a b) :
    (join n (a + 1) b f).testBit (Word.first w).rank = (f 1).testBit w.rank := by
  have h := w.rank_lt
  simp only [join, Word.rank, firstWidth, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  rw [appendBitmap_testBit_low _ _ _ _ (by omega),
    appendBitmap_testBit_high _ _ _ _ (by omega), Nat.add_sub_cancel_left]

private theorem join_second {n a b : Nat} (f : Fin 3 → Nat) (w : Word n a b) :
    (join n a (b + 1) f).testBit (Word.second w).rank = (f 2).testBit w.rank := by
  simp only [join, Word.rank]
  rw [appendBitmap_testBit_high _ _ _ _ (by omega), Nat.add_sub_cancel_left]

private theorem block_other {n a b : Nat} (data : Nat) (w : Word n a b) :
    (block n a b data 0).testBit w.rank = data.testBit (Word.other w).rank := by
  simp only [block, lowerBits_eq_mod, Word.rank,
    Nat.testBit_mod_two_pow, decide_eq_true w.rank_lt, Bool.true_and]

private theorem block_first {n a b : Nat} (data : Nat) (w : Word n a b) :
    (block n (a + 1) b data 1).testBit w.rank = data.testBit (Word.first w).rank := by
  simp only [block, lowerBits_eq_mod, Word.rank, firstWidth, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
    Nat.testBit_mod_two_pow, decide_eq_true w.rank_lt, Bool.true_and, Nat.testBit_shiftRight]

private theorem block_second {n a b : Nat} (data : Nat) (w : Word n a b) :
    (block n a (b + 1) data 2).testBit w.rank = data.testBit (Word.second w).rank := by
  simp only [block, lowerBits_eq_mod, Word.rank, secondWidth, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
    Nat.testBit_mod_two_pow, decide_eq_true w.rank_lt, Bool.true_and, Nat.testBit_shiftRight]

private theorem swapLeadingBlocks_testBit {n a b : Nat} (data : Nat) (word : Word (n + 2) a b) :
    (swapLeadingBlocks n a b data).testBit word.rank = data.testBit (swapHead word).rank := by
  cases word with
  | other w | first w | second w =>
    cases w <;>
      simp only [swapLeadingBlocks, join_other, join_first, join_second, child, childCounts,
        Fin.isValue, Fin.reduceEq, Nat.succ_ne_zero, Nat.add_sub_cancel, Nat.sub_zero,
        false_and, and_false, false_or, or_false, ↓reduceIte,
        block_other, block_first, block_second, swapHead]

theorem swapBitmap_testBit {n a b : Nat} (k data : Nat) (word : Word n a b) :
    (swapBitmap n a b k data).testBit word.rank = data.testBit (swapAdjacent k word).rank := by
  induction word generalizing k data with
  | nil => cases k <;> rfl
  | other w ih | first w ih | second w ih =>
    cases k with
    | zero =>
      match w with
      | .nil => rfl
      | .other _ | .first _ | .second _ => exact swapLeadingBlocks_testBit _ _
    | succ k =>
      by_cases hd : data = 0
      · simp [swapBitmap, hd]
      · simp only [swapBitmap, ite_eq_right hd, swapAdjacent, join_other, join_first, join_second,
          child, childCounts, Fin.isValue, Fin.reduceEq, Nat.succ_ne_zero, Nat.add_sub_cancel,
          Nat.sub_zero, false_and, and_false, false_or, or_false, ↓reduceIte, ih,
          block_other, block_first, block_second]

/-- Replicate a coarse-mask bitmap in the packed ternary coordinates.
The two marked-symbol branches read the same upper half of the bitmap. -/
def expandCoarseBitmap : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, data => lowerBits 1 data
  | n + 1, a, b, data =>
    join n a b fun p => child
      (fun a' b' => expandCoarseBitmap n a' b'
        (if p = 0 then lowerBits (2 ^ n) data else data >>> (2 ^ n))) a b p

theorem expandCoarseBitmap_testBit {n a b : Nat} (data : Nat) (word : Word n a b) :
    (expandCoarseBitmap n a b data).testBit word.rank =
      data.testBit (word.mask true).toNat := by
  induction word generalizing data with
  | nil => simp [expandCoarseBitmap, lowerBits_eq_mod, Word.rank, Word.mask]
  | other word ih =>
    simp only [expandCoarseBitmap, join_other, child, childCounts, Fin.reduceEq, Fin.isValue,
      false_and, false_or, ↓reduceIte, Nat.sub_zero, ih, lowerBits_eq_mod,
      Nat.testBit_mod_two_pow, decide_eq_true (word.mask true).isLt, Bool.true_and,
      Word.mask, BitVec.toNat_cons', Bool.toNat_false, Nat.zero_shiftLeft, Nat.zero_add]
  | first word ih =>
    simp only [expandCoarseBitmap, join_first, child, childCounts, Fin.reduceEq, Fin.isValue,
      Nat.succ_ne_zero, and_false, false_and, false_or, ↓reduceIte, Nat.add_sub_cancel,
      Nat.sub_zero, ih, Nat.testBit_shiftRight, Word.mask, BitVec.toNat_cons', Bool.toNat_true,
      Nat.shiftLeft_eq, Nat.one_mul]
  | second word ih =>
    simp only [expandCoarseBitmap, join_second, child, childCounts, Fin.reduceEq, Fin.isValue,
      Nat.succ_ne_zero, and_false, false_and, or_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.sub_zero, ih, Nat.testBit_shiftRight, Word.mask, BitVec.toNat_cons', Bool.toNat_true,
      Nat.shiftLeft_eq, Nat.one_mul]

end Rubik.PackedPaletteWords
