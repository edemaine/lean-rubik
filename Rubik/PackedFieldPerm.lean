module

public import Rubik.PackedDigits
public import Rubik.NetworkBitmap
import Mathlib.Tactic

/-! Permute packed fields by renaming the wires of their subset indices. -/

@[expose] public section

namespace Rubik.PackedDigits

open Network

def appendLow {n w : Nat} (x : BitVec n) (lo : BitVec w) : BitVec (w + n) :=
  (x ++ lo).cast (Nat.add_comm n w)

theorem appendLow_toNat {n w : Nat} (x : BitVec n) (lo : BitVec w) :
    (appendLow x lo).toNat = 2 ^ w * x.toNat + lo.toNat := by
  rw [appendLow, BitVec.toNat_cast, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq, Nat.mul_comm x.toNat]

private theorem natAdd_swap {n : Nat} (w : Nat) (a b j : Fin n) :
    Equiv.swap (Fin.natAdd w a) (Fin.natAdd w b) (Fin.natAdd w j) =
      Fin.natAdd w (Equiv.swap a b j) := by
  by_cases ha : j = a
  · subst j
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  by_cases hb : j = b
  · subst j
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne]
  · intro h
    exact ha (Fin.ext (by have := congrArg Fin.val h; simpa using this))
  · intro h
    exact hb (Fin.ext (by have := congrArg Fin.val h; simpa using this))

theorem swap_appendLow {n w : Nat} (x : BitVec n) (lo : BitVec w) (a b : Fin n) :
    swapBits (Fin.natAdd w a) (Fin.natAdd w b) (appendLow x lo) =
      appendLow (swapBits a b x) lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let wire : Fin (w + n) := ⟨i, hi⟩
  change (swapBits (Fin.natAdd w a) (Fin.natAdd w b) (appendLow x lo)).getLsbD wire.val =
    (appendLow (swapBits a b x) lo).getLsbD wire.val
  rw [getLsbD_swapBits]
  by_cases hlow : i < w
  · have ha : wire ≠ Fin.natAdd w a := by
      intro h
      have he := congrArg Fin.val h
      change i = w + a.val at he
      omega
    have hb : wire ≠ Fin.natAdd w b := by
      intro h
      have he := congrArg Fin.val h
      change i = w + b.val at he
      omega
    simp only [Equiv.swap_apply_of_ne_of_ne ha hb, appendLow, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, wire, hlow, ite_true]
  · let j : Fin n := ⟨i - w, by omega⟩
    have hwire : wire = Fin.natAdd w j := Fin.ext (by change i = w + (i - w); omega)
    rw [hwire, natAdd_swap]
    simp only [appendLow, BitVec.getLsbD_cast, BitVec.getLsbD_append, Fin.val_natAdd,
      Nat.not_lt.mpr (Nat.le_add_right w _), ↓reduceIte, Nat.add_sub_cancel_left]
    rw [getLsbD_swapBits]

def liftFieldSwaps {n : Nat} (w : Nat) (s : List (Fin n × Fin n)) :
    List (Fin (w + n) × Fin (w + n)) :=
  s.map fun (a, b) => (Fin.natAdd w a, Fin.natAdd w b)

theorem eval_liftFieldSwaps {n w : Nat} (s : List (Fin n × Fin n)) (x : BitVec n) (lo : BitVec w) :
    Rubik.eval bitSwap (liftFieldSwaps w s) (appendLow x lo) =
      appendLow (Rubik.eval bitSwap s x) lo := by
  induction s generalizing x with
  | nil => rfl
  | cons t s ih =>
    obtain ⟨a, b⟩ := t
    simp only [liftFieldSwaps, List.map_cons, Rubik.eval_cons, Equiv.Perm.mul_apply]
    change Rubik.eval bitSwap (liftFieldSwaps w s)
      (swapBits (Fin.natAdd w a) (Fin.natAdd w b) (appendLow x lo)) = _
    rw [swap_appendLow, ih]
    rfl

/-- Evaluate a packed natural before using it in several bit operations. -/
def forceNat {A : Type} (n : Nat) (k : Nat → A) : A :=
  match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem forceNat_eq {A : Type} (n : Nat) (k : Nat → A) : forceNat n k = k n := by
  cases n <;> rfl

def preimageSteps {n : Nat} : List (Fin n × Fin n) → Nat → Nat
  | [], data => data
  | (a, b) :: rest, data => forceNat (preimageSteps rest data) (swapInputBitmap a b)

private theorem preimageSteps_eq {n : Nat} (s : List (Fin n × Fin n)) (data : Nat) :
    preimageSteps s data = stagePreimageBitmap s data := by
  induction s with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨a, b⟩ := t
    simp only [preimageSteps, forceNat_eq, ih, stagePreimageBitmap, List.foldr_cons]

def preimageFields {n : Nat} (indexBits : Nat) (s : List (Fin n × Fin n)) (data : Nat) : Nat :=
  preimageSteps (liftFieldSwaps indexBits s) data

theorem digit_preimageFields {n : Nat} (w : Nat) (s : List (Fin n × Fin n)) (data : Nat)
    (x : BitVec n) :
    digit (2 ^ w) x.toNat (preimageFields w s data) =
      digit (2 ^ w) (Rubik.eval bitSwap s x).toNat data := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 2 ^ w
  · let low := BitVec.ofNat w j
    have hl : low.toNat = j := Nat.mod_eq_of_lt hj
    simp only [digit_testBit _ _ _ _ hj]
    rw [show 2 ^ w * x.toNat + j = (appendLow x low).toNat by rw [appendLow_toNat, hl]]
    rw [preimageFields, preimageSteps_eq, stagePreimageBitmap_testBit, eval_liftFieldSwaps, appendLow_toNat, hl]
  · simp only [digit, Nat.testBit_mod_two_pow, hj, decide_false, Bool.false_and]

end Rubik.PackedDigits
