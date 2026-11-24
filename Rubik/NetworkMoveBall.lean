module

public import Rubik.NetworkBitmap
import Mathlib.Tactic

/-! Bounded move paths checked by bitmaps of input states. -/

@[expose] public section

namespace Rubik.Network

def bitmapStepUnion {n : Nat} (moves : List (List (Fin n × Fin n))) (data : Nat) : Nat :=
  moves.foldl (fun acc move => acc ||| stagePreimageBitmap move data) data

private theorem testBit_foldl_or {α : Type*} (items : List α) (data : α → Nat)
    (initial index : Nat) :
    ((items.foldl (fun acc item => acc ||| data item) initial).testBit index = true) ↔
      initial.testBit index = true ∨ ∃ item ∈ items, (data item).testBit index = true := by
  induction items generalizing initial with
  | nil => simp
  | cons item rest ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    aesop

theorem bitmapStepUnion_testBit {n : Nat} (moves : List (List (Fin n × Fin n)))
    (data : Nat) (x : BitVec n) :
    (bitmapStepUnion moves data).testBit x.toNat = true ↔
      data.testBit x.toNat = true ∨
        ∃ move ∈ moves, data.testBit ((eval bitSwap move) x).toNat = true := by
  simp only [bitmapStepUnion, testBit_foldl_or, stagePreimageBitmap_testBit]

theorem bitmapStepUnion_closed {n : Nat} (moves : List (List (Fin n × Fin n)))
    {data : Nat} (h : bitmapStepUnion moves data = data) {move : List (Fin n × Fin n)}
    (hm : move ∈ moves) {x : BitVec n}
    (hx : data.testBit ((eval bitSwap move) x).toNat = true) : data.testBit x.toNat = true := by
  rw [← h]
  exact (bitmapStepUnion_testBit moves data x).mpr (Or.inr ⟨move, hm, hx⟩)

/-- Inputs sent to the target by at most `distance` moves from a fixed alphabet. -/
def moveBallBitmap {n : Nat} (moves : List (List (Fin n × Fin n))) (target : BitVec n) : Nat → Nat
  | 0 => 1 <<< target.toNat
  | distance + 1 => bitmapStepUnion moves (moveBallBitmap moves target distance)

theorem moveBallBitmap_testBit {n : Nat} (moves : List (List (Fin n × Fin n)))
    (target : BitVec n) (distance : Nat) (x : BitVec n) :
    (moveBallBitmap moves target distance).testBit x.toNat = true ↔
      ∃ path : List (List (Fin n × Fin n)), (∀ move ∈ path, move ∈ moves) ∧
        path.length ≤ distance ∧ (eval (eval bitSwap) path) x = target := by
  induction distance generalizing x with
  | zero =>
    simp only [moveBallBitmap, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
      decide_eq_true_eq, Nat.le_zero_eq, List.length_eq_zero_iff]
    constructor
    · intro h
      exact ⟨[], by simp, rfl, BitVec.eq_of_toNat_eq h.symm⟩
    · rintro ⟨_, _, rfl, h⟩
      exact congrArg BitVec.toNat h.symm
  | succ distance ih =>
    rw [moveBallBitmap, bitmapStepUnion_testBit, ih]
    constructor
    · rintro (⟨path, hpath, hlen, heval⟩ | ⟨move, hm, h⟩)
      · exact ⟨path, hpath, Nat.le_succ_of_le hlen, heval⟩
      · obtain ⟨path, hpath, hlen, heval⟩ := (ih _).mp h
        exact ⟨move :: path, fun t ht => (List.mem_cons.mp ht).elim (fun ht' => ht' ▸ hm) (hpath t),
          Nat.succ_le_succ hlen, by simpa only [eval_cons, Equiv.Perm.mul_apply] using heval⟩
    · rintro ⟨path, hpath, hlen, heval⟩
      cases path with
      | nil => exact Or.inl ⟨[], hpath, Nat.zero_le _, heval⟩
      | cons move path =>
        refine Or.inr ⟨move, hpath move (List.mem_cons_self), (ih _).mpr ?_⟩
        exact ⟨path, fun s hs => hpath s (List.mem_cons_of_mem _ hs), Nat.le_of_succ_le_succ hlen,
          by simpa only [eval_cons, Equiv.Perm.mul_apply] using heval⟩

end Rubik.Network
