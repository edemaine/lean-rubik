module

public import Rubik.FlatJointSolver
public import Rubik.FlatTernaryPackRAM
public import Rubik.FlatTernaryRowFlagsRAM
import Mathlib.Tactic

/-! The fixed table is indexed by the padded orbit block, its strip parity,
and the row, pass, and side of the output bit. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.Lookup

open Cslib.WordRAM
open Conjugated (parity)
open Rubik.Flat.Ternary
open RowFlagsRAM (encodeOrbit decodeOrbit)

def requestKey {B : ℕ} (q : Request B) : ℕ :=
  PackRAM.pack (fun i => if h : i < B then encodeOrbit (q ⟨i, h⟩).val else 0) 16 B

theorem requestKey_lt {B : ℕ} (q : Request B) : requestKey q < 16 ^ B := by
  apply PackRAM.pack_lt
  intro i hi
  simp [hi, RowFlagsRAM.encodeOrbit_lt]

def requestAt (B key : ℕ) : Request B := fun i =>
  let q := decodeOrbit (key / 16 ^ i.val % 16)
  if h : valid q = true then ⟨q, h⟩ else ⟨solved, rfl⟩

@[simp] theorem requestAt_key {B : ℕ} (q : Request B) : requestAt B (requestKey q) = q := by
  funext i
  have h := PackRAM.digit_at (b := 16) (digit := fun j =>
    if h : j < B then encodeOrbit (q ⟨j, h⟩).val else 0)
    i.isLt (by decide) (fun j hj => by simp [hj, RowFlagsRAM.encodeOrbit_lt])
  change requestKey q / 16 ^ i.val % 16 = _ at h
  rw [dite_eq_left i.isLt] at h
  simp [requestAt, h, (q i).property]

def tableIndex (B : ℕ) (p : Bool) (key row stage side : ℕ) : ℕ :=
  ((p.toNat * 16 ^ B + key) * B + row) * 18 + (2 * stage + side)

def word {t : ℕ} (p : Portfolio t) (n : ℕ) : ℕ :=
  let B := blockRows t
  let a := n / 18 / B
  let phase := (n % 18) / 2
  let side := n % 2
  let pn := decide (a / 16 ^ B = 1)
  let req := requestAt B (a % 16 ^ B)
  if h : n / 18 % B < B then
    let sel := stepAt pn phase
    let sym := if p.route pn req ⟨n / 18 % B, h⟩ ⟨phase, by
          have hn : n % 18 < 18 := Nat.mod_lt _ (by decide)
          omega⟩ then sel.highChoice else sel.lowChoice
    (sym.val.testBit side).toNat
  else 0

theorem word_le {t : ℕ} (p : Portfolio t) (n : ℕ) : word p n ≤ 1 := by
  dsimp only [word]
  split
  · exact Bool.toNat_le _
  · decide

theorem word_at {t : ℕ} (p : Portfolio t) (b : Bool) (q : Request (blockRows t))
    (a : Fin (blockRows t)) (k : JointCover.Pass) (s : Fin 2) :
    word p (tableIndex (blockRows t) b (requestKey q) a.val k.val s.val) =
      ((if p.route b q a k then (stepAt b k.val).highChoice else
        (stepAt b k.val).lowChoice).val.testBit s.val).toNat := by
  let B := blockRows t
  let index := tableIndex B b (requestKey q) a.val k.val s.val
  let key := b.toNat * 16 ^ B + requestKey q
  have hs : 2 * k.val + s.val < 18 := by have := k.isLt; have := s.isLt; omega
  have hr : index / 18 = key * B + a.val := by
    unfold index tableIndex
    rw [Nat.mul_comm _ 18, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hs, add_zero]
  have hn : index % 18 = 2 * k.val + s.val := by
    unfold index tableIndex
    rw [Nat.mul_comm _ 18, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have hdiv : index / 18 / B = key := by
    rw [hr, Nat.mul_comm _ B, Nat.mul_add_div (Nat.zero_lt_of_lt a.isLt),
      Nat.div_eq_of_lt a.isLt, add_zero]
  have hrow : index / 18 % B = a.val := by
    rw [hr, Nat.mul_comm _ B, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hkey : key % 16 ^ B = requestKey q := by
    unfold key
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (requestKey_lt _)]
  have hp : decide (key / 16 ^ B = 1) = b := by
    unfold key
    rw [Nat.mul_comm _ (16 ^ B), Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt (requestKey_lt _), add_zero]
    cases b <;> rfl
  have hk : index % 18 / 2 = k.val := by rw [hn]; omega
  have hc : index % 2 = s.val := by
    calc
      _ = index % 18 % 2 := by omega
      _ = _ := by rw [hn]; omega
  change word p index = _
  simp [word, hdiv, hrow, hkey, hp, hk, hc, a.isLt, B]

def tableEnd (t : ℕ) : ℕ := 2 * 16 ^ blockRows t * blockRows t * 18

def Padded {m : ℕ} (t src : ℕ) (q : Input m) (mem : ℕ → ℕ) : Prop :=
  ∀ i < m + blockRows t, ∀ j : Fin m,
    mem (src + i * m + j.val) = if h : i < m then encodeOrbit (q ⟨i, h⟩ j).val else 0

theorem padded_digit {m t src : ℕ} {q : Input m} {mem : ℕ → ℕ}
    (hp : Padded t src q mem) (i : Fin m) (j : Fin m) (a : ℕ) (ha : a < blockRows t) :
    mem ((src + (i.val / blockRows t * blockRows t) * m + j.val) + a * m) =
      encodeOrbit ((blockInput (B := blockRows t) q (i.val / blockRows t) j ⟨a, ha⟩).val) := by
  have hr : i.val / blockRows t * blockRows t ≤ i.val := Nat.div_mul_le_self _ _
  rw [show (src + (i.val / blockRows t * blockRows t) * m + j.val) + a * m =
      src + (i.val / blockRows t * blockRows t + a) * m + j.val by ring]
  rw [hp _ (by have := i.isLt; omega)]
  by_cases hm : i.val / blockRows t * blockRows t + a < m
  · simp [blockInput, hm]
  · simp [blockInput, hm]
    rfl

theorem padded_pack {m t src : ℕ} {q : Input m} {mem : ℕ → ℕ}
    (hp : Padded t src q mem) (i j : Fin m) :
    PackRAM.pack (fun a => mem (src + (i.val / blockRows t * blockRows t) * m + j.val + a * m))
      16 (blockRows t) =
      requestKey (blockInput (B := blockRows t) q (i.val / blockRows t) j) := by
  have agree (n : ℕ) (hn : n ≤ blockRows t) :
      PackRAM.pack (fun a => mem (src + (i.val / blockRows t * blockRows t) * m + j.val + a * m)) 16 n =
      PackRAM.pack (fun a => if ha : a < blockRows t then
        encodeOrbit ((blockInput q (i.val / blockRows t) j ⟨a, ha⟩ : ValidOrbit).val) else 0) 16 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := padded_digit hp i j n (by omega : n < blockRows t)
      simp only [PackRAM.pack, dite_eq_left (show n < blockRows t by omega)]
      rw [ih (Nat.le_of_succ_le hn), h]
  exact agree _ le_rfl

end Rubik.Flat.JointRouting.Lookup
