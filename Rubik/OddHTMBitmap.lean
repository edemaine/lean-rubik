module

public import Rubik.OddHTMRank
public import Rubik.OddHTMSearch
import Init.Data.ByteArray.Lemmas
import Init.Data.Nat.Fold
import Mathlib.Tactic

/-! Packed byte-level marks for certified hits in a diameter-search coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace CosetBitmap

def marked (bytes : ByteArray) (i : ℕ) : Bool :=
  bytes[i / 8]!.toNat.testBit (i % 8)

def insert (bytes : ByteArray) (i : ℕ) : ByteArray :=
  if i / 8 < bytes.size then
    bytes.set! (i / 8) (bytes[i / 8]! ||| UInt8.ofNat (2 ^ (i % 8)))
  else bytes

theorem marked_insert (bytes : ByteArray) (i j : ℕ) :
    marked (insert bytes i) j = (marked bytes j || decide (i = j ∧ i / 8 < bytes.size)) := by
  by_cases hi : i / 8 < bytes.size
  · by_cases he : i / 8 = j / 8
    · have hpow : 2 ^ (i % 8) < UInt8.size := by
        change 2 ^ (i % 8) < 2 ^ 8
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.mod_lt _ (by decide))
      have hj : j / 8 < bytes.size := he ▸ hi
      have hcongr : i % 8 = j % 8 ↔ i = j := by omega
      unfold insert marked
      rw [ite_eq_left hi, ByteArray.getElem!_set! _ _ _ _ hi, ite_eq_left he, UInt8.toNat_or]
      simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hpow, Nat.testBit_or, Nat.testBit_two_pow,
        hcongr, he, hj, and_true]
    · have hne : i ≠ j := by intro h; exact he (congrArg (· / 8) h)
      simp only [insert, hi, ite_true, marked,
        ByteArray.getElem!_set!_ne _ _ _ _ he, hne, false_and, decide_false, Bool.or_false]
  · simp only [insert, hi, ite_false, and_false, decide_false, Bool.or_false]

def empty (count : ℕ) : ByteArray :=
  ⟨Array.replicate ((count + 7) / 8) 0⟩

theorem marked_empty (count i : ℕ) : marked (empty count) i = false := by
  by_cases h : i / 8 < (empty count).size
  · rw [marked, getElem!_pos (empty count) (i / 8) h, ByteArray.getElem_eq_getElem_data]
    have ha : i / 8 < (Array.replicate ((count + 7) / 8) (0 : UInt8)).size := h
    change ((Array.replicate ((count + 7) / 8) (0 : UInt8))[i / 8]'ha).toNat.testBit (i % 8) = false
    rw [Array.getElem_replicate]
    exact Nat.zero_testBit _
  · rw [marked, getElem!_neg (empty count) (i / 8) h]
    exact Nat.zero_testBit _

def insertHit (chain : StabilizerChain) (bytes : ByteArray) (p : PositionPerm) : ByteArray :=
  match chain.rank p with
  | none => bytes
  | some i => insert bytes i

/-- Every mark read from the bitmap must have a bounded solution witness. -/
def Sound (chain : StabilizerChain) (p : PositionPerm) (k : ℕ) (bytes : ByteArray) : Prop :=
  ∀ i, marked bytes i = true → ∃ h, chain.rank h = some i ∧ CosetHit p k h

theorem empty_sound (chain : StabilizerChain) (p : PositionPerm) (k : ℕ) :
    Sound chain p k (empty chain.order) := by
  intro i hi
  rw [marked_empty] at hi
  contradiction

theorem sound_insert {chain : StabilizerChain} {p h : PositionPerm} {k : ℕ} {bytes : ByteArray}
    (hb : Sound chain p k bytes) (hh : CosetHit p k h) :
    Sound chain p k (insertHit chain bytes h) := by
  intro j hj
  unfold insertHit at hj
  cases he : chain.rank h with
  | none => rw [he] at hj; exact hb j hj
  | some i =>
    rw [he, marked_insert] at hj
    rcases Bool.or_eq_true_iff.mp hj with hprev | hnew
    · exact hb j hprev
    · exact ⟨h, (of_decide_eq_true hnew).1 ▸ he, hh⟩

def markHits (chain : StabilizerChain) (bytes : ByteArray) (hits : List PositionPerm) : ByteArray :=
  hits.foldl (insertHit chain) bytes

theorem sound_markHits {chain : StabilizerChain} {p : PositionPerm} {k : ℕ}
    {bytes : ByteArray} (hb : Sound chain p k bytes) (hits : List PositionPerm)
    (hh : ∀ h ∈ hits, CosetHit p k h) :
    Sound chain p k (markHits chain bytes hits) := by
  induction hits generalizing bytes with
  | nil => exact hb
  | cons h tail ih =>
    exact ih (sound_insert hb (hh h (by simp))) (fun g hg => hh g (List.mem_cons_of_mem _ hg))

def full (bytes : ByteArray) (n : ℕ) : Bool :=
  n.fold (fun i _ ok => ok && marked bytes i) true

theorem full_iff (bytes : ByteArray) (n : ℕ) :
    full bytes n = true ↔ ∀ i < n, marked bytes i = true := by
  induction n with
  | zero => simp [full]
  | succ n ih =>
    unfold full at ih ⊢
    rw [Nat.fold_succ, Bool.and_eq_true_iff, ih]
    constructor
    · intro ⟨hp, hn⟩ i hi
      by_cases he : i = n
      · exact he.symm ▸ hn
      · exact hp i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

theorem full_coset {chain : StabilizerChain} {p : PositionPerm} {k : ℕ} {bytes : ByteArray}
    (hd : chain.separated = true) (hb : Sound chain p k bytes) (hf : full bytes chain.order = true)
    (h : PositionPerm) (hh : h ∈ chain.products) :
    CosetHit p k h := by
  obtain ⟨i, hi⟩ := chain.rank_complete hd h hh
  have hn := (chain.rank_sound h hi).2.1
  obtain ⟨g, hg, hh⟩ := hb i ((full_iff bytes chain.order).mp hf i hn)
  exact chain.rank_eq_imp_eq hg hi ▸ hh

end CosetBitmap
end Rubik.Cube.Odd.HTM
