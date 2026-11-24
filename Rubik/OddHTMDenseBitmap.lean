module

public import Rubik.OddHTMDenseTransitions
public import Rubik.OddHTMBitmap
import Mathlib.Tactic

/-! Phase-two bitmap passes using only precomputed component transitions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

abbrev DenseIndex := Fin 19508428800

def DenseSound (p : PositionPerm) (k : ℕ) (bytes : ByteArray) : Prop :=
  ∀ i : DenseIndex, marked bytes i.val = true →
    ∃ g : preservedPhase, denseRank g = i ∧ CosetHit p k g.val

theorem DenseSound.mono {p : PositionPerm} {j k : ℕ} {bytes : ByteArray}
    (h : DenseSound p j bytes) (hle : j ≤ k) : DenseSound p k bytes := by
  intro i hi
  obtain ⟨g, hg, hhit⟩ := h i hi
  exact ⟨g, hg, hhit.1, solvedBy_mono hhit.2 hle⟩

/-- Allocate the bytes directly, without a temporary boxed array of
the same length. -/
def zeroBytes (size : ℕ) : ByteArray :=
  size.fold (fun _ _ acc => acc.push 0) (ByteArray.emptyWithCapacity size)

theorem zeroBytes_getElem! (size i : ℕ) : (zeroBytes size)[i]! = 0 := by
  have h (n capacity : ℕ) :
      (n.fold (fun _ _ (acc : ByteArray) => acc.push 0) (ByteArray.emptyWithCapacity capacity))[i]! = 0 := by
    induction n with
    | zero =>
      rw [Nat.fold_zero, getElem!_neg (ByteArray.emptyWithCapacity capacity) i (Nat.not_lt_zero _)]
      rfl
    | succ n ih =>
      simp only [Nat.fold_succ, ByteArray.getElem!_push, ih, ite_self]
  exact h size size

theorem denseEmpty_sound (p : PositionPerm) (k : ℕ) :
    DenseSound p k (zeroBytes 2438553600) := by
  intro i hi
  simp only [marked, zeroBytes_getElem!, show (0 : UInt8).toNat = 0 by decide, Nat.zero_testBit] at hi
  contradiction

theorem denseInsert_sound {p : PositionPerm} {k : ℕ} {bytes : ByteArray}
    (h : DenseSound p k bytes) (g : preservedPhase) (hhit : CosetHit p k g.val) :
    DenseSound p k (insert bytes (denseRank g).val) := by
  intro i hi
  rw [marked_insert] at hi
  rcases Bool.or_eq_true_iff.mp hi with hprev | hnew
  · exact h i hprev
  · exact ⟨g, Fin.ext (of_decide_eq_true hnew).1, hhit⟩

def densePrepassAt (tables : List (Turn × DenseTransition)) (source : ByteArray)
    (i : DenseIndex) (dest : ByteArray) : ByteArray :=
  if marked source i.val then
    tables.foldl (fun acc entry => insert acc (entry.2.moveIndex i).val) dest
  else dest

theorem densePrepassAt_sound {p : PositionPerm} {k : ℕ} {source dest : ByteArray}
    (hs : DenseSound p k source) (hd : DenseSound p (k + 1) dest) (i : DenseIndex) :
    DenseSound p (k + 1) (densePrepassAt phaseTwoTransitions source i dest) := by
  unfold densePrepassAt
  split
  · rename_i hmark
    obtain ⟨g, rfl, hg⟩ := hs i hmark
    refine phaseTwoTransitions.foldlRecOn _ hd ?_
    intro bytes hbytes entry hentry
    obtain ⟨t, table⟩ := entry
    obtain ⟨ht, he⟩ := phaseTwoTransitions_spec t table hentry
    change DenseSound p (k + 1) (insert bytes (table.moveIndex (denseRank g)).val)
    rw [he, denseTransition_moveIndex]
    exact denseInsert_sound hbytes (phaseTwoTurn t ht * g) (cosetHit_prepass hg ht)
  · exact hd

/-- Each pass reads the previous bitmap and applies at most one extra turn. -/
def densePrepass (source : ByteArray) : ByteArray :=
  (19508428800 : ℕ).fold (fun i hi acc =>
    densePrepassAt phaseTwoTransitions source ⟨i, hi⟩ acc) source

theorem densePrepass_sound {p : PositionPerm} {k : ℕ} {bytes : ByteArray}
    (h : DenseSound p k bytes) : DenseSound p (k + 1) (densePrepass bytes) := by
  have aux (n : ℕ) (hn : n ≤ 19508428800) :
      DenseSound p (k + 1) (n.fold (fun i hi acc =>
        densePrepassAt phaseTwoTransitions bytes ⟨i, hi.trans_le hn⟩ acc) bytes) := by
    induction n with
    | zero => simpa only [Nat.fold_zero] using h.mono (Nat.le_succ k)
    | succ n ih =>
      rw [Nat.fold_succ]
      exact densePrepassAt_sound h (ih (Nat.le_of_succ_le hn)) ⟨n, hn⟩
  exact aux _ le_rfl

/-- The phase-two index range is divisible by eight, so saturation can
be checked a byte at a time. -/
def fullBytes (bytes : ByteArray) (count : ℕ) : Bool :=
  count.fold (fun i _ ok => ok && bytes[i]! == (255 : UInt8)) true

theorem fullBytes_sound {bytes : ByteArray} {count i : ℕ}
    (h : fullBytes bytes count = true) (hi : i < 8 * count) :
    marked bytes i = true := by
  have hbyte (count : ℕ) (h : fullBytes bytes count = true) (j : ℕ) (hj : j < count) :
      bytes[j]! = (255 : UInt8) := by
    induction count with
    | zero => omega
    | succ count ih =>
      unfold fullBytes at h
      rw [Nat.fold_succ, Bool.and_eq_true_iff, beq_iff_eq] at h
      by_cases he : j = count
      · exact he.symm ▸ h.2
      · exact ih h.1 (by omega)
  have hb := hbyte count h (i / 8) (by omega)
  rw [marked, hb, show (255 : UInt8).toNat = 2 ^ 8 - 1 by decide,
    Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (Nat.mod_lt _ (by decide))

theorem denseFull_coset {p : PositionPerm} {k : ℕ} {bytes : ByteArray}
    (h : DenseSound p k bytes) (hf : fullBytes bytes 2438553600 = true)
    (g : preservedPhase) : CosetHit p k g.val := by
  obtain ⟨a, ha, hh⟩ := h (denseRank g) (fullBytes_sound hf (denseRank g).isLt)
  exact denseRank_bijective.injective ha ▸ hh

end Rubik.Cube.Odd.HTM.CosetBitmap
