module

public import Rubik.OddHTMPairedRowPull
import Rubik.OddHTMRowParallel
import Mathlib.Tactic

/-! Extend the paired bitmap by all phase-two turns, preserving a
solution witness for every marked position. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap

open PairedPhaseTwo

def Sound (p : PositionPerm) (k : Nat) (bytes : ByteArray) : Prop :=
  ∀ g : preservedPhase, rowMarked bytes (PairedPhaseTwo.coords g) = true → CosetHit p k g.val

def singleton (q : Coordinates) : ByteArray :=
  appendRows rowCount (fun i => if i.val = rowIndex q.1 q.2.1
    then UInt32.ofNat (2 ^ q.2.2.val) else 0) (ByteArray.emptyWithCapacity (3 * rowCount))

theorem singleton_sound (p : PositionPerm) (k : Nat) (g : preservedPhase)
    (hh : CosetHit p k g.val) : Sound p k (singleton (PairedPhaseTwo.coords g)) := by
  intro a ha
  let q := PairedPhaseTwo.coords g
  let r := PairedPhaseTwo.coords a
  let f (i : Fin rowCount) :=
    if i.val = rowIndex q.1 q.2.1 then UInt32.ofNat (2 ^ q.2.2.val) else 0
  have hr := (appendRows_spec f 0 (ByteArray.emptyWithCapacity (3 * rowCount)) rfl).2.2
    ⟨rowIndex r.1 r.2.1, rowIndex_lt _ _⟩
  change (readRow (singleton q) (rowIndex r.1 r.2.1)).toNat.testBit r.2.2.val = true at ha
  rw [Nat.zero_add] at hr
  change readRow (singleton q) (rowIndex r.1 r.2.1) =
    (if rowIndex r.1 r.2.1 = rowIndex q.1 q.2.1 then UInt32.ofNat (2 ^ q.2.2.val) else 0) &&& fullMask at hr
  rw [hr, mask_testBit] at ha
  split at ha
  · rename_i hrow
    have hpow : 2 ^ q.2.2.val < UInt32.size :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (q.2.2.isLt.trans (by decide : 24 < 32))
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hpow, Nat.testBit_two_pow] at ha
    have he : r.2.2.val = q.2.2.val := (of_decide_eq_true ha).symm
    have hbit : bitIndex r = bitIndex q := by
      simp only [bitIndex, hrow, he]
    exact coords_bijective.injective (bitIndex_injective hbit) ▸ hh
  · simp at ha

def insert (bytes : ByteArray) (q : Coordinates) : ByteArray :=
  CosetBitmap.insert bytes (bitIndex q)

theorem insert_sound {p : PositionPerm} {k : Nat} {bytes : ByteArray}
    (h : Sound p k bytes) (g : preservedPhase) (hh : CosetHit p k g.val) :
    Sound p k (insert bytes (PairedPhaseTwo.coords g)) := by
  intro u hu
  rw [rowMarked, readRow_marked, insert, CosetBitmap.marked_insert] at hu
  rcases Bool.or_eq_true_iff.mp hu with hold | hnew
  · exact h u ((readRow_marked bytes _).trans hold)
  · have he := bitIndex_injective (of_decide_eq_true hnew).1
    exact coords_bijective.injective he ▸ hh

def gatherRow (pulls : @& List RowPull) (bytes : @& ByteArray)
    (c : Fin 40320) (e : Fin 20160) : UInt32 :=
  pulls.foldl (fun bits pull =>
    if bits == fullMask then bits
    else bits ||| pull.mask.apply (readRow bytes (pull.sourceRow c e)))
    (readRow bytes (rowIndex c e))

theorem gatherRow_sound {p : PositionPerm} {k : Nat} {bytes : ByteArray}
    (h : Sound p k bytes) (g : preservedPhase)
    (hm : (gatherRow phaseTwoRowPulls bytes (PairedPhaseTwo.coords g).1 (PairedPhaseTwo.coords g).2.1).toNat.testBit
      (PairedPhaseTwo.coords g).2.2.val = true) : CosetHit p (k + 1) g.val := by
  let q := PairedPhaseTwo.coords g
  unfold gatherRow at hm
  revert hm
  refine List.foldlRecOn (motive := fun bits : UInt32 =>
    bits.toNat.testBit q.2.2.val = true → CosetHit p (k + 1) g.val) _ _ ?_ ?_
  · intro hbit
    obtain ⟨hs, hd⟩ := h g hbit
    exact ⟨hs, solvedBy_mono hd (Nat.le_succ _)⟩
  · intro bits hbits pull hp
    split
    · exact hbits
    · intro hbit
      rw [UInt32.toNat_or, Nat.testBit_or] at hbit
      rcases Bool.or_eq_true_iff.mp hbit with hold | hnew
      · exact hbits hold
      · obtain ⟨t, ht, rfl⟩ := phaseTwoRowPulls_spec hp
        let a := phaseTwoTurn t ht
        have hpred : rowMarked bytes (PairedPhaseTwo.coords (a⁻¹ * g)) = true :=
          (rowPull_predecessor a g bytes).symm.trans hnew
        have hh := cosetHit_prepass (h (a⁻¹ * g) hpred) ht
        change CosetHit p (k + 1) (a * (a⁻¹ * g)).val at hh
        rwa [mul_inv_cancel_left] at hh

def gatherCornerBlock (pulls : @& List RowPull) (bytes : @& ByteArray)
    (first count : Nat) (h : first + count ≤ 40320) : ByteArray :=
  count.fold (fun c hc out =>
    appendRows 20160 (gatherRow pulls bytes ⟨first + c, by omega⟩) out)
    (ByteArray.emptyWithCapacity (3 * (count * 20160)))

theorem gatherCornerBlock_spec (pulls : List RowPull) (bytes : ByteArray)
    (first count : Nat) (h : first + count ≤ 40320) :
    let out := gatherCornerBlock pulls bytes first count h
    out.size = 3 * (count * 20160) ∧
      ∀ (c : Fin count) (e : Fin 20160),
        readRow out (c.val * 20160 + e.val) =
          gatherRow pulls bytes ⟨first + c.val, (Nat.add_lt_add_left c.isLt _).trans_le h⟩ e &&& fullMask := by
  induction count with
  | zero =>
    simp only [gatherCornerBlock, Nat.fold_zero, Nat.zero_mul, Nat.mul_zero]
    exact ⟨rfl, fun c => c.elim0⟩
  | succ n ih =>
    let f := gatherRow pulls bytes ⟨first + n, by omega⟩
    let prev := n.fold (fun c hc out =>
      appendRows 20160 (gatherRow pulls bytes ⟨first + c, by omega⟩) out)
      (ByteArray.emptyWithCapacity (3 * ((n + 1) * 20160)))
    have hcap (cap : Nat) : ByteArray.emptyWithCapacity cap = ByteArray.empty := rfl
    have hp : prev = gatherCornerBlock pulls bytes first n (by omega) := by
      simp only [prev, gatherCornerBlock, hcap]
    obtain ⟨hs, hold⟩ := ih (by omega)
    have hsize : prev.size = 3 * (n * 20160) := hp ▸ hs
    obtain ⟨hs', ho, he⟩ := appendRows_spec f (n * 20160) prev hsize
    simp only [gatherCornerBlock, Nat.fold_succ]
    change (appendRows 20160 f prev).size = 3 * ((n + 1) * 20160) ∧
      ∀ (c : Fin (n + 1)) (e : Fin 20160), readRow (appendRows 20160 f prev)
        (c.val * 20160 + e.val) =
        gatherRow pulls bytes ⟨first + c.val, (Nat.add_lt_add_left c.isLt _).trans_le h⟩ e &&& fullMask
    refine ⟨hs'.trans (by omega), ?_⟩
    intro c e
    refine Fin.lastCases ?_ (fun i => ?_) c
    · exact he e
    · rw [ho _ (by have := i.isLt; have := e.isLt; simp only [Fin.val_castSucc]; omega), hp]
      exact hold i e

theorem readRow_concat_left {a b : ByteArray} {i : Nat} (hi : 3 * i + 2 < a.size) :
    readRow (a ++ b) i = readRow a i := by
  have byte (j : Nat) (hj : j ≤ 2) : (a ++ b)[3 * i + j]! = a[3 * i + j]! := by
    have h : 3 * i + j < a.size := by omega
    have h' : 3 * i + j < (a ++ b).size := by rw [ByteArray.size_append]; omega
    rw [getElem!_pos (a ++ b) _ h', getElem!_pos a _ h, ByteArray.getElem_append_left h]
  have h₀ : (a ++ b)[3 * i]! = a[3 * i]! := by simpa using byte 0 (by decide)
  simp only [readRow, h₀, byte 1 (by decide), byte 2 (by decide)]

theorem readRow_concat_right {a b : ByteArray} {start i : Nat} (hs : a.size = 3 * start)
    (hi : 3 * i + 2 < b.size) : readRow (a ++ b) (start + i) = readRow b i := by
  have byte (j : Nat) (hj : j ≤ 2) : (a ++ b)[3 * (start + i) + j]! = b[3 * i + j]! := by
    rw [show 3 * (start + i) + j = a.size + (3 * i + j) by omega]
    exact CosetBitmap.getByte_concat_right a b (by omega)
  have h₀ : (a ++ b)[3 * (start + i)]! = b[3 * i]! := by simpa using byte 0 (by decide)
  simp only [readRow, h₀, byte 1 (by decide), byte 2 (by decide)]

def gatherBlock (pulls : @& List RowPull) (bytes : @& ByteArray) (i : Fin 24) : ByteArray :=
  gatherCornerBlock pulls bytes (i.val * 1680) 1680 (by have := i.isLt; omega)

def gatherRows (pulls : @& List RowPull) (bytes : @& ByteArray) : ByteArray :=
  let blocks := Vector.ofFn fun i : Fin 24 => Task.spawn fun () => gatherBlock pulls bytes i
  (24 : Nat).fold (fun i _ out => out ++ blocks[i].get)
    (ByteArray.emptyWithCapacity (3 * rowCount))

theorem readRow_gatherRows (pulls : List RowPull) (bytes : ByteArray)
    (c : Fin 40320) (e : Fin 20160) :
    readRow (gatherRows pulls bytes) (rowIndex c e) = gatherRow pulls bytes c e &&& fullMask := by
  let blocks := Vector.ofFn fun i : Fin 24 => Task.spawn fun () => gatherBlock pulls bytes i
  let build (n : Nat) (hn : n ≤ 24) :=
    n.fold (fun i hi out => out ++ (blocks[i]'(hi.trans_le hn)).get)
      (ByteArray.emptyWithCapacity (3 * rowCount))
  have getBlock (i : Fin 24) : (blocks[i.val]).get = gatherBlock pulls bytes i := by
    simp only [blocks, Vector.getElem_ofFn, Fin.eta, Task.spawn]
  have spec (n : Nat) (hn : n ≤ 24) :
      (build n hn).size = 3 * (n * 33868800) ∧
      ∀ (a : Fin 40320) (b : Fin 20160), a.val < n * 1680 →
        readRow (build n hn) (rowIndex a b) = gatherRow pulls bytes a b &&& fullMask := by
    induction n with
    | zero =>
      simp only [build, Nat.fold_zero, Nat.zero_mul]
      exact ⟨rfl, fun _ _ ha => (Nat.not_lt_zero _ ha).elim⟩
    | succ n ih =>
      let prior := build n (Nat.le_of_succ_le hn)
      let chunk := gatherBlock pulls bytes ⟨n, hn⟩
      have hprior := ih (Nat.le_of_succ_le hn)
      have hchunk := gatherCornerBlock_spec pulls bytes (n * 1680) 1680 (by omega)
      have hsize : chunk.size = 3 * 33868800 := hchunk.1
      have hstep : build (n + 1) hn = prior ++ chunk := by
        simp only [build, Nat.fold_succ]
        rw [getBlock ⟨n, hn⟩]
      rw [hstep]
      refine ⟨by rw [ByteArray.size_append, hprior.1, hsize]; omega, ?_⟩
      intro a b ha
      have hb := b.isLt
      by_cases hlt : a.val < n * 1680
      · rw [readRow_concat_left (by rw [hprior.1]; unfold rowIndex; omega)]
        exact hprior.2 a b hlt
      · let localC : Fin 1680 := ⟨a.val - n * 1680, by omega⟩
        have ha' : a = ⟨n * 1680 + localC.val, by have := a.isLt; dsimp [localC]; omega⟩ :=
          Fin.ext (by dsimp [localC]; omega)
        rw [show rowIndex a b = n * 33868800 + (localC.val * 20160 + b.val) by
          unfold rowIndex
          dsimp [localC]
          omega, readRow_concat_right hprior.1]
        · have hh := hchunk.2 localC b
          rw [ha']
          exact hh
        · rw [hsize]
          have := localC.isLt
          omega
  exact (spec 24 le_rfl).2 c e c.isLt

theorem gatherRows_sound {p : PositionPerm} {k : Nat} {bytes : ByteArray}
    (h : Sound p k bytes) : Sound p (k + 1) (gatherRows phaseTwoRowPulls bytes) := by
  intro g hg
  apply gatherRow_sound h g
  rwa [rowMarked, readRow_gatherRows, mask_testBit] at hg

def passes (bytes : ByteArray) (n : Nat) : ByteArray :=
  n.fold (fun _ _ prior => gatherRows phaseTwoRowPulls prior) bytes

theorem passes_sound {p : PositionPerm} {k : Nat} {bytes : ByteArray}
    (h : Sound p k bytes) (n : Nat) : Sound p (k + n) (passes bytes n) := by
  induction n with
  | zero => simpa only [passes, Nat.fold_zero, Nat.add_zero] using h
  | succ n ih => simpa only [passes, Nat.fold_succ, Nat.add_assoc] using gatherRows_sound ih

end Rubik.Cube.Odd.HTM.PairedBitmap
