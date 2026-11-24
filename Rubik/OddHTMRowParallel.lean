module

public import Rubik.OddHTMRowBitmap
public import RubikKernel.RowParallel
import Init.Data.ByteArray.Lemmas
import Mathlib.Tactic

/-! Check that the parallel ranges are joined in the same order as the
sequential bitmap pass. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

theorem gatherCornerBlock_spec (pulls : List RowPull) (bytes : ByteArray)
    (first count : Nat) (h : first + count ≤ 40320) :
    let out := gatherCornerBlock pulls bytes first count h
    out.size = 2 * (count * 40320) ∧
      ∀ (c : Fin count) (e : Fin 40320),
        readRow out (rowIndex c.val e.val) =
          gatherRow pulls bytes ⟨first + c.val, (Nat.add_lt_add_left c.isLt _).trans_le h⟩ e := by
  induction count with
  | zero =>
    simp only [gatherCornerBlock, Nat.fold_zero, Nat.zero_mul, Nat.mul_zero]
    exact ⟨rfl, fun c => c.elim0⟩
  | succ n ih =>
    let f := gatherRow pulls bytes ⟨first + n, by omega⟩
    let prev := n.fold (fun c hc out =>
      appendRows 40320 (gatherRow pulls bytes ⟨first + c, by omega⟩) out)
      (ByteArray.emptyWithCapacity (2 * ((n + 1) * 40320)))
    have hcap (cap : Nat) : ByteArray.emptyWithCapacity cap = ByteArray.empty := rfl
    have hp : prev = gatherCornerBlock pulls bytes first n (by omega) := by
      simp only [prev, gatherCornerBlock, hcap]
    have hold := ih (by omega)
    have hs : prev.size = 2 * (n * 40320) := hp ▸ hold.1
    obtain ⟨hs', ho, he⟩ := appendRows_spec f (n * 40320) prev hs
    simp only [gatherCornerBlock, Nat.fold_succ]
    change (appendRows 40320 f prev).size = 2 * ((n + 1) * 40320) ∧
      ∀ (c : Fin (n + 1)) (e : Fin 40320), readRow (appendRows 40320 f prev)
        (rowIndex c.val e.val) = gatherRow pulls bytes
          ⟨first + c.val, (Nat.add_lt_add_left c.isLt _).trans_le h⟩ e
    refine ⟨hs'.trans (by omega), ?_⟩
    intro c e
    refine Fin.lastCases ?_ (fun i => ?_) c
    · exact he e
    · rw [ho _ (by have := i.isLt; have := e.isLt; unfold rowIndex; simp only [Fin.val_castSucc]; omega), hp]
      exact hold.2 i e

theorem readRow_concat_left {a b : ByteArray} {i : Nat} (hi : 2 * i + 1 < a.size) :
    readRow (a ++ b) i = readRow a i := by
  have h₀ : 2 * i < a.size := by omega
  have h₁ : 2 * i + 1 < (a ++ b).size := by rw [ByteArray.size_append]; omega
  have h₂ : 2 * i < (a ++ b).size := by omega
  unfold readRow
  rw [getElem!_pos (a ++ b) _ h₂, getElem!_pos (a ++ b) _ h₁,
    ByteArray.getElem_append_left h₀, ByteArray.getElem_append_left hi,
    getElem!_pos a _ h₀, getElem!_pos a _ hi]

theorem getByte_concat_right (a b : ByteArray) {i : Nat} (hi : i < b.size) :
    (a ++ b)[a.size + i]! = b[i]! := by
  have h : a.size + i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ b) _ h, ByteArray.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, getElem!_pos b i hi]

theorem readRow_concat_right {a b : ByteArray} {start i : Nat} (hs : a.size = 2 * start)
    (hi : 2 * i + 1 < b.size) : readRow (a ++ b) (start + i) = readRow b i := by
  unfold readRow
  rw [show 2 * (start + i) = a.size + 2 * i by omega,
    show a.size + 2 * i + 1 = a.size + (2 * i + 1) by omega,
    getByte_concat_right a b (by omega), getByte_concat_right a b hi]

theorem readRow_gatherRowsParallel (pulls : List RowPull) (bytes : ByteArray)
    (c e : Fin 40320) :
    readRow (gatherRowsParallel pulls bytes) (rowIndex c.val e.val) = gatherRow pulls bytes c e := by
  let blocks := Vector.ofFn fun i : Fin 24 => Task.spawn fun () => gatherRowBlock pulls bytes i
  let build (n : Nat) (hn : n ≤ 24) :=
    n.fold (fun i hi out => out ++ (blocks[i]'(hi.trans_le hn)).get)
      (ByteArray.emptyWithCapacity (2 * rowCount))
  have getBlock (i : Fin 24) : (blocks[i.val]).get = gatherRowBlock pulls bytes i := by
    simp only [blocks, Vector.getElem_ofFn, Fin.eta, Task.spawn]
  have spec (n : Nat) (hn : n ≤ 24) :
      (build n hn).size = 2 * (n * 67737600) ∧
      ∀ (a b : Fin 40320), a.val < n * 1680 →
        readRow (build n hn) (rowIndex a.val b.val) = gatherRow pulls bytes a b := by
    induction n with
    | zero =>
      simp only [build, Nat.fold_zero, Nat.zero_mul]
      exact ⟨rfl, fun _ _ ha => (Nat.not_lt_zero _ ha).elim⟩
    | succ n ih =>
      let prior := build n (Nat.le_of_succ_le hn)
      let chunk := gatherRowBlock pulls bytes ⟨n, hn⟩
      have hprior := ih (Nat.le_of_succ_le hn)
      have hchunk := gatherCornerBlock_spec pulls bytes (n * 1680) 1680 (by omega)
      have hsize : chunk.size = 2 * 67737600 := hchunk.1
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
        rw [show rowIndex a.val b.val = n * 67737600 + rowIndex localC.val b.val by
          unfold rowIndex
          dsimp [localC]
          omega, readRow_concat_right hprior.1]
        · have hh := hchunk.2 localC b
          rw [ha']
          exact hh
        · rw [hsize]
          have := localC.isLt
          unfold rowIndex
          omega
  exact (spec 24 le_rfl).2 c e c.isLt

theorem gatherRowsParallel_sound {p : PositionPerm} {k : Nat} {bytes : ByteArray}
    (h : RowSound p k bytes) : RowSound p (k + 1) (gatherRowsParallel phaseTwoRowPulls bytes) := by
  intro g hg
  apply gatherRows_sound h g
  simpa only [rowMarked, readRow_gatherRows, readRow_gatherRowsParallel] using hg

def parallelRowPasses (pulls : List RowPull) (seed : ByteArray) (n : Nat) : ByteArray :=
  n.fold (fun _ _ bytes => gatherRowsParallel pulls bytes) seed

theorem parallelRowPasses_sound {p : PositionPerm} {k : Nat} {bytes : ByteArray}
    (h : RowSound p k bytes) (n : Nat) :
    RowSound p (k + n) (parallelRowPasses phaseTwoRowPulls bytes n) := by
  induction n with
  | zero => simpa only [parallelRowPasses, Nat.fold_zero, Nat.add_zero] using h
  | succ n ih => simpa only [parallelRowPasses, Nat.fold_succ, Nat.add_assoc] using
      gatherRowsParallel_sound ih

end Rubik.Cube.Odd.HTM.CosetBitmap
