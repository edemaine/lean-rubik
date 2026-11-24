module

public import Rubik.OddHTMRowBitmap
import Mathlib.Tactic
import Std.Tactic.BVDecide

/-! Insert an individual solution into its two-byte bitmap row. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

def rowBitIndex (q : DensePhaseTwo) : Nat := 16 * rowIndex q.1.val q.2.1.val + q.2.2.val

theorem rowBitIndex_injective : Function.Injective rowBitIndex := by
  intro q r h
  have hq := q.2.2.isLt
  have hr := r.2.2.isLt
  unfold rowBitIndex at h
  obtain ⟨hc, he⟩ := rowIndex_inj (c := q.1) (e := q.2.1) (a := r.1) (b := r.2.1) (by omega)
  exact Prod.ext hc (Prod.ext he (Fin.ext (by omega)))

theorem readRow_toBitVec (bytes : ByteArray) (r : Nat) :
    (readRow bytes r).toBitVec = bytes[2 * r + 1]!.toBitVec ++ bytes[2 * r]!.toBitVec := by
  let lo := bytes[2 * r]!
  let hi := bytes[2 * r + 1]!
  change (lo.toUInt16 ||| (hi.toUInt16 <<< 8)).toBitVec = hi.toBitVec ++ lo.toBitVec
  clear_value lo hi
  bv_decide

theorem rowMarked_eq_marked (bytes : ByteArray) (q : DensePhaseTwo) :
    rowMarked bytes q = marked bytes (rowBitIndex q) := by
  let row := rowIndex q.1.val q.2.1.val
  let bit := q.2.2.val
  change (readRow bytes row).toBitVec.getLsbD bit = marked bytes (16 * row + bit)
  rw [readRow_toBitVec, BitVec.getLsbD_append, marked]
  have hb : bit < 12 := q.2.2.isLt
  by_cases h : bit < 8
  · rw [ite_eq_left h]
    have h₁ : (16 * row + bit) / 8 = 2 * row := by omega
    have h₂ : (16 * row + bit) % 8 = bit := by omega
    rw [h₁, h₂]
    rfl
  · rw [ite_eq_right h]
    have h₁ : (16 * row + bit) / 8 = 2 * row + 1 := by omega
    have h₂ : (16 * row + bit) % 8 = bit - 8 := by omega
    rw [h₁, h₂]
    rfl

def insertRowHit (bytes : ByteArray) (g : preservedPhase) : ByteArray :=
  insert bytes (rowBitIndex (rowCoords g))

theorem insertRowHit_sound {p : PositionPerm} {k : Nat} {bytes : ByteArray}
    (h : RowSound p k bytes) (g : preservedPhase) (hhit : CosetHit p k g.val) :
    RowSound p k (insertRowHit bytes g) := by
  intro q hm
  rw [rowMarked_eq_marked, insertRowHit, marked_insert] at hm
  rcases Bool.or_eq_true_iff.mp hm with hold | hnew
  · exact h q ((rowMarked_eq_marked bytes _).trans hold)
  · have he := rowBitIndex_injective (of_decide_eq_true hnew).1
    have hr : denseRank g = denseRank q := congrArg densePhaseIndex he
    exact denseRank_bijective.injective hr ▸ hhit

end Rubik.Cube.Odd.HTM.CosetBitmap
