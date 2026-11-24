module

public import Rubik.OddHTMPairedRowStorage
public import Rubik.OddHTMFastRowPull
import Mathlib.Tactic

/-! Pull a row through an inverse phase-two move. Each input byte has a
small lookup table, and moves fixing the middle edges leave the mask alone. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap

open PairedPhaseTwo

@[inline] def sourceByte (bits : UInt32) (i : Fin 3) : UInt8 :=
  (bits >>> UInt32.ofNat (8 * i.val)).toUInt8

private theorem sourceByte_bit (bits : UInt32) (i : Fin 3) (j : Fin 8) :
    (sourceByte bits i).toNat.testBit j.val = bits.toNat.testBit (8 * i.val + j.val) := by
  have hi := i.isLt
  have hb : 8 * i.val < 32 := by omega
  have hw : 8 * i.val < UInt32.size := hb.trans_le (by decide)
  simp only [sourceByte, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hb, Nat.testBit_mod_two_pow, decide_eq_true j.isLt,
    Bool.true_and, Nat.testBit_shiftRight]

def byteMask (pull : Fin 24 → Fin 24) (i : Fin 3) (b : Fin 256) : UInt32 :=
  UInt32.ofNat (Network.pack fun j =>
    ((pull j).val / 8 == i.val) && b.val.testBit ((pull j).val % 8)).toNat

theorem byteMask_bit (pull : Fin 24 → Fin 24) (i : Fin 3) (b : Fin 256) (j : Fin 24) :
    (byteMask pull i b).toNat.testBit j.val =
      (((pull j).val / 8 == i.val) && b.val.testBit ((pull j).val % 8)) := by
  let packed := Network.pack fun j => ((pull j).val / 8 == i.val) && b.val.testBit ((pull j).val % 8)
  have hb : packed.toNat < UInt32.size := packed.isLt.trans_le (by decide)
  change (UInt32.ofNat packed.toNat).toNat.testBit j.val = _
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hb]
  exact Network.getLsbD_pack _ j

inductive MaskPull where
  | identity
  | bytes (lo mid hi : Vector UInt32 256)

def maskPull (pull : Fin 24 → Fin 24) : MaskPull :=
  if (List.finRange 24).all (fun i => pull i == i) then .identity
  else
    let indices := Vector.ofFn pull
    let table (i : Fin 3) := Vector.ofFn (byteMask (fun j => indices[j.val]) i)
    .bytes (table 0) (table 1) (table 2)

@[inline] def MaskPull.apply (pull : @& MaskPull) (bits : UInt32) : UInt32 :=
  match pull with
  | .identity => bits
  | .bytes lo mid hi =>
    let x := sourceByte bits 0
    let y := sourceByte bits 1
    let z := sourceByte bits 2
    lo[x.toNat]'x.toNat_lt ||| mid[y.toNat]'y.toNat_lt ||| hi[z.toNat]'z.toNat_lt

theorem maskPull_bit (pull : Fin 24 → Fin 24) (bits : UInt32) (j : Fin 24) :
    ((maskPull pull).apply bits).toNat.testBit j.val = bits.toNat.testBit (pull j).val := by
  unfold maskPull
  split
  · rename_i h
    have hj := beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_finRange j))
    simp only [MaskPull.apply, hj]
  · simp only [MaskPull.apply, Vector.getElem_ofFn, Fin.eta, UInt32.toNat_or, Nat.testBit_or,
      byteMask_bit]
    let b := (pull j).val
    let i : Fin 8 := ⟨b % 8, Nat.mod_lt _ (by decide)⟩
    have h₀ := sourceByte_bit bits (0 : Fin 3) i
    have h₁ := sourceByte_bit bits (1 : Fin 3) i
    have h₂ := sourceByte_bit bits (2 : Fin 3) i
    change ((((b / 8 == 0) && (sourceByte bits 0).toNat.testBit i.val) ||
      ((b / 8 == 1) && (sourceByte bits 1).toNat.testBit i.val)) ||
      ((b / 8 == 2) && (sourceByte bits 2).toNat.testBit i.val)) = bits.toNat.testBit b
    rw [h₀, h₁, h₂]
    have hb : b < 24 := (pull j).isLt
    rcases (show b / 8 = 0 ∨ b / 8 = 1 ∨ b / 8 = 2 by omega) with h | h | h
    · rw [h]
      simpa using congrArg bits.toNat.testBit (show 8 * 0 + b % 8 = b by omega)
    · rw [h]
      simpa using congrArg bits.toNat.testBit (show 8 * 1 + b % 8 = b by omega)
    · rw [h]
      exact congrArg bits.toNat.testBit (show 8 * 2 + b % 8 = b by omega)

structure RowPull where
  corner : Vector Nat 40320
  edge : Vector Nat 20160
  mask : MaskPull

@[inline] def RowPull.sourceRow (pull : @& RowPull) (c : Fin 40320) (e : Fin 20160) : Nat :=
  pull.corner[c.val] + pull.edge[e.val]

def middleStep (a : preservedPhase) (i : Fin 24) : Fin 24 :=
  (permIndex 4) (middle a * (permIndex 4).symm i)

def rowPull (a : preservedPhase) : RowPull :=
  let undo := a⁻¹
  let c := Vector.ofFn fun j => (corners undo j).val
  let e := Vector.ofFn fun j => (edges undo j).val
  ⟨CosetBitmap.buildRankArray c 20160,
    Vector.ofFn fun i => CosetBitmap.movedRank8 e ⟨2 * i.val, by have := i.isLt; omega⟩ / 2,
    maskPull (middleStep undo)⟩

@[inline] def rowMarked (bytes : @& ByteArray) (q : Coordinates) : Bool :=
  (readRow bytes (rowIndex q.1 q.2.1)).toNat.testBit q.2.2.val

theorem rowPull_predecessor (a g : preservedPhase) (bytes : ByteArray) :
    let q := PairedPhaseTwo.coords g
    ((rowPull a).mask.apply (readRow bytes ((rowPull a).sourceRow q.1 q.2.1))).toNat.testBit q.2.2.val =
      rowMarked bytes (PairedPhaseTwo.coords (a⁻¹ * g)) := by
  dsimp only
  rw [← step_correct]
  simp only [rowPull, RowPull.sourceRow, maskPull_bit, rowMarked, rowIndex, step, middleStep,
    CosetBitmap.buildRankArray, Vector.getElem_ofFn, Fin.eta, CosetBitmap.movedRank8_perm,
    moveEdgePair, edgePairRepresentative, edgePairRank]
  rfl

def phaseTwoRowPulls : List RowPull :=
  phaseTwoMoves.attach.map fun t => rowPull (phaseTwoTurn t.val t.property)

theorem phaseTwoRowPulls_spec {pull : RowPull} (hp : pull ∈ phaseTwoRowPulls) :
    ∃ (t : Turn) (ht : t ∈ phaseTwoMoves), pull = rowPull (phaseTwoTurn t ht) := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨t.val, t.property, rfl⟩

end Rubik.Cube.Odd.HTM.PairedBitmap
