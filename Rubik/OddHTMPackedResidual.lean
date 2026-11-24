module

public import Rubik.OddHTMRowMissing
import Mathlib.Tactic

/-! Store each residual row in a single small natural number. Its three
sixteen-bit fields hold the corner rank, edge rank, and uncovered mask. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace PackedResidual

open CosetBitmap

abbrev Rows := Array Nat

@[inline] def encode (r : MissingRow) : Nat :=
  (r.corner.val <<< 32) + (r.edge.val <<< 16) + r.mask.toNat

private theorem encode_eq (r : MissingRow) :
    encode r = r.corner.val * 4294967296 + r.edge.val * 65536 + r.mask.toNat := by
  simp only [encode, Nat.shiftLeft_eq]

@[inline] def decode (n : Nat) : MissingRow :=
  ⟨Fin.ofNat 40320 (n / 4294967296), Fin.ofNat 40320 (n / 65536 % 65536),
    UInt16.ofNat n⟩

theorem encode_lt (r : MissingRow) : encode r < 2 ^ 48 := by
  have hc := r.corner.isLt
  have he := r.edge.isLt
  have hm := r.mask.toNat_lt
  change r.mask.toNat < 65536 at hm
  rw [encode_eq]
  omega

@[simp] theorem decode_encode (r : MissingRow) : decode (encode r) = r := by
  obtain ⟨c, e, mask⟩ := r
  have hc := c.isLt
  have he := e.isLt
  have hm := mask.toNat_lt
  change mask.toNat < 65536 at hm
  have hcorner : (c.val * 4294967296 + e.val * 65536 + mask.toNat) / 4294967296 = c.val := by
    omega
  have hedge : (c.val * 4294967296 + e.val * 65536 + mask.toNat) / 65536 % 65536 = e.val := by
    omega
  have hmask : (c.val * 4294967296 + e.val * 65536 + mask.toNat) % 65536 = mask.toNat := by
    omega
  simp only [decode, encode_eq, hcorner, hedge]
  congr 1
  · apply Fin.ext
    exact Nat.mod_eq_of_lt hc
  · apply Fin.ext
    exact Nat.mod_eq_of_lt he
  · apply UInt16.toNat_inj.mp
    simpa only [UInt16.toNat_ofNat'] using hmask

@[inline] def collectEdges (bytes : @& ByteArray) (corner : Fin 40320)
    (n : Nat) (hn : n ≤ 40320) (out : Rows) : Rows :=
  n.fold (fun i hi rows =>
    let edge : Fin 40320 := ⟨i, Nat.le_trans hi hn⟩
    let mask := missingRowMask bytes corner edge
    if mask == 0 then rows else rows.push (encode ⟨corner, edge, mask⟩)) out

def collect (bytes : @& ByteArray) (n : Nat) (hn : n ≤ 40320) : Rows :=
  n.fold (fun i hi rows => collectEdges bytes ⟨i, Nat.le_trans hi hn⟩ 40320 le_rfl rows) #[]

def missing (bytes : @& ByteArray) : Rows := collect bytes 40320 le_rfl

theorem collectEdges_eq (bytes : ByteArray) (corner : Fin 40320) (n : Nat)
    (hn : n ≤ 40320) (out : Array MissingRow) :
    collectEdges bytes corner n hn (out.map encode) =
      (collectMissingEdges bytes corner n hn out).map encode := by
  induction n with
  | zero => simp [collectEdges, collectMissingEdges]
  | succ n ih =>
    simp only [collectEdges, collectMissingEdges, Nat.fold_succ]
    rw [← collectEdges, ih (Nat.le_of_succ_le hn)] <;> try exact Nat.le_of_succ_le hn
    simp only [collectMissingEdges]
    split <;> simp only [Array.map_push]

theorem collect_eq (bytes : ByteArray) (n : Nat) (hn : n ≤ 40320) :
    collect bytes n hn = (collectMissingRows bytes n hn).map encode := by
  induction n with
  | zero => simp [collect, collectMissingRows]
  | succ n ih =>
    simp only [collect, collectMissingRows, Nat.fold_succ]
    rw [← collect, ih (Nat.le_of_succ_le hn), collectEdges_eq] <;>
      first | exact Nat.le_of_succ_le hn | rfl

theorem missing_eq (bytes : ByteArray) : missing bytes = (missingRows bytes).map encode :=
  collect_eq bytes 40320 le_rfl

@[inline] def subtract (f : MissingRow → MissingRow) (rows : @& Rows) : Rows :=
  rows.filterMap fun code =>
    let remaining := f (decode code)
    if remaining.mask == 0 then none else some (encode remaining)

theorem subtract_eq (f : MissingRow → MissingRow) (rows : Array MissingRow) :
    subtract f (rows.map encode) =
      (rows.filterMap fun r => let rest := f r
                             if rest.mask == 0 then none else some rest).map encode := by
  simp only [subtract, Array.filterMap_map, Array.map_filterMap, Function.comp_def, decode_encode]
  congr 1
  funext r
  split <;> rfl

@[simp] theorem unpack (rows : Array MissingRow) : (rows.map encode).map decode = rows := by
  simp [Array.map_map, Function.comp_def]

end PackedResidual
end Rubik.Cube.Odd.HTM
