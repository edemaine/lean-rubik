module

public import Rubik.OddHTMFastRowPull
public import Rubik.OddHTMRowMissing
import Std.Data.HashMap.Lemmas
import Mathlib.Tactic

/-! A translation uses two rank permutations and one mask permutation. Share
those tables by component and store each table entry in two bytes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace FactoredPull

open CosetBitmap

abbrev RankCode := Fin 40320
abbrev MaskCode := List (Fin 12)

structure Codes where
  corner : RankCode
  edge : RankCode
  mask : MaskCode

def rankCode (p : Equiv.Perm (Fin 8)) : RankCode :=
  ⟨rankImages 8 (Vector.ofFn fun i => (p i).val), by
    rw [rankImages_perm]
    exact ((permIndex 8) p).isLt⟩

theorem rankCode_eq (p : Equiv.Perm (Fin 8)) : rankCode p = permIndex 8 p :=
  Fin.ext (rankImages_perm 8 p)

def codes (a : preservedPhase) : Codes :=
  ⟨rankCode (phaseCornerIndex.permCongr (markedPermutation a 3 .y)),
    rankCode (phaseEdgeIndex.permCongr (markedPermutation a 2 .y)),
    List.ofFn (denseMiddleStep a)⟩

def rankBytes (code : RankCode) : ByteArray :=
  let images := permutationImages8[code.val]
  appendRows 40320 (fun i => UInt16.ofNat (movedRank8 images i))
    (ByteArray.emptyWithCapacity (2 * 40320))

theorem rankBytes_read (p : Equiv.Perm (Fin 8)) (i : Fin 40320) :
    (readRow (rankBytes (rankCode p)) i.val).toNat = movedRank8 (Vector.ofFn fun j => (p j).val) i := by
  let code := rankCode p
  let f (j : Fin 40320) := UInt16.ofNat (movedRank8 permutationImages8[code.val] j)
  have hr : readRow (rankBytes code) i.val = f i := by
    simpa only [rankBytes, f, Nat.zero_add] using
      (appendRows_spec f 0 (ByteArray.emptyWithCapacity (2 * 40320)) rfl).2.2 i
  have himages : permutationImages8[code.val] = Vector.ofFn (fun j => (p j).val) := by
    rw [permutationImages8_apply code]
    simp only [code, rankCode_eq, Equiv.symm_apply_apply]
  have hb : movedRank8 (Vector.ofFn fun j => (p j).val) i < UInt16.size := by
    rw [movedRank8_perm]
    exact (((permIndex 8) (p * (permIndex 8).symm i)).isLt.trans (by decide))
  have hvalue : f i = UInt16.ofNat (movedRank8 (Vector.ofFn fun j => (p j).val) i) :=
    congrArg (fun v : Vector Nat 8 => UInt16.ofNat (movedRank8 v i)) himages
  rw [hr, hvalue, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hb]

def maskBytes (code : MaskCode) : ByteArray :=
  appendRows 4096 (fun i => permuteRow (fun j => code[j.val]!) i.val)
    (ByteArray.emptyWithCapacity (2 * 4096))

theorem maskBytes_read (a : preservedPhase) (i : Fin 4096) :
    readRow (maskBytes (codes a).mask) i.val = permuteRow (denseMiddleStep a) i.val := by
  let code := (codes a).mask
  let f (j : Fin 4096) := permuteRow (fun k => code[k.val]!) j.val
  have hr : readRow (maskBytes code) i.val = f i := by
    simpa only [maskBytes, f, Nat.zero_add] using
      (appendRows_spec f 0 (ByteArray.emptyWithCapacity (2 * 4096)) rfl).2.2 i
  rw [hr]
  apply congrArg (fun p => permuteRow p i.val)
  funext j
  let images := List.ofFn (denseMiddleStep a)
  have hj : j.val < images.length := by simp [images]
  change images[j.val]! = _
  rw [getElem!_pos images j.val hj]
  simp only [images, List.getElem_ofFn, Fin.eta]

structure Pull where
  corner : ByteArray
  edge : ByteArray
  mask : ByteArray

def fresh (a : preservedPhase) : Pull :=
  let k := codes a
  ⟨rankBytes k.corner, rankBytes k.edge, maskBytes k.mask⟩

@[inline] def Pull.subtract (p : @& Pull) (layer : @& ByteArray) (row : MissingRow) : MissingRow :=
  let corner := (readRow p.corner row.corner.val).toNat
  let edge := (readRow p.edge row.edge.val).toNat
  let covered := readRow p.mask ((readRow layer (rowIndex corner edge)) &&& 4095).toNat
  { row with mask := row.mask &&& (covered ^^^ 4095) }

def Pull.subtractRows (p : @& Pull) (layer : @& ByteArray) (rows : @& Array MissingRow) : Array MissingRow :=
  rows.filterMap fun row =>
    let remaining := p.subtract layer row
    if remaining.mask == 0 then none else some remaining

private theorem source_eq (a : preservedPhase) (c e : Fin 40320) :
    rowIndex (readRow (fresh a).corner c.val).toNat (readRow (fresh a).edge e.val).toNat =
      (fastRowPull a⁻¹).sourceRow c e := by
  simp only [rowIndex, fresh, codes, rankBytes_read, RowPull.sourceRow, fastRowPull,
    inv_inv, buildRankArray, Vector.getElem_ofFn, Fin.eta, Nat.mul_one]

private theorem fastMask_eq (a : preservedPhase) (bits : UInt16) :
    (fastRowPull a⁻¹).bits bits = permuteRow (denseMiddleStep a) (bits &&& 4095).toNat := by
  have hb : (bits &&& (4095 : UInt16)).toNat < 4096 :=
    UInt16.and_lt_add_one (by decide : (4095 : UInt16) ≠ -1)
  let table := (fastRowPull a⁻¹).mask
  change table[(bits &&& 4095).toNat]! = _
  rw [getElem!_pos table _ hb]
  simp only [table, fastRowPull, inv_inv, Vector.getElem_ofFn, Fin.eta]

theorem mask_eq (a : preservedPhase) (bits : UInt16) :
    readRow (fresh a).mask (bits &&& 4095).toNat = (fastRowPull a⁻¹).bits bits := by
  have hb : (bits &&& (4095 : UInt16)).toNat < 4096 :=
    UInt16.and_lt_add_one (by decide : (4095 : UInt16) ≠ -1)
  exact (maskBytes_read a ⟨_, hb⟩).trans (fastMask_eq a bits).symm

theorem fresh_subtract_eq (a : preservedPhase) (layer : ByteArray) (row : MissingRow) :
    (fresh a).subtract layer row = subtractRow layer (rowPull a⁻¹) row := by
  let source := (fastRowPull a⁻¹).sourceRow row.corner row.edge
  let t (i : Nat) := readRow (fresh a).mask (readRow layer i &&& 4095).toNat
  have hsource := congrArg t (source_eq a row.corner row.edge)
  have hcovered := hsource.trans (mask_eq a (readRow layer source))
  calc
    _ = subtractRow layer (fastRowPull a⁻¹) row :=
      congrArg (fun bits : UInt16 => { row with mask := row.mask &&& (bits ^^^ 4095) }) hcovered
    _ = _ := congrArg (fun p => subtractRow layer p row) (fastRowPull_eq a⁻¹)

theorem fresh_subtractRows_eq (a : preservedPhase) (layer : ByteArray) (rows : Array MissingRow) :
    (fresh a).subtractRows layer rows = CosetBitmap.subtractRows layer (rowPull a⁻¹) rows := by
  simp only [Pull.subtractRows, CosetBitmap.subtractRows, fresh_subtract_eq]

structure TableMemo {K V : Type} [BEq K] [Hashable K] (build : K → V) where
  data : Std.HashMap K V
  valid : ∀ k v, data[k]? = some v → v = build k

def TableMemo.empty {K V : Type} [BEq K] [Hashable K] (build : K → V) : TableMemo build :=
  ⟨{}, by simp⟩

def TableMemo.get {K V : Type} [BEq K] [LawfulBEq K] [Hashable K] {build : K → V}
    (memo : TableMemo build) (key : K) : {v : V // v = build key} × TableMemo build :=
  match h : memo.data[key]? with
  | some v => (⟨v, memo.valid key v h⟩, memo)
  | none =>
    let value := build key
    (⟨value, rfl⟩, ⟨memo.data.insert key value, by
      intro k v hv
      rw [Std.HashMap.getElem?_insert] at hv
      split at hv
      · rename_i hk
        obtain rfl := beq_iff_eq.mp hk
        exact (Option.some.inj hv).symm
      · exact memo.valid k v hv⟩)

structure Memo where
  ranks : TableMemo rankBytes
  masks : TableMemo maskBytes

def Memo.empty : Memo := ⟨TableMemo.empty rankBytes, TableMemo.empty maskBytes⟩

def Memo.get (memo : Memo) (a : preservedPhase) : {p : Pull // p = fresh a} × Memo :=
  let k := codes a
  let (corner, ranks) := memo.ranks.get k.corner
  let (edge, ranks) := ranks.get k.edge
  let (mask, masks) := memo.masks.get k.mask
  (⟨⟨corner.val, edge.val, mask.val⟩, by simp only [corner.property, edge.property, mask.property, fresh, k]⟩,
    ⟨ranks, masks⟩)

end FactoredPull
end Rubik.Cube.Odd.HTM
