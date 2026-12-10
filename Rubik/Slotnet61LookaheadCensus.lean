module

public import Rubik.Slotnet61LookaheadTable
public import Rubik.Slotnet61LookaheadFinisherCircuit
import Mathlib.Tactic

/-! Order the checked rows by palette once. Each rare-branch total is then a
column sum of the measured rows. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset

namespace Census

/-- Translate requests on the second part of a word to indices in the full word. -/
def shiftRequests (offset : Nat) (requests : List (Nat × Bool)) : List (Nat × Bool) :=
  requests.map fun (i, flip) => (offset + i, flip)

/-- Counts for concatenated words are concatenated counts with shifted indices. -/
theorem measurements_append {width offset : Nat} {front back : List Nat}
    {left right : List (Nat × Bool)} (len : front.length = offset)
    (bounded : left.all (fun request => request.1 < offset) = true) :
    Finisher.measurements width (left ++ shiftRequests offset right) (front ++ back) =
      Finisher.measurements width left front ++ Finisher.measurements width right back := by
  unfold Finisher.measurements shiftRequests
  rw [List.map_append, List.map_map]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro request mem
    obtain ⟨i, flip⟩ := request
    have hi : i < front.length := by
      rw [len]
      exact of_decide_eq_true (List.all_eq_true.mp bounded _ mem)
    simp only [List.getElem?_append_left hi]
  · apply List.map_congr_left
    intro request _
    obtain ⟨i, flip⟩ := request
    have hi : front.length ≤ offset + i := by omega
    simp only [Function.comp_def, List.getElem?_append_right hi, len, Nat.add_sub_cancel_left]

theorem measurements_append_eq {width offset : Nat} {front back : List Nat}
    {left right : List (Nat × Bool)} {leftCounts rightCounts : List Nat}
    (len : front.length = offset) (bounded : left.all (fun request => request.1 < offset) = true)
    (hl : Finisher.measurements width left front = leftCounts)
    (hr : Finisher.measurements width right back = rightCounts) :
    Finisher.measurements width (left ++ shiftRequests offset right) (front ++ back) =
      leftCounts ++ rightCounts :=
  (measurements_append len bounded).trans (congrArg₂ List.append hl hr)

theorem measurements_three_eq {width a b : Nat} {front middle back : List Nat}
    {left mid right : List (Nat × Bool)} {leftCounts midCounts rightCounts : List Nat}
    (frontLen : front.length = a) (middleLen : middle.length = b)
    (leftBound : left.all (fun request => request.1 < a) = true)
    (midBound : mid.all (fun request => request.1 < b) = true)
    (hl : Finisher.measurements width left front = leftCounts)
    (hm : Finisher.measurements width mid middle = midCounts)
    (hr : Finisher.measurements width right back = rightCounts) :
    Finisher.measurements width (left ++ shiftRequests a (mid ++ shiftRequests b right))
      ((front ++ middle) ++ back) = leftCounts ++ (midCounts ++ rightCounts) := by
  rw [List.append_assoc]
  exact measurements_append_eq frontLen leftBound hl (measurements_append_eq middleLen midBound hm hr)

/-- Evaluate a plane once before counting its residue classes. -/
def strictMeasurements (width : Nat) (requests : List (Nat × Bool)) (acts : List Nat) : List Nat :=
  requests.map fun (i, flip) =>
    Rubik.PackedDigits.forceNat (acts[i]?.getD 0) fun bits => packetBranchCount width bits flip

theorem strictMeasurements_eq (width : Nat) (requests : List (Nat × Bool)) (acts : List Nat) :
    strictMeasurements width requests acts = Finisher.measurements width requests acts := by
  simp [strictMeasurements, Finisher.measurements, Rubik.PackedDigits.forceNat_eq]

/-- A checked route and its branch counts for one palette. -/
structure Row (valid : Fin paletteSize → List Nat → Prop)
    (size : Nat) (requests : List (Nat × Bool)) where
  palette : Fin paletteSize
  acts : List Nat
  counts : List Nat
  checked : valid palette acts
  measured : Finisher.measurements size requests acts = counts

theorem measure_cons {size stage count : Nat} {flip : Bool}
    {requests : List (Nat × Bool)} {acts counts : List Nat}
    (head : packetBranchCount size (acts[stage]?.getD 0) flip = count)
    (tail : Finisher.measurements size requests acts = counts) :
    Finisher.measurements size ((stage, flip) :: requests) acts = count :: counts :=
  congrArg₂ List.cons head tail

variable {valid : Fin paletteSize → List Nat → Prop}
  {size : Nat} {requests : List (Nat × Bool)}

def lookup (rows : List (Row valid size requests)) (len : rows.length = paletteSize)
    (j : Fin paletteSize) : Row valid size requests :=
  rows[j.val]'(j.isLt.trans_eq len.symm)

theorem lookup_palette (rows : List (Row valid size requests)) (len : rows.length = paletteSize)
    (order : rows.map (fun row => row.palette.val) = List.range paletteSize) (j : Fin paletteSize) :
    (lookup rows len j).palette = j := by
  apply Fin.ext
  have hmap : j.val < (rows.map (fun row => row.palette.val)).length := by simp [len]
  have hrange : j.val < (List.range paletteSize).length := by simp
  have h := congrArg (fun ns : List Nat => ns[j.val]?.getD 0) order
  change ((rows.map (fun row => row.palette.val))[j.val]?.getD 0) =
    ((List.range paletteSize)[j.val]?.getD 0) at h
  rw [List.getElem?_eq_getElem hmap, List.getElem?_eq_getElem hrange,
    Option.getD_some, Option.getD_some, List.getElem_map, List.getElem_range] at h
  exact h

theorem lookup_valid (rows : List (Row valid size requests)) (len : rows.length = paletteSize)
    (order : rows.map (fun row => row.palette.val) = List.range paletteSize) (j : Fin paletteSize) :
    valid j (lookup rows len j).acts := by
  have h := (lookup rows len j).checked
  rwa [lookup_palette rows len order j] at h

theorem total_eq (rows : List (Row valid size requests)) (len : rows.length = paletteSize)
    (position : Nat) {stage : Nat} {flip : Bool} (request : requests[position]? = some (stage, flip)) :
    packetTotal size (fun j => (lookup rows len j).acts) stage flip =
      ∑ j : Fin paletteSize, ((lookup rows len j).counts[position]?).getD 0 := by
  unfold packetTotal
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg (fun ns : List Nat => ns[position]?.getD 0) (lookup rows len j).measured
  simpa only [Finisher.measurements, List.getElem?_map, request, Option.map_some,
    Option.getD_some] using h

end Census

end Rubik.Cube.Slotnet61.Lookahead
