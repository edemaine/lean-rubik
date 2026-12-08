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
