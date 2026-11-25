module

public import Rubik.OddHTMKernelAxialRoutes
import Mathlib.Tactic

/-! The recorded edge selection is invariant under the axial group. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network

set_option maxRecDepth 8192 in
private theorem listedFlips_even (a : Fin 16) :
    ((List.finRange 128).all fun b => ((completeFlips (128 * a.val + b.val)).cpop.toNat % 2 == 0)) = true := by
  fin_cases a <;> decide +kernel

theorem mem_flipMasks_iff_even (f : EdgeMask) : f ∈ flipMasks ↔ f.cpop.toNat % 2 = 0 := by
  refine ⟨?_, mem_flipMasks f⟩
  intro h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have hsmall := List.mem_range.mp hi
  let a : Fin 16 := ⟨i / 128, by omega⟩
  let b : Fin 128 := ⟨i % 128, by omega⟩
  have he : 128 * a.val + b.val = i := Nat.div_add_mod i 128
  have hrow := beq_iff_eq.mp (List.all_eq_true.mp (listedFlips_even a) b (List.mem_finRange b))
  rw [he] at hrow
  exact hrow

def maskedRow (m : EdgeMask) : Nat := rowAt 0 m &&& evenFlipsBits

def generatorInvariantCheck (g : Fin 3) (m : EdgeMask) : Bool :=
  let r := axialRecords[(generatorIndex g).val]
  maskedRow m == (applyRowsRoute 4096 1 generatorRoutes[g.val]
    (pullXor (r.adjust m).toNat (rowAt 0 (r.shuffle m)))) &&& evenFlipsBits

def generatorInvariantBlock (g : Fin 3) (chunk : Fin 15) : Bool :=
  (List.finRange 33).all fun i =>
    generatorInvariantCheck g coverMiddleMasks[(finProdFinEquiv (chunk, i)).val]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem generatorInvariantBlocks_checked (g : Fin 3) (chunk : Fin 15) :
    generatorInvariantBlock g chunk = true := by
  fin_cases g <;> fin_cases chunk <;> decide +kernel

private theorem exists_vector_index {n : Nat} (v : Vector EdgeMask n) {m : EdgeMask} (hm : m ∈ v.toList) :
    ∃ i : Fin n, v[i.val] = m := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  refine ⟨⟨i, by simpa using hi⟩, ?_⟩
  simpa only [Vector.getElem_toList] using he

theorem generatorInvariant_checked (g : Fin 3) {m : EdgeMask} (hm : m ∈ middleMasks) :
    generatorInvariantCheck g m = true := by
  rw [← coverMiddleMasks_eq] at hm
  obtain ⟨i, hi⟩ := exists_vector_index coverMiddleMasks hm
  let e := finProdFinEquiv (m := 15) (n := 33)
  let v := e.symm i
  let check (j : Fin 495) : Prop := generatorInvariantCheck g coverMiddleMasks[j.val] = true
  have he : e v = i := e.apply_symm_apply i
  have test := List.all_eq_true.mp (generatorInvariantBlocks_checked g v.1) v.2 (List.mem_finRange v.2)
  have checked : check (e v) := test
  have checked' : check i := he ▸ checked
  exact hi ▸ checked'

theorem generator_selected_eq (g : Fin 3) {m f : EdgeMask} (hm : m ∈ middleMasks) (hf : f ∈ flipMasks) :
    selected ((axialRecords[(generatorIndex g).val]).edge m f) = selected (m, f) := by
  let r := axialRecords[(generatorIndex g).val]
  have check := beq_iff_eq.mp (generatorInvariant_checked g hm)
  have atBit := congrArg (fun n : Nat => n.testBit f.toNat) check
  have he : evenFlipsBits.testBit f.toNat = true := by
    simp only [evenFlipsBits_testBit, (mem_flipMasks_iff_even f).mp hf, decide_true]
  change (maskedRow m).testBit f.toNat =
    ((applyRowsRoute 4096 1 generatorRoutes[g.val] (pullXor (r.adjust m).toNat (rowAt 0 (r.shuffle m))))
      &&& evenFlipsBits).testBit f.toNat at atBit
  simp only [maskedRow, Nat.testBit_and, he, Bool.and_true, generatorRoute_testBit] at atBit
  rw [pullXor_testBit _ _ _ (r.adjust m).isLt (r.shuffle f).isLt] at atBit
  simpa only [selected, AxialRecord.edge, BitVec.toNat_xor] using atBit.symm

private theorem generator_selected_inv (g : Fin 3) (k : ValidJobKey) :
    EdgeSelected ((generator g)⁻¹ • k) ↔ EdgeSelected k := by
  change selected (transportKey (generator g)⁻¹⁻¹ k).unpack.1 = true ↔ selected k.unpack.1 = true
  rw [inv_inv, transportKey_unpack]
  have h := generator_selected_eq g (List.mem_toFinset.mp k.1.property) (List.mem_toFinset.mp k.2.1.property)
  rw [axialRecord_edge_eq (generatorIndex g)] at h
  change selected ((axialPrepare (coverView (axialSlot (generatorIndex g)).val) k.1.val).key k.2.1.val) = true ↔
    selected (k.1.val, k.2.1.val) = true
  rw [h]

theorem edgeSelected_invariant (s : AxialSymmetry) (k : ValidJobKey) : EdgeSelected (s • k) ↔ EdgeSelected k := by
  have step (g : Fin 3) (a : ValidJobKey) : EdgeSelected (generator g • a) ↔ EdgeSelected a := by
    have h := generator_selected_inv g (generator g • a)
    rw [inv_smul_smul] at h
    exact h.symm
  have word (w : List (Fin 3)) (a : ValidJobKey) :
      EdgeSelected ((w.map generator).prod • a) ↔ EdgeSelected a := by
    induction w with
    | nil => simp
    | cons g gs ih =>
      rw [List.map_cons, List.prod_cons, mul_smul, step, ih]
  obtain ⟨i, rfl⟩ := axialSlot_surjective s
  rw [← generatorWord_product i]
  exact word _ k

theorem edgeEligible_iff_selected (e : ValidEdgeKey) :
    EdgeEligible e ↔ selected (e.1.val, e.2.val) = true := by
  let k : ValidJobKey := (e.1, e.2, fun _ => 0)
  change EdgeEligible (edgeOfJob k) ↔ EdgeSelected k
  rw [← eligible_iff_edgeEligible]
  refine ⟨?_, fun h => ⟨1, by rw [one_smul]; exact h⟩⟩
  rintro ⟨g, h⟩
  exact (edgeSelected_invariant g k).mp h

end Rubik.Cube.Odd.HTM.KernelCover
