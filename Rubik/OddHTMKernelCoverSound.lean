module

public import Rubik.OddHTMKernelCoverReplay
import Rubik.OddHTMAxialGroup
import Mathlib.Tactic

/-! Soundness of the packed edge-cover checks. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network

private theorem mask_or_zero (a : EdgeMask) : a ||| (0 : EdgeMask) = a := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem fastCoverAt_eq (x y : EdgeMask)
    (h : adjustmentCheck (~~~(x ||| y)) = true) : fastCoverAt x y = coverAt x y := by
  let z := ~~~(x ||| y)
  let p : PackedEdges := ⟨x,y,z,0⟩
  have h0 : coverPull 0 p = rowAt 0 y := by
    have hz0 : correction 0 p = 0 := by
      simp [correction, familyFlipMask, show rawSource 0 .x = false from rfl,
        show rawSource 0 .y = false from rfl, show rawSource 0 .z = false from rfl,
        show rawAdjustment 0 = 0 from rfl]
    rw [coverPull, hz0, show rawAxis 0 = .y from rfl]
    simp [pullXor, xorIndices, applyRowsRoute, PackedEdges.family, p]
  have h1 : coverPull 1 p = adjustedRow z := by
    rw [coverPull, correction, familyFlipMask]
    have h' : rawAxis 1 = .z := rfl
    simp only [h', PackedEdges.family, p, show rawSource 1 .x = true from rfl,
      show rawSource 1 .y = true from rfl, show rawSource 1 .z = false from rfl,
      Bool.false_eq_true, ite_true, ite_false, mask_or_zero]
    exact (by
      have he := beq_iff_eq.mp h
      change adjustedRow z = pullXor ((~~~z) ^^^ rawAdjustment 1).toNat (rowAt 1 z) at he
      rw [show ~~~z = x ||| y from BitVec.not_not] at he
      exact he.symm)
  have h2 : coverPull 2 p =
      pullXor ((x ||| z) ^^^ rawAdjustment 2).toNat (rowAt 2 x) := by
    rw [coverPull, correction, familyFlipMask]
    have h' : rawAxis 2 = .x := rfl
    simp only [h', PackedEdges.family, p, show rawSource 2 .x = true from rfl,
      show rawSource 2 .y = false from rfl, show rawSource 2 .z = true from rfl,
      Bool.false_eq_true, ite_true, ite_false, mask_or_zero]
  simp only [fastCoverAt, coverAt, ← h0, ← h1, ← h2, p, z]

set_option maxRecDepth 8192 in
private theorem rawAxis_eq (v : Fin 3) : rawAxis v = sourceFamily (orientation v) := by
  fin_cases v <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem rawSource_eq (v : Fin 3) (a : Axis) :
    rawSource v a = orientationBit (imageFlip (orientation v)⁻¹ (familyRepresentative a)) := by
  fin_cases v <;> cases a <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem rawPull_eq (v : Fin 3) (i : EdgeIndex) : rawPull v i = imagePiece (orientation v) i := by
  fin_cases v <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem rawAdjustment_eq (v : Fin 3) :
    shuffleMask (rawPull v) (rawAdjustment v) = (coverView (orientation v)).slotFlip := by
  fin_cases v <;> decide +kernel

private theorem orientation_mem_symmetries (v : Fin 3) : orientation v ∈ symmetries := by
  fin_cases v
  · exact List.mem_of_mem_filter identity_mem_axialSymmetries
  · exact axisCycle_mem
  · exact symmetries_inv axisCycle_mem

private theorem shuffleMask_xor (f : EdgeIndex → EdgeIndex) (a b : EdgeMask) :
    shuffleMask f (a ^^^ b) = shuffleMask f a ^^^ shuffleMask f b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : EdgeIndex := ⟨j,hj⟩
  change (shuffleMask f (a ^^^ b)).getLsbD i.val = (shuffleMask f a ^^^ shuffleMask f b).getLsbD i.val
  simp only [shuffleMask_bit, BitVec.getLsbD_xor]

private theorem view_key (v : Fin 3) (p : PackedEdges) (f : EdgeMask) :
    ((coverView (orientation v)).prepare p).key f =
      (shuffleMask (rawPull v) (p.family (rawAxis v)),
        shuffleMask (rawPull v) (f ^^^ correction v p)) := by
  have hp : rawPull v = imagePiece (orientation v) := funext (rawPull_eq v)
  have hs : rawSource v = fun a => orientationBit (imageFlip (orientation v)⁻¹ (familyRepresentative a)) :=
    funext (rawSource_eq v)
  have ha := rawAdjustment_eq v
  simp only [CoverView.prepare, PreparedCoverView.key, coverView, maskLookup_table,
    correction, rawAxis_eq, hp, hs, shuffleMask_xor]
  rw [hp, coverView] at ha
  rw [ha]

set_option maxRecDepth 8192 in
theorem coverMiddleMasks_eq : coverMiddleMasks.toList = middleMasks := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem routeBounds_checked (v : Fin 3) :
    (coverRoutes[v.val].all fun r => r.valid && decide (r.lower <<< r.distance < 2 ^ 4096)) = true := by
  fin_cases v <;> decide +kernel

private theorem ofNat_mask (m : EdgeMask) : BitVec.ofNat 12 m.toNat = m := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m.isLt]

private theorem routeIndex_eq (v : Fin 3) (f : EdgeMask)
    (h : ∀ a, pullRouteCheck v a = true) :
    routeIndex coverRoutes[v.val] f.toNat = (shuffleMask (rawPull v) f).toNat := by
  let a : Fin 32 := ⟨f.toNat / 128, by have := f.isLt; omega⟩
  let b : Fin 128 := ⟨f.toNat % 128, by omega⟩
  have he := beq_iff_eq.mp (List.all_eq_true.mp (h a) b (List.mem_finRange b))
  have hpos : 128 * a.val + b.val = f.toNat := Nat.div_add_mod _ _
  simpa only [hpos, ofNat_mask] using he

private theorem rotatedRow_bit (v : Fin 3) (m f : EdgeMask)
    (hr : ∀ a, pullRouteCheck v a = true)
    (hm : rowCheck v m = true) :
    (rowAt v m).testBit f.toNat =
      selected (shuffleMask (rawPull v) m, shuffleMask (rawPull v) f) := by
  have hu := beq_iff_eq.mp hm
  change rowAt v m = applyRowsRoute 4096 1 coverRoutes[v.val]
    (rowAt 0 (shuffleMask (rawPull v) m)) at hu
  have hb (s : BitRouteStage) (hs : s ∈ coverRoutes[v.val]) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (routeBounds_checked v) s hs)
  have he := applyRowsRoute_testBit 4096 1 coverRoutes[v.val]
    (fun s hs => (hb s hs).1) (fun s hs => of_decide_eq_true (hb s hs).2)
    (rowAt 0 (shuffleMask (rawPull v) m)) 0 f.toNat (by decide) f.isLt
  rw [hu, selected, ← routeIndex_eq v f hr]
  simpa only [Nat.mul_zero, Nat.zero_add] using he

private theorem coverPull_bit (v : Fin 3) (p : PackedEdges) (f : EdgeMask)
    (hr : ∀ a, pullRouteCheck v a = true) (hm : rowCheck v (p.family (rawAxis v)) = true) :
    (coverPull v p).testBit f.toNat = selected (((coverView (orientation v)).prepare p).key f) := by
  rw [coverPull, pullXor_testBit _ _ _ (correction v p).isLt f.isLt,
    ← BitVec.toNat_xor, rotatedRow_bit v _ _ hr hm, view_key]

private def computedEven : Nat :=
  packRows 1 ((List.finRange 4096).map fun i =>
    if (BitVec.ofNat 12 i.val).cpop.toNat % 2 = 0 then 1 else 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem evenFlipsBits_eq : evenFlipsBits = computedEven := by
  decide +kernel

theorem evenFlipsBits_testBit (f : EdgeMask) :
    evenFlipsBits.testBit f.toNat = decide (f.cpop.toNat % 2 = 0) := by
  have hm : (List.finRange 4096)[f.toNat]? = some ⟨f.toNat, f.isLt⟩ := by
    simp [f.isLt]
  have ht := packRows_testBit 1
    ((List.finRange 4096).map fun i =>
      if (BitVec.ofNat 12 i.val).cpop.toNat % 2 = 0 then 1 else 0) f.toNat 0 (by decide)
  rw [evenFlipsBits_eq, computedEven]
  simp only [one_mul, Nat.add_zero, List.getElem?_map, hm, Option.map_some, Option.getD_some,
    ofNat_mask] at ht
  by_cases hf : f.cpop.toNat % 2 = 0 <;> simpa [hf] using ht

private theorem evenFlipsBits_true (f : EdgeMask) (hf : f.cpop.toNat % 2 = 0) :
    evenFlipsBits.testBit f.toNat = true := by
  simp only [evenFlipsBits_testBit, hf, decide_true]

private theorem exists_coverIndex {m : EdgeMask} (hm : m ∈ middleMasks) :
    ∃ i : Fin 495, coverMiddleMasks[i.val] = m := by
  rw [← coverMiddleMasks_eq] at hm
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  have hp : i < 495 := by simpa using hi
  exact ⟨⟨i,hp⟩, by simpa using he⟩

theorem covers_of_verify
    (hr : ∀ v a, pullRouteCheck v a = true)
    (hm : ∀ v m, m.cpop.toNat = 4 → rowCheck v m = true)
    (ha : ∀ m, m.cpop.toNat = 4 → adjustmentCheck m = true)
    (hc : ∀ i, coverCheck i = true) (p : EdgePattern) (hp : p.Valid) :
    ∃ (s : PositionPerm) (hs : s ∈ symmetries),
      selected (reorientEdgePattern s hs p).coverKey = true := by
  let x := packFamily p .x
  let y := packFamily p .y
  let f := packFlips p
  let z := ~~~(x ||| y)
  let target : PackedEdges := ⟨x,y,z,0⟩
  obtain ⟨i, hi⟩ := exists_coverIndex (mem_middleMasks x (packFamily_four p hp .x))
  obtain ⟨j, hj⟩ := exists_coverIndex (mem_middleMasks y (packFamily_four p hp .y))
  have hxy : x &&& y = 0 := packFamilies_disjoint p
  have hz : packFamily p .z = z := packFamilies_z p
  have htarget (a : Axis) : target.family a = packFamily p a := by
    cases a
    · rfl
    · rfl
    · exact hz.symm
  have hv := List.all_eq_true.mp (hc i) j (List.mem_finRange j)
  have hza : z.cpop.toNat = 4 := hz ▸ packFamily_four p hp .z
  rw [hi, hj, fastCoverAt_eq x y (ha z hza), coverAt, hxy, beq_self_eq_true, ite_eq_left rfl] at hv
  have he := congrArg (fun b : Nat => b.testBit f.toNat) (beq_iff_eq.mp hv)
  have hEven := evenFlipsBits_true f (packFlips_even p hp)
  simp only [Nat.testBit_and, hEven, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at he
  have hs (v : Fin 3) (hh : (coverPull v target).testBit f.toNat = true) :
      ∃ (s : PositionPerm) (hs : s ∈ symmetries),
        selected (reorientEdgePattern s hs p).coverKey = true := by
    let s := orientation v
    let hsym := orientation_mem_symmetries v
    have hc' : (target.family (rawAxis v)).cpop.toNat = 4 := by
      rw [htarget]
      exact packFamily_four p hp _
    have hf := (coverPull_bit v target f (hr v) (hm _ _ hc')).symm.trans hh
    have ha : (coverView s).prepare (packEdges p) = (coverView s).prepare target := by
      unfold packEdges
      change (coverView s).prepare ⟨x,y,packFamily p .z,packFlips p⟩ = _
      rw [hz]
      rfl
    exact ⟨s, hsym, by rw [← coverView_correct s hsym p, ha]; exact hf⟩
  rcases he with (h | h) | h
  · exact hs 0 h
  · exact hs 1 h
  · exact hs 2 h

private theorem chunk_masks (m : EdgeMask) :
    ∃ (a : Fin 32) (b : Fin 128), BitVec.ofNat 12 (128 * a.val + b.val) = m := by
  let a : Fin 32 := ⟨m.toNat / 128, by have := m.isLt; omega⟩
  let b : Fin 128 := ⟨m.toNat % 128, by omega⟩
  have hpos : 128 * a.val + b.val = m.toNat := Nat.div_add_mod _ _
  exact ⟨a, b, hpos.symm ▸ ofNat_mask m⟩

theorem covers_of_chunk_checks
    (hchunks : ∀ q, coverChunk q = true)
    (hcovers : ∀ i, coverCheck i = true) (p : EdgePattern) (hp : p.Valid) :
    ∃ (s : PositionPerm) (hs : s ∈ symmetries),
      selected (reorientEdgePattern s hs p).coverKey = true := by
  have hc (v : Fin 3) (a : Fin 32) :
      (pullRouteCheck v a && viewRowsChunk v a &&
        if v = 1 then adjustmentsChunk a else true) = true := by
    have he := hchunks (finProdFinEquiv (v,a))
    simpa only [coverChunk, Equiv.symm_apply_apply] using he
  apply covers_of_verify _ _ _ hcovers p hp
  · intro v a
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hc v a)).1).1
  · intro v m hm
    obtain ⟨a, b, he⟩ := chunk_masks m
    have hr := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hc v a)).1).2
    have hb := List.all_eq_true.mp hr b (List.mem_finRange b)
    simpa only [he, ite_eq_left hm] using hb
  · intro m hm
    obtain ⟨a, b, he⟩ := chunk_masks m
    have hr := (Bool.and_eq_true_iff.mp (hc 1 a)).2
    have hb := List.all_eq_true.mp (show adjustmentsChunk a = true from hr) b (List.mem_finRange b)
    simpa only [he, ite_eq_left hm] using hb

end Rubik.Cube.Odd.HTM.KernelCover
