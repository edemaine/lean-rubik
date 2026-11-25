module

public import Rubik.OddHTMKernelFixedEdgeRows
import Mathlib.Tactic

/-! Relate the recorded bitmap and twist computations to the fixed-point counts. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network

theorem edgeFixed_record (i : Fin 16) (e : ValidEdgeKey) :
    EdgeFixed (axialSlot i)⁻¹ e ↔ axialRecords[i.val].edge e.1.val e.2.val = (e.1.val, e.2.val) := by
  change (axialPrepare (coverView (axialSlot i).val⁻¹⁻¹) e.1.val).key e.2.val = _ ↔ _
  rw [inv_inv, axialRecord_edge_eq]

def fixedEdgeCount (i : Fin 16) (m : EdgeMask) : Nat := countBytes 512 (fixedEdgeRow axialRecords[i.val] m)

def countedEdgesFor (i : Fin 16) : Nat := (coverMiddleMasks.toList.map (fixedEdgeCount i)).sum

private noncomputable def fixedEdgeKeysEquiv (i : Fin 16) :
    {e : ValidEdgeKey // EdgeEligible e ∧ EdgeFixed (axialSlot i)⁻¹ e} ≃
      Σ m : ↥middleMasks.toFinset, {f : Fin 4096 // (fixedEdgeRow axialRecords[i.val] m.val).testBit f.val = true} where
  toFun e := ⟨e.val.1, ⟨e.val.2.val.toFin, (fixedEdgeRow_testBit _ _ _).mpr
    ⟨List.mem_toFinset.mp e.val.2.property, (edgeEligible_iff_selected e.val).mp e.property.1,
      (edgeFixed_record i e.val).mp e.property.2⟩⟩⟩
  invFun p := by
    let f : EdgeMask := BitVec.ofFin p.2.val
    have conditions := (fixedEdgeRow_testBit axialRecords[i.val] p.1.val f).mp
      (show (fixedEdgeRow axialRecords[i.val] p.1.val).testBit f.toNat = true from p.2.property)
    let e : ValidEdgeKey := (p.1, ⟨f, List.mem_toFinset.mpr conditions.1⟩)
    exact ⟨e, (edgeEligible_iff_selected e).mpr conditions.2.1, (edgeFixed_record i e).mpr conditions.2.2⟩
  left_inv := fun _ => Subtype.ext (Prod.ext rfl (Subtype.ext rfl))
  right_inv := by rintro ⟨m, f⟩; rfl

theorem countedEdgesFor_eq (i : Fin 16) :
    Nat.card {e : ValidEdgeKey // EdgeEligible e ∧ EdgeFixed (axialSlot i)⁻¹ e} = countedEdgesFor i := by
  rw [Nat.card_congr (fixedEdgeKeysEquiv i), Nat.card_sigma]
  simp_rw [card_setBits, ← countBytes_eq 512]
  change (∑ m : ↥middleMasks.toFinset, fixedEdgeCount i m.val) =
    (coverMiddleMasks.toList.map (fixedEdgeCount i)).sum
  rw [Finset.sum_coe_sort middleMasks.toFinset (fixedEdgeCount i),
    List.sum_toFinset _ middleMasks_nodup, ← coverMiddleMasks_eq]

theorem twistFixed_record (i : Fin 16) (t : TwistKey) :
    TwistFixed (axialSlot i)⁻¹ t ↔ axialRecords[i.val].twist t = t := by
  change (axialJobView (axialSlot i).val⁻¹⁻¹).twist (extendTwists t) = t ↔ _
  rw [inv_inv, axialRecord_twist_eq]

def twistFixedCheck (r : AxialRecord) (t : TwistKey) : Bool :=
  (List.finRange 7).all fun i => r.twist t i == t i

theorem twistFixedCheck_spec (r : AxialRecord) (t : TwistKey) : twistFixedCheck r t = true ↔ r.twist t = t := by
  simp only [twistFixedCheck, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  exact ⟨funext, congrFun⟩

def countedTwistsFor (i : Fin 16) : Nat := (twistVectors 7).countP (twistFixedCheck axialRecords[i.val])

private theorem twistRoster_nodup (n : Nat) : (twistVectors n).Nodup := by
  induction n with
  | zero => simp [twistVectors]
  | succ n ih =>
    rw [twistVectors, List.nodup_flatMap]
    constructor
    · intro b _
      apply ih.map
      intro f g h
      exact congrArg Fin.tail h
    · have hd : ([0, 1, 2] : List CornerTwist).Nodup := by decide
      exact hd.imp fun {a b} hab f hfa hfb => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hfa
        obtain ⟨v, _, he⟩ := List.mem_map.mp hfb
        exact hab ((by simpa only [Fin.cons_zero] using congrFun he 0 : b = a).symm)

theorem countedTwistsFor_eq (i : Fin 16) :
    Nat.card {t : TwistKey // TwistFixed (axialSlot i)⁻¹ t} = countedTwistsFor i := by
  classical
  let xs := (twistVectors 7).filter (twistFixedCheck axialRecords[i.val])
  have hn : xs.Nodup := (twistRoster_nodup 7).filter _
  have hmem (t : TwistKey) : t ∈ xs.toFinset ↔ TwistFixed (axialSlot i)⁻¹ t := by
    simp only [xs, List.mem_toFinset, List.mem_filter, twistFixedCheck_spec, twistFixed_record,
      mem_twistVectors, true_and]
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype _ hmem, List.toFinset_card_of_nodup hn]
  exact (List.countP_eq_length_filter).symm

theorem canonicalJobs_card_eq_counted :
    canonicalJobs.card * 16 = ∑ i : Fin 16, countedEdgesFor i * countedTwistsFor i := by
  classical
  rw [canonicalJobs_card_mul_eq_sum]
  let e := axialIndex.trans (Equiv.inv AxialSymmetry)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  change Nat.card (MulAction.fixedBy EligibleKey (axialSlot i)⁻¹) = _
  rw [card_fixedKeys, countedEdgesFor_eq, countedTwistsFor_eq]

end Rubik.Cube.Odd.HTM.KernelCover
