module

public import Rubik.Slotnet61LookaheadJoint
public import Rubik.PackedBitRows
import Mathlib.Tactic

/-! Count the suffix events for a biased coarse-mask distribution. Each bit
plane of the histogram selects the same mask ordinals in all palette blocks. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network Finset

def filteredTailPlane (acts : List Nat) (stage : Nat) (complement : Bool) (mask : Nat) :
    Nat :=
  let data := acts[stage]?.getD 0
  let restriction := spreadRows coarseSecondSize paletteSize mask
  (data ^^^ (if complement then 2 ^ secondPacketSize - 1 else 0)) &&& restriction

theorem filteredTailPlane_testBit (acts : List Nat) (stage : Nat) (complement : Bool)
    (mask : Nat) (z : Fin paletteSize) (x : CoarseTail) :
    (filteredTailPlane acts stage complement mask).testBit (secondLanes (z, x)).val =
      (mask.testBit x.val && ((acts[stage]?.getD 0).testBit (secondLanes (z, x)).val ^^
        complement)) := by
  have hl : (secondLanes (z, x)).val < secondPacketSize := (secondLanes (z, x)).isLt
  unfold filteredTailPlane
  simp only [Nat.testBit_and, Nat.testBit_xor]
  have h : (spreadRows coarseSecondSize paletteSize mask).testBit (secondLanes (z, x)).val =
      mask.testBit x.val := by
    change (spreadRows coarseSecondSize paletteSize mask).testBit
      (x.val + coarseSecondSize * z.val) = mask.testBit x.val
    rw [Nat.add_comm]
    exact spreadRows_testBit _ _ _ z.val x.val z.isLt x.isLt
  rw [h, Bool.and_comm]
  cases complement <;> simp [Nat.testBit_two_pow_sub_one, hl]

def tailPlaneCount (acts : Fin paletteSize → List Nat) (stage : Nat)
    (complement : Bool) (mask : Nat) : Nat :=
  packetTotal secondPacketSize (fun j => [filteredTailPlane (acts j) stage complement mask]) 0 false

theorem JointTable.tailPlaneCount_eq (p : JointTable) (stage : Nat) (complement : Bool)
    (mask : Nat) :
    tailPlaneCount p.second stage complement mask =
      ∑ x : CoarseTail, if mask.testBit x.val then p.tailCount stage complement x else 0 := by
  let event : CoarseTail × TailPalettes → Bool := fun (x, a) =>
    mask.testBit x.val && packetEvent p.second stage complement (reorderSecond.symm (x, a))
  have h (k : SecondKey) :
      packetEvent (fun j => [filteredTailPlane (p.second j) stage complement mask]) 0 false k =
        event (reorderSecond k) := by
    obtain ⟨⟨x, a⟩, rfl⟩ := reorderSecond.symm.surjective k
    rw [Equiv.apply_symm_apply]
    simp only [packetEvent, reorderSecond, Equiv.coe_fn_symm_mk, event,
      List.getElem?_cons_zero, Option.getD_some, Bool.xor_false]
    exact filteredTailPlane_testBit _ _ _ _ a.2 x
  unfold tailPlaneCount
  rw [packetTotal_eq (by decide)]
  simp only [h]
  rw [filter_card_equiv reorderSecond event, card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change (∑ a : TailPalettes, if mask.testBit x.val &&
      packetEvent p.second stage complement (reorderSecond.symm (x, a)) then 1 else 0) = _
  cases hm : mask.testBit x.val
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, sum_const_zero]
  · simp only [Bool.true_and, ↓reduceIte, JointTable.tailCount, card_filter]

def weightedTailCount {bits : Nat} (acts : Fin paletteSize → List Nat) (stage : Nat)
    (complement : Bool) (planes : Fin bits → Nat) : Nat :=
  ∑ b : Fin bits, 2 ^ b.val * tailPlaneCount acts stage complement (planes b)

theorem JointTable.weightedTailCount_eq {bits : Nat} (p : JointTable) (stage : Nat)
    (complement : Bool) (planes : Fin bits → Nat) (mass : CoarseTail → Nat)
    (h : ∀ x, mass x = ∑ b : Fin bits, if (planes b).testBit x.val then 2 ^ b.val else 0) :
    weightedTailCount p.second stage complement planes =
      ∑ x : CoarseTail, mass x * p.tailCount stage complement x := by
  simp only [weightedTailCount, p.tailPlaneCount_eq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [h, sum_mul]
  apply sum_congr rfl
  intro b _
  cases (planes b).testBit x.val <;> simp

def weightedTailPacket {bits : Nat} (acts : List Nat) (stage : Nat)
    (complement : Bool) (planes : Fin bits → Nat) : Nat :=
  ∑ b : Fin bits, 2 ^ b.val *
    packetBranchCount secondPacketSize (filteredTailPlane acts stage complement (planes b)) false

theorem weightedTailCount_by_packets {bits : Nat} (acts : Fin paletteSize → List Nat)
    (stage : Nat) (complement : Bool) (planes : Fin bits → Nat) :
    weightedTailCount acts stage complement planes =
      ∑ j : Fin paletteSize, weightedTailPacket (acts j) stage complement planes := by
  unfold weightedTailCount tailPlaneCount packetTotal weightedTailPacket
  simp only [List.getElem?_cons_zero, Option.getD_some, mul_sum]
  exact sum_comm

end Rubik.Cube.Slotnet61.Lookahead
