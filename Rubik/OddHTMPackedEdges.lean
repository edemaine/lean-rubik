module

public import Rubik.OddHTMEdgeProjection
public import Rubik.NetworkColor
import Mathlib.Tactic

/-! Packed edge patterns for the finite symmetry-cover check. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

abbrev EdgeMask := BitVec 12

structure PackedEdges where
  x : EdgeMask
  y : EdgeMask
  z : EdgeMask
  flips : EdgeMask

def PackedEdges.family (p : PackedEdges) : Axis → EdgeMask
  | .x => p.x
  | .y => p.y
  | .z => p.z

def packFamily (p : EdgePattern) (a : Axis) : EdgeMask :=
  Network.pack fun i => (p i).1 == a

def packFlips (p : EdgePattern) : EdgeMask :=
  Network.pack fun i => (p i).2 != 0

def packEdges (p : EdgePattern) : PackedEdges :=
  ⟨packFamily p .x, packFamily p .y, packFamily p .z, packFlips p⟩

theorem packEdges_family (p : EdgePattern) (a : Axis) :
    (packEdges p).family a = packFamily p a := by cases a <;> rfl

@[simp] theorem packFamily_bit (p : EdgePattern) (a : Axis) (i : EdgeIndex) :
    (packFamily p a).getLsbD i.val = ((p i).1 == a) :=
  Network.getLsbD_pack _ i

@[simp] theorem packFlips_bit (p : EdgePattern) (i : EdgeIndex) :
    (packFlips p).getLsbD i.val = ((p i).2 != 0) :=
  Network.getLsbD_pack _ i

theorem packFamily_four (p : EdgePattern) (hp : p.Valid) (a : Axis) :
    (packFamily p a).cpop.toNat = 4 := by
  rw [packFamily, Network.cpop_pack]
  have h := hp.1 a
  rw [← Finset.sum_filter] at h
  simpa only [beq_iff_eq, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using h

theorem packFlips_even (p : EdgePattern) (hp : p.Valid) :
    (packFlips p).cpop.toNat % 2 = 0 := by
  have hsum : ((∑ i : EdgeIndex, if (p i).2 ≠ 0 then (1 : ℕ) else 0) : EdgeOrientation) =
      ∑ i, (p i).2 := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    generalize (p i).2 = a
    fin_cases a <;> rfl
  rw [hp.2] at hsum
  have hcount : (packFlips p).cpop.toNat = ∑ i : EdgeIndex, if (p i).2 ≠ 0 then (1 : ℕ) else 0 := by
    rw [packFlips, Network.cpop_pack, ← Finset.sum_filter]
    simp [bne_iff_ne]
  have he : (((packFlips p).cpop.toNat : ℕ) : EdgeOrientation) = 0 := by
    rw [hcount, Nat.cast_sum]
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hsum
  have hval := congrArg ZMod.val he
  simpa only [ZMod.val_natCast, ZMod.val_zero] using hval

theorem packFamilies_disjoint (p : EdgePattern) :
    packFamily p .x &&& packFamily p .y = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hx := packFamily_bit p .x ⟨i, hi⟩
  have hy := packFamily_bit p .y ⟨i, hi⟩
  rw [BitVec.getLsbD_and, hx, hy]
  cases (p ⟨i, hi⟩).1 <;> simp

theorem packFamilies_z (p : EdgePattern) :
    packFamily p .z = ~~~(packFamily p .x ||| packFamily p .y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hx := packFamily_bit p .x ⟨i, hi⟩
  have hy := packFamily_bit p .y ⟨i, hi⟩
  have hz := packFamily_bit p .z ⟨i, hi⟩
  rw [BitVec.getLsbD_not, BitVec.getLsbD_or, hx, hy, hz]
  simp only [hi, decide_true, Bool.true_and]
  cases (p ⟨i, hi⟩).1 <;> simp

def shuffleMask (pull : EdgeIndex → EdgeIndex) (m : EdgeMask) : EdgeMask :=
  Network.pack fun i => m.getLsbD (pull i).val

@[simp] theorem shuffleMask_bit (pull : EdgeIndex → EdgeIndex) (m : EdgeMask) (i : EdgeIndex) :
    (shuffleMask pull m).getLsbD i.val = m.getLsbD (pull i).val :=
  Network.getLsbD_pack _ i

def maskTable {n : ℕ} {A : Type} (f : BitVec n → A) : Array A :=
  Array.ofFn fun i : Fin (2 ^ n) => f (BitVec.ofFin i)

def maskLookup {n : ℕ} (a : Array (BitVec n)) (m : BitVec n) : BitVec n :=
  a[m.toNat]?.getD 0

theorem maskLookup_table {n : ℕ} (f : BitVec n → BitVec n) (m : BitVec n) :
    maskLookup (maskTable f) m = f m := by
  unfold maskLookup maskTable
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact m.isLt),
    Array.getElem_ofFn, Option.getD_some]
  rfl

def orientationBit : EdgeOrientation → Bool := fun b => b != 0

theorem orientationBit_add (a b : EdgeOrientation) :
    orientationBit (a + b) = (orientationBit a ^^ orientationBit b) := by
  fin_cases a <;> fin_cases b <;> decide

abbrev CoverKey := EdgeMask × EdgeMask

def EdgePattern.coverKey (p : EdgePattern) : CoverKey :=
  (packFamily p .y, packFlips p)

end Rubik.Cube.Odd.HTM
