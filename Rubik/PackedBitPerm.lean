module

public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! Bit permutations on packed reachability sets. Each layer exchanges
disjoint pairs of bits at a fixed distance. -/

@[expose] public section

namespace Rubik.PackedBitPerm

/-- The mask selects the lower endpoint of each exchanged pair. -/
structure Layer where
  distance : Nat
  lower : Nat

def Layer.valid (s : Layer) : Prop :=
  s.lower &&& (s.lower <<< s.distance) = 0

def Layer.source (s : Layer) (i : Nat) : Nat :=
  if s.lower.testBit i then i + s.distance
  else if i ≥ s.distance && s.lower.testBit (i - s.distance) then i - s.distance
  else i

def Layer.apply (s : Layer) (bits : Nat) : Nat :=
  let flips := (bits ^^^ (bits >>> s.distance)) &&& s.lower
  bits ^^^ flips ^^^ (flips <<< s.distance)

theorem Layer.testBit_apply (s : Layer) (valid : s.valid) (bits i : Nat) :
    (s.apply bits).testBit i = bits.testBit (s.source i) := by
  have hd := congrArg (fun x => Nat.testBit x i) valid
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at hd
  unfold Layer.apply Layer.source
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : s.distance ≤ i
  · have hk : s.distance + (i - s.distance) = i := by omega
    simp only [hi, decide_true, Bool.true_and, hk, Nat.add_comm s.distance i] at hd ⊢
    cases hm : s.lower.testBit i <;> cases hl : s.lower.testBit (i - s.distance) <;>
      cases hx : bits.testBit i <;> cases hy : bits.testBit (i + s.distance) <;>
      cases hz : bits.testBit (i - s.distance) <;> simp_all
  · simp only [hi, decide_false, Bool.false_and, Bool.xor_false, Bool.false_eq_true, ite_false]
    rw [Nat.add_comm s.distance i]
    cases hm : s.lower.testBit i <;> cases hx : bits.testBit i <;>
      cases hy : bits.testBit (i + s.distance) <;> simp_all

/-- List order runs from the outermost lookup to the innermost lookup. -/
def apply : List Layer → Nat → Nat
  | [], bits => bits
  | s :: rest, bits => s.apply (apply rest bits)

def source : List Layer → Nat → Nat
  | [], i => i
  | s :: rest, i => source rest (s.source i)

theorem testBit_apply (ss : List Layer) (hv : ∀ s ∈ ss, s.valid) (bits i : Nat) :
    (apply ss bits).testBit i = bits.testBit (source ss i) := by
  induction ss generalizing i with
  | nil => rfl
  | cons s ss ih =>
    exact (s.testBit_apply (hv s List.mem_cons_self) _ _).trans
      (ih (fun t ht => hv t (List.mem_cons_of_mem _ ht)) _)

/-- Check a generated switch network against a specified source index on each
of the used lanes. The proof also checks that each layer's switches are disjoint. -/
def check (layers : List Layer) (width : Nat) (expected : Nat → Nat) : Bool :=
  layers.all (fun s => (s.lower &&& (s.lower <<< s.distance)) == 0) &&
    (List.range width).all fun i => source layers i == expected i

theorem check_sound (layers : List Layer) (width : Nat) (expected : Nat → Nat)
    (checked : check layers width expected = true) (bits i : Nat) (hi : i < width) :
    (apply layers bits).testBit i = bits.testBit (expected i) := by
  simp only [check, Bool.and_eq_true] at checked
  rw [testBit_apply layers (fun s hs => beq_iff_eq.mp (List.all_eq_true.mp checked.1 s hs))]
  exact congrArg bits.testBit
    (beq_iff_eq.mp (List.all_eq_true.mp checked.2 i (List.mem_range.mpr hi)))

/-- An upper endpoint cannot escape a bitmap of the stated width. -/
def Layer.within (s : Layer) (width : Nat) : Prop :=
  s.lower <<< s.distance < 2 ^ width

theorem Layer.source_lt (s : Layer) {width i : Nat} (h : s.within width) (hi : i < width) :
    s.source i < width := by
  unfold Layer.source
  by_cases hm : s.lower.testBit i = true
  · rw [ite_eq_left hm]
    by_contra! hn
    have hx : (s.lower <<< s.distance).testBit (i + s.distance) = true := by
      simp [Nat.testBit_shiftLeft, hm]
    have hp : 2 ^ width ≤ (2 : Nat) ^ (i + s.distance) :=
      Nat.pow_le_pow_right (by decide) hn
    have hz := Nat.testBit_lt_two_pow (show s.lower <<< s.distance < _ from h.trans_le hp)
    rw [hz] at hx
    cases hx
  · rw [ite_eq_right hm]
    split
    · omega
    · exact hi

theorem source_lt (ss : List Layer) {width i : Nat} (h : ∀ s ∈ ss, s.within width)
    (hi : i < width) : source ss i < width := by
  induction ss generalizing i with
  | nil => exact hi
  | cons s ss ih =>
    exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) (s.source_lt
      (h s List.mem_cons_self) hi)

/-- A switch network is correct if it transforms the bit planes of injective
lane labels as prescribed. This compares packed integers once per label bit. -/
theorem check_by_planes
    (ss : List Layer) (width depth : Nat)
    (label : Nat → Nat) (decoded : Nat → Nat)
    (injective : ∀ i j, i < width → j < width → label i = label j → i = j)
    (bounded : ∀ i < width, label i < 2 ^ depth)
    (targetBound : ∀ i < width, decoded i < width)
    (hv : ∀ s ∈ ss, s.valid) (hw : ∀ s ∈ ss, s.within width)
    (inputPlane expectedPlane : Nat → Nat)
    (inputSpec : ∀ k < depth, ∀ i < width, (inputPlane k).testBit i = (label i).testBit k)
    (expectedSpec : ∀ k < depth, ∀ i < width,
      (expectedPlane k).testBit i = (label (decoded i)).testBit k)
    (verified : (List.range depth).all (fun k => apply ss (inputPlane k) == expectedPlane k) = true)
    (bits i : Nat) (hi : i < width) :
    (apply ss bits).testBit i = bits.testBit (decoded i) := by
  have hs := source_lt ss hw hi
  have ht := targetBound i hi
  rw [testBit_apply ss hv]
  congr 1
  apply injective _ _ hs ht
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < depth
  · have he : apply ss (inputPlane k) = expectedPlane k :=
      beq_iff_eq.mp (List.all_eq_true.mp verified k (List.mem_range.mpr hk))
    have hb := congrArg (fun x => Nat.testBit x i) he
    rwa [testBit_apply ss hv, inputSpec k hk _ hs, expectedSpec k hk i hi] at hb
  · have hb : (2 : Nat) ^ depth ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((bounded _ hs).trans_le hb),
      Nat.testBit_lt_two_pow ((bounded _ ht).trans_le hb)]

theorem apply_append (ss ts : List Layer) (bits : Nat) :
    apply (ss ++ ts) bits = apply ss (apply ts bits) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, apply, ih]

end Rubik.PackedBitPerm
