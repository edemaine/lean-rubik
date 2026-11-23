module

public import Rubik.Word
public import Std.Data.HashSet.Lemmas
public import Init.Data.BitVec.Lemmas

/-! Finite certificates for selective permutation networks. -/

@[expose] public section

namespace Rubik.Network

/-- The configurations that a subsequence of the stages sends to the target. -/
def CanSolve {S : Type*} (stages : List (Equiv.Perm S)) (target x : S) : Prop :=
  ∃ steps : List (Equiv.Perm S), steps.Sublist stages ∧ Rubik.eval id steps x = target

variable {S : Type*} [BEq S] [LawfulBEq S] [Hashable S]

/-- Compute the covered inputs backwards, starting from the target.
At a stage, add the inverse image of every input covered by the remaining stages. -/
def coverage : List (Equiv.Perm S) → S → Std.HashSet S
  | [], target => (∅ : Std.HashSet S).insert target
  | p :: stages, target =>
    let tail := coverage stages target
    tail.insertMany (tail.toList.map p.symm)

theorem mem_coverage (stages : List (Equiv.Perm S)) (target x : S) :
    x ∈ coverage stages target ↔ CanSolve stages target x := by
  induction stages generalizing x with
  | nil =>
    simp [coverage, CanSolve, eq_comm (a := target) (b := x)]
  | cons p stages ih =>
    simp only [coverage, Std.HashSet.mem_insertMany_list, List.contains_iff_mem, List.mem_map,
      Std.HashSet.mem_toList, ih, Equiv.symm_apply_eq]
    constructor
    · rintro (⟨steps, hsub, heq⟩ | ⟨y, ⟨steps, hsub, heq⟩, rfl⟩)
      · exact ⟨steps, hsub.cons p, heq⟩
      · exact ⟨p :: steps, hsub.cons_cons p, by rwa [eval_cons]⟩
    · rintro ⟨steps, hsub, heq⟩
      cases hsub with
      | cons _ h => exact Or.inl ⟨_, h, heq⟩
      | cons_cons _ h =>
        rw [eval_cons] at heq
        exact Or.inr ⟨p x, ⟨_, h, heq⟩, rfl⟩

/-- Swap two bits using an XOR mask. A swap whose endpoints coincide is harmless. -/
def swapBits {n : ℕ} (a b : Fin n) (x : BitVec n) : BitVec n :=
  if x.getLsbD a.val = x.getLsbD b.val then x
  else x ^^^ (BitVec.twoPow n a.val ||| BitVec.twoPow n b.val)

theorem getLsbD_swapBits {n : ℕ} (a b k : Fin n) (x : BitVec n) :
    (swapBits a b x).getLsbD k.val = x.getLsbD (Equiv.swap a b k).val := by
  by_cases hka : k = a
  · subst k
    simp only [Equiv.swap_apply_left, swapBits]
    split
    · assumption
    · simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, a.isLt,
        decide_true, Bool.true_and, Bool.true_or, Bool.xor_true]
      cases ha : x.getLsbD a.val <;> cases hb : x.getLsbD b.val <;> simp_all
  by_cases hkb : k = b
  · subst k
    simp only [Equiv.swap_apply_right, swapBits]
    split
    · next h => exact h.symm
    · simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, b.isLt,
        decide_true, Bool.true_and, Bool.or_true, Bool.xor_true]
      cases ha : x.getLsbD a.val <;> cases hb : x.getLsbD b.val <;> simp_all
  rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
  have ha : a.val ≠ k.val := fun h => hka (Fin.ext h.symm)
  have hb : b.val ≠ k.val := fun h => hkb (Fin.ext h.symm)
  unfold swapBits
  split
  · rfl
  · simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, ha, hb,
      decide_false, Bool.and_false, Bool.or_false, Bool.xor_false]

theorem swapBits_involutive {n : ℕ} (a b : Fin n) : Function.Involutive (swapBits a b) := by
  intro x
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_swapBits a b ⟨i, hi⟩, getLsbD_swapBits, Equiv.swap_apply_self]

/-- A transposition on a packed binary coloring. -/
def bitSwap {n : ℕ} (pair : Fin n × Fin n) : Equiv.Perm (BitVec n) where
  toFun := swapBits pair.1 pair.2
  invFun := swapBits pair.1 pair.2
  left_inv := swapBits_involutive pair.1 pair.2
  right_inv := swapBits_involutive pair.1 pair.2

/-- One stage is a sequence of transpositions, all selected or all skipped. -/
def bitNetwork {n : ℕ} (stages : List (List (Fin n × Fin n))) :
    List (Equiv.Perm (BitVec n)) :=
  stages.map (Rubik.eval bitSwap)

/-- Check every packed bit pattern without any externally supplied search result. -/
def checkBinary {n : ℕ} (stages : List (List (Fin n × Fin n))) (target : BitVec n)
    (weight : ℕ) : Bool :=
  let covered := coverage (bitNetwork stages) target
  (List.range (2 ^ n)).all fun a =>
    let x := BitVec.ofNat n a
    x.cpop.toNat != weight || covered.contains x

theorem checkBinary_correct {n : ℕ} (stages : List (List (Fin n × Fin n)))
    (target : BitVec n) (weight : ℕ) (h : checkBinary stages target weight = true)
    (x : BitVec n) (hx : x.cpop.toNat = weight) :
    CanSolve (bitNetwork stages) target x := by
  have hcheck := List.all_eq_true.mp h x.toNat (List.mem_range.mpr x.isLt)
  simpa [hx, Std.HashSet.contains_iff_mem, mem_coverage] using hcheck


/-- A ternary coloring is recorded by the disjoint masks of its first two colors. -/
def pairNetwork {n : ℕ} (stages : List (List (Fin n × Fin n))) :
    List (Equiv.Perm (BitVec n × BitVec n)) :=
  (bitNetwork stages).map (fun p => p.prodCongr p)

def checkTernary {n : ℕ} (stages : List (List (Fin n × Fin n)))
    (target : BitVec n × BitVec n) (first second : ℕ) : Bool :=
  let covered := coverage (pairNetwork stages) target
  let masks := List.range (2 ^ n)
  masks.all fun a =>
    let x := BitVec.ofNat n a
    x.cpop.toNat != first || masks.all fun b =>
      let y := BitVec.ofNat n b
      y.cpop.toNat != second || (x &&& y) != 0 || covered.contains (x, y)

theorem checkTernary_correct {n : ℕ} (stages : List (List (Fin n × Fin n)))
    (target : BitVec n × BitVec n) (first second : ℕ)
    (h : checkTernary stages target first second = true)
    (x y : BitVec n) (hx : x.cpop.toNat = first) (hy : y.cpop.toNat = second)
    (hxy : x &&& y = 0) :
    CanSolve (pairNetwork stages) target (x, y) := by
  have ha := List.all_eq_true.mp h x.toNat (List.mem_range.mpr x.isLt)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hx, bne_self_eq_false, Bool.false_or] at ha
  have hb := List.all_eq_true.mp ha y.toNat (List.mem_range.mpr y.isLt)
  simpa [hy, hxy, Std.HashSet.contains_iff_mem, mem_coverage] using hb

end Rubik.Network
