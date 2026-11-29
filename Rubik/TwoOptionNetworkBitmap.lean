module

public import Rubik.NetworkBitmap
public import Rubik.TwoOptionNetwork

/-! A packed reachability proof for a binary splitter. Each inverse image is
computed by swapping entire bit planes of the input bitmap. -/

@[expose] public section

namespace Rubik.TwoOptionNetwork

open Network

/-- Backward reachability when both options are words of wire swaps. -/
def binaryReachable {n : ℕ} : List (Bool → List (Fin n × Fin n)) → BitVec n → Nat
  | [], target => 1 <<< target.toNat
  | options :: rest, target =>
    let tail := binaryReachable rest target
    stagePreimageBitmap (options false) tail ||| stagePreimageBitmap (options true) tail

theorem binaryReachable_testBit {n : ℕ} (stages : List (Bool → List (Fin n × Fin n)))
    (target x : BitVec n) :
    (binaryReachable stages target).testBit x.toNat = true ↔
      Routes (stages.map fun options b => Rubik.eval bitSwap (options b)) x target := by
  induction stages generalizing x with
  | nil =>
    simp only [binaryReachable, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
      decide_eq_true_eq, List.map_nil, Routes]
    exact ⟨fun h => (BitVec.eq_of_toNat_eq h).symm, fun h => congrArg BitVec.toNat h.symm⟩
  | cons options rest ih =>
    simp only [binaryReachable, Nat.testBit_or, Bool.or_eq_true, stagePreimageBitmap_testBit,
      ih, List.map_cons, Routes]
    constructor
    · rintro (h | h)
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    · rintro ⟨b, h⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h

/-- An equality of packed bitmaps certifies routing for every input of a given weight. -/
theorem routes_of_binaryReachable_eq {n : ℕ} {stages : List (Bool → List (Fin n × Fin n))}
    {target : BitVec n} {weight : Nat}
    (h : binaryReachable stages target = weightBitmap n weight)
    {x : BitVec n} (hx : x.cpop.toNat = weight) :
    Routes (stages.map fun options b => Rubik.eval bitSwap (options b)) x target := by
  apply (binaryReachable_testBit stages target x).mp
  rwa [h, weightBitmap_testBit, decide_eq_true_eq]

end Rubik.TwoOptionNetwork
