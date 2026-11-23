module

public import Rubik.Relabel
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

/-! The representative center commutators of Table 4.1. -/

@[expose] public section

namespace Rubik.Cube

/-- Singmaster turn suffix relative to the face from which the slice is counted. -/
inductive Suffix where
  | clockwise | half | counterclockwise
  deriving DecidableEq, Repr

def singmaster {m : ℕ} (face : Face) (depth : Fin (m + 1)) (suffix : Suffix) : Move m :=
  let angle := match suffix with
    | .clockwise => if face.2 then Angle.negative else Angle.positive
    | .half => Angle.half
    | .counterclockwise => if face.2 then Angle.positive else Angle.negative
  (face.1, (depth, face.2), angle)

abbrev rightFace : Face := (.x, true)
abbrev leftFace : Face := (.x, false)
abbrev upFace : Face := (.y, true)
abbrev frontFace : Face := (.z, true)
abbrev backFace : Face := (.z, false)
abbrev downFace : Face := (.y, false)

/-- The six representatives on the 6 × 6 × 6 reference cube. -/
def representatives : List (List (Move 2)) :=
  let d : Fin 3 := 1
  let e : Fin 3 := 2
  let r := singmaster rightFace
  let l := singmaster leftFace
  let u := singmaster upFace
  let f := singmaster frontFace
  let b := singmaster backFace
  [commutator inverse [r e .clockwise] [u 0 .clockwise, l d .counterclockwise, u 0 .counterclockwise],
   commutator inverse [r e .half] [u 0 .clockwise, l d .half, u 0 .counterclockwise],
   commutator inverse [l e .clockwise, u d .clockwise, l e .counterclockwise] [u 0 .half],
   commutator inverse [r e .clockwise, f 0 .half, u d .half, f 0 .half, r e .counterclockwise]
     [u 0 .half],
   commutator inverse [u d .clockwise] [b 0 .clockwise, l e .clockwise, b 0 .counterclockwise],
   commutator inverse [r e .clockwise] [u 0 .clockwise, l d .clockwise, u 0 .counterclockwise]]

/-- Assign the two interior labels of the reference cube to the desired depths. -/
def instantiateDepth {m : ℕ} (d e : Fin (m + 1)) : Fin 3 → Fin (m + 1)
  | 0 => 0
  | 1 => d
  | 2 => e

/-- The six representatives using the outer layer and two interior depths. -/
def centerCommutators {m : ℕ} (d e : Fin (m + 1)) : List (List (Move m)) :=
  representatives.map (List.map (mapMove (instantiateDepth d e)))

/-- A slot of a center orbit with two distinct interior depths has one coordinate
at each of depths zero, d, and e. -/
def centerAt {m : ℕ} (d e : Fin (m + 1)) (s : Sticker m) : Prop :=
  let x := s.val.1.1.1
  let y := s.val.1.2.1.1
  let z := s.val.1.2.2.1
  (x = 0 ∧ y = d ∧ z = e) ∨ (x = 0 ∧ y = e ∧ z = d) ∨
  (y = 0 ∧ x = d ∧ z = e) ∨ (y = 0 ∧ x = e ∧ z = d) ∨
  (z = 0 ∧ x = d ∧ y = e) ∨ (z = 0 ∧ x = e ∧ y = d)

instance {m : ℕ} (d e : Fin (m + 1)) (s : Sticker m) : Decidable (centerAt d e s) := by
  unfold centerAt
  infer_instance

def moved {m : ℕ} (word : List (Move m)) : Finset (Sticker m) :=
  Finset.univ.filter fun s => (Rubik.eval permutation word s).val ≠ s.val

theorem mem_moved {m : ℕ} (word : List (Move m)) (s : Sticker m) :
    s ∈ moved word ↔ eval permutation word s ≠ s := by
  unfold moved
  rw [Finset.mem_filter]
  constructor
  · intro h heq
    exact h.2 (congrArg Subtype.val heq)
  · intro h
    exact ⟨Finset.mem_univ _, fun heq => h (Subtype.ext heq)⟩

theorem fixes_of_moved_filter_empty {m : ℕ} (word : List (Move m))
    (p : Sticker m → Prop) [DecidablePred p] (h : ((moved word).filter p).card = 0)
    (s : Sticker m) (hs : p s) : eval permutation word s = s := by
  classical
  by_contra hne
  have hm : s ∈ (moved word).filter p := Finset.mem_filter.mpr ⟨(mem_moved _ _).mpr hne, hs⟩
  rw [Finset.card_eq_zero.mp h] at hm
  exact Finset.notMem_empty _ hm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Direct finite check on the six-by-six cube, as in the proof of Lemma 1. -/
theorem centerCommutators_six :
    ((centerCommutators (m := 2) 1 2).map fun word =>
      ((moved word).card, ((moved word).filter fun s => ¬centerAt 1 2 s).card)) =
      [(3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0)] := by
  decide

end Rubik.Cube
