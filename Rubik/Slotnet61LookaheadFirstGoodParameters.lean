module

public import Rubik.Slotnet61LookaheadParameters

/-! Block budgets for the two-finalist policy. The twelve rate caps allow
rounding slack for a future census certificate. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

def firstGoodParameters (stage : Fin 61) : BlockParameters :=
  match stage.val with
  | 0 => ⟨2733333, 1886, 2731447, 1886, 69, 100000, false⟩
  | 1 => ⟨204089, 2994, 201095, 2994, 1467, 100000, true⟩
  | 2 => ⟨25995, 7496, 18499, 7496, 28836, 100000, false⟩
  | 24 => ⟨127611, 3382, 124229, 3382, 2650, 100000, true⟩
  | 31 => ⟨294130, 2756, 291374, 2756, 937, 100000, false⟩
  | 32 => ⟨169502, 3135, 166367, 3135, 1849, 100000, false⟩
  | 33 => ⟨26624, 7276, 19348, 7276, 27328, 100000, false⟩
  | 34 => ⟨54100, 4549, 49551, 4549, 8407, 100000, true⟩
  | 35 => ⟨23313, 9146, 14167, 9146, 39231, 100000, false⟩
  | 36 => ⟨24257, 8347, 15910, 8347, 34410, 100000, true⟩
  | 47 => ⟨140959, 3290, 137669, 3290, 2334, 100000, false⟩
  | 54 => ⟨140899, 3290, 137609, 3290, 2335, 100000, false⟩
  | _ => ⟨22528, 22528, 1, 1, 0, 1, false⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem firstGoodEncoding (i : Fin 61) :
    RoundedEncodingCheck 22528 (firstGoodParameters i) := by
  revert i
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem firstGoodTail (i : Fin 61) : TailCheck (firstGoodParameters i) := by
  revert i
  decide +kernel

@[instance_reducible] def firstGoodBudget : BlockBudget where
  bits := 22528
  bits_pos := by decide
  stages := firstGoodParameters
  width_pos := by decide
  denominator_pos := by decide
  encodes i := encoding_of_rounded _ (firstGoodEncoding i)
  tail := firstGoodTail

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem firstGood_width_coefficient :
    ((@widthScore firstGoodBudget : ℚ) : ℝ) / 4 < 1349024 / 100000 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr
    (by decide +kernel : @widthScore firstGoodBudget / 4 < 1349024 / 100000)
  push_cast at h
  exact h

end Rubik.Cube.Slotnet61.Lookahead
