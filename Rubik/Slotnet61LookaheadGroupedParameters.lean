module

public import Rubik.Slotnet61LookaheadFirstGoodParameters

/-! Block budgets for the policy that selects both finalists from one
first-finisher overlap class. Stages two and thirty-five use the full block
budget. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

def groupedFirstGoodParameters (stage : Fin 61) : BlockParameters :=
  match stage.val with
  | 2 => ⟨22528, 22528, 1, 1, 0, 1, false⟩
  | 24 => ⟨164445, 3159, 161286, 3159, 1921, 100000, true⟩
  | 31 => ⟨243026, 2875, 240151, 2875, 1183, 100000, false⟩
  | 32 => ⟨143470, 3274, 140196, 3274, 2282, 100000, false⟩
  | 33 => ⟨30470, 6364, 24106, 6364, 20886, 100000, false⟩
  | 34 => ⟨49827, 4721, 45106, 4721, 9474, 100000, true⟩
  | 35 => ⟨22528, 22528, 1, 1, 0, 1, false⟩
  | 36 => ⟨24588, 8144, 16444, 8144, 33121, 100000, true⟩
  | _ => firstGoodParameters stage

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem groupedFirstGoodEncoding (i : Fin 61) :
    RoundedEncodingCheck 22528 (groupedFirstGoodParameters i) := by
  revert i
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem groupedFirstGoodTail (i : Fin 61) : TailCheck (groupedFirstGoodParameters i) := by
  revert i
  decide +kernel

@[instance_reducible] def groupedFirstGoodBudget : BlockBudget where
  bits := 22528
  bits_pos := by decide
  stages := groupedFirstGoodParameters
  width_pos := by decide
  denominator_pos := by decide
  encodes i := encoding_of_rounded _ (groupedFirstGoodEncoding i)
  tail := groupedFirstGoodTail

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem groupedFirstGood_width_coefficient :
    ((@widthScore groupedFirstGoodBudget : ℚ) : ℝ) / 4 < 1348319 / 100000 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr
    (by decide +kernel : @widthScore groupedFirstGoodBudget / 4 < 1348319 / 100000)
  push_cast at h
  exact h

end Rubik.Cube.Slotnet61.Lookahead
