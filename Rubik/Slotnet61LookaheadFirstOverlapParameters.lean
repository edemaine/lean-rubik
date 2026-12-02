module

public import Rubik.Slotnet61LookaheadFirstGoodParameters

/-! Block budgets for the marginal census. The seven splitter caps allow
rounding slack when the count bound uses just the first finisher overlap. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

def firstOverlapParameters (stage : Fin 61) : BlockParameters :=
  match stage.val with
  | 2 => ⟨25552, 7673, 17879, 7673, 30026, 100000, false⟩
  | 31 => ⟨288333, 2768, 285565, 2768, 960, 100000, false⟩
  | 32 => ⟨165062, 3156, 161906, 3156, 1912, 100000, false⟩
  | 33 => ⟨25922, 7523, 18399, 7523, 29021, 100000, false⟩
  | 34 => ⟨52546, 4608, 47938, 4608, 8769, 100000, true⟩
  | 35 => ⟨22985, 9588, 13397, 9588, 41714, 100000, false⟩
  | 36 => ⟨23785, 8693, 15092, 8693, 36548, 100000, true⟩
  | _ => firstGoodParameters stage

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem firstOverlapEncoding (i : Fin 61) :
    RoundedEncodingCheck 22528 (firstOverlapParameters i) := by
  revert i
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem firstOverlapTail (i : Fin 61) : TailCheck (firstOverlapParameters i) := by
  revert i
  decide +kernel

@[instance_reducible] def firstOverlapBudget : BlockBudget where
  bits := 22528
  bits_pos := by decide
  stages := firstOverlapParameters
  width_pos := by decide
  denominator_pos := by decide
  encodes i := encoding_of_rounded _ (firstOverlapEncoding i)
  tail := firstOverlapTail

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem firstOverlap_width_coefficient :
    ((@widthScore firstOverlapBudget : ℚ) : ℝ) / 4 < 1348410 / 100000 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr
    (by decide +kernel : @widthScore firstOverlapBudget / 4 < 1348410 / 100000)
  push_cast at h
  exact h

end Rubik.Cube.Slotnet61.Lookahead
