module

public import Rubik.Slotnet61Layout
public import Rubik.Slotnet61PhysicalRouting
public import Rubik.Slotnet61Plan
public import Rubik.Slotnet61LookaheadSplitter
meta import Rubik.Speffz
meta import Lean
import Mathlib.Tactic

/-! Realize the refined splitter and eight-wire finishers. The column turns
cancel on each side and the row words obey the original length limits. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Slotnet59 Network

set_option maxHeartbeats 0
set_option maxRecDepth 32768

-- Parse the witness once. The kernel checks the resulting moves against
-- the specified permutations, idle action and length bounds.
local elab "rowWord% " text:str : term => do
  let some moves := parseReferenceWord text.getString | throwError "Invalid row word"
  letI : Lean.ToExpr Axis :=
    ⟨fun a => Lean.mkConst (match a with | .x => ``Axis.x | .y => ``Axis.y | .z => ``Axis.z),
      Lean.mkConst ``Axis⟩
  letI : Lean.ToExpr Angle :=
    ⟨fun a => Lean.mkConst (match a with
      | .positive => ``Angle.positive | .negative => ``Angle.negative | .half => ``Angle.half),
      Lean.mkConst ``Angle⟩
  return Lean.toExpr moves

def refined24 : OneTurnStage :=
  { (physicalStages[24]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "D 2R2 D' U L D 2F' D' L' U' D 2F' D' L 2D2 L' 2B2 U' L' 2B2 L U2 L 2F2 L' U' L' D' 2B' D L U' 2L2 U"
    switch := rowWord% "U' 2L2 U L' D' 2B D L U L 2F2 L' U' L' 2B' L U L 2F2 L' U' L' 2B L R' 2B R"
    cyclesOff := [[2, 3, 5, 6]]
    cyclesOn := [[2, 5, 6, 4]] }

def refined25 : OneTurnStage :=
  { (physicalStages[25]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "L 2U' L2 2U L2 2U' L' R 2B' R' 2F U' L' D' 2F' D L U L 2B' L' D2 2L2 D2 L D 2B2 D' L2 2F' L 2B U 2B' U'"
    switch := rowWord% "U 2B U' 2B' L' 2F L2 D 2B2 D' L' D2 2L2 D2 L 2B L 2U2 L' 2B L'"
    cyclesOff := [[0, 1, 3, 4]]
    cyclesOn := [[0, 3, 6, 7]] }

def refined26 : OneTurnStage :=
  { (physicalStages[26]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "L' R 2U R' F 2D F' L R' 2B' R' 2U2 R2 U 2L2 U 2L2 U2 L' 2B' L B' D' 2R D B R2 2U' R 2B' R"
    switch := rowWord% "R' 2B R' 2U R2 B' D' 2R' D B L' 2B L B' D' 2R D B R2 2U' R2 L' D' 2B' D L U' 2L2 U"
    cyclesOff := [[1, 4, 3, 2]]
    cyclesOn := [[2, 3, 6, 4]] }

def refined27 : OneTurnStage :=
  { (physicalStages[27]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "D' 2F' D U R 2B' R' 2R2 U' R 2B R' U' R' 2F R U2 2B' U' L 2B L' R 2B' R'"
    switch := rowWord% "R 2B R' L 2B' L' U 2B U2 R' 2F' R U R 2B' R' L2 2U L2 U' R' 2F R U R 2B R' L2 2U L2 U 2R2 U'"
    cyclesOff := [[0, 6, 3, 1]]
    cyclesOn := [[0, 3, 7, 4]] }

def refined28 : OneTurnStage :=
  { (physicalStages[28]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "L' R' 2U2 R L2 R' 2U2 R L' U 2L2 U' R2 2U2 R2 2B' U' L' 2B L U L D 2F D' L' R' D' 2B' D R"
    switch := rowWord% "R' D' 2B D R L D 2F' D' L2 D' 2B2 D L U2 2L2 U2 R' D' 2B' D R"
    cyclesOff := [[1, 6, 5, 3]]
    cyclesOn := [[3, 5, 4, 6]] }

def refined29 : OneTurnStage :=
  { (physicalStages[29]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "R' 2F R U' 2R2 U R D 2B2 D' R' U 2B' U' L 2B L' R 2B' R'"
    switch := rowWord% "R 2B R' L 2B' L' U 2B U' R 2B' R' L2 2U2 L' 2B L'"
    cyclesOff := [[0, 3, 6, 1]]
    cyclesOn := [[0, 3, 1, 7]] }

def refined30 : OneTurnStage :=
  { (physicalStages[30]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "L' 2B' L U' R' 2B' R U L 2F' L' D 2F' D' L' 2B' L R' D' 2B' D R L' 2B' L"
    switch := rowWord% "L' 2B L R' D' 2B D R L' 2B D' 2B' D L U' 2B U L' 2B L"
    cyclesOff := [[1, 2, 3, 4]]
    cyclesOn := [[1, 2, 5, 3]] }

def refined31 : OneTurnStage :=
  { (physicalStages[31]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "R B 2U' B' R' D2 2R' D2 U' B2 2L' B2 U' F B 2L' B' F' U2 R B' 2U' B R 2U2 R2 U2 2L' U 2L2 U' 2L' U2 R' 2B' R"
    switch := rowWord% "L' 2B' L U2 2L U2 R D 2F2 D' R' 2F2 L2 2D L2 U' 2L' U 2B' U' F' B 2L' B' F U 2B2 L D 2F D' L'"
    cyclesOff := [[9, 17, 15, 11]]
    cyclesOn := [[9, 16, 10, 20]] }

def refined32 : OneTurnStage :=
  { column := singmaster backFace 2 .counterclockwise
    baseline := rowWord% "U 2R' U' R 2D' R' L2 B' 2U' B L2 D' 2L' D B D2 2L D2 B' D2 2L2 D2 L D 2B2 D' L' U' R' 2F' R U2 2B U'"
    switch := rowWord% "D2 2L' D2 L2 2U L2 U 2R2 R 2B R' U' D' 2F D R 2B' R' L2 2U2 L2"
    cyclesOff := [[13, 16, 19, 18]]
    cyclesOn := [[8, 10, 11, 12]] }

def refined33 : OneTurnStage :=
  { (physicalStages[33]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "U F 2L2 F' U' R' 2U' R D 2F D' 2B U2 B2 2L' B2 U2 R2 2U2 R2 2F R D 2F' D' R' L' 2B' L U2 2L U2 R2 2U R2 U' 2L2 U R' 2B' R"
    switch := rowWord% "R2 B' 2U B R2 D 2R2 D' L 2F' L' D2 2R' D2 F' R2 2U' R2 F U' F' 2L F B' 2L' B U 2B' L' 2B2 L R' 2B' R L' 2B' L"
    cyclesOff := [[11, 12, 15, 14]]
    cyclesOn := [[9, 19, 20, 10]] }

def refined34 : OneTurnStage :=
  { (physicalStages[34]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "L' F2 2D F2 L 2B' R' 2B R F D 2R2 D' F' U2 2L U2 R2 2U R2 U 2L U' L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' R' 2B2 R U' 2B' U R2 2U' R2 L' 2B' L"
    switch := rowWord% "U' 2L2 U R2 2U' R2 D 2F' D' U2 2L U2 L2 B' 2D' B L2 2B L' F2 2D' F2 D' 2B' D L U' 2L2 U"
    cyclesOff := [[9, 12, 19, 11]]
    cyclesOn := [[16, 17, 21, 18]] }

def refined35 : OneTurnStage :=
  { (physicalStages[35]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "R' B 2U B' R' B' 2U' B R2 U 2F' U' 2B B D2 2R2 D2 B' U2 B' 2L' B U2 L2 2D L2 U' 2B' U R2 2U' R2 L' 2B' L2 2F L' D 2F' D' U2 2L' F' B' 2L B F U2 R' 2U' R 2B' R' 2B R L' 2B' L"
    switch := rowWord% "R' 2B' R L2 2F2 L2 R2 B 2U' B' R2 2B' L' F 2D2 F' L D2 2R' D2 U' 2L2 U R2 2U' R2 L' 2B L"
    cyclesOff := [[8, 14, 12, 20]]
    cyclesOn := [[8, 10, 15, 11]] }

def refined36 : OneTurnStage :=
  { (physicalStages[36]'(by rw [physicalStages_length]; decide)) with
    column := singmaster frontFace 2 .counterclockwise
    baseline := rowWord% "U' F' 2L F 2L U R' 2B R B D2 2R D2 B' F2 R2 2U R2 F2 D2 2B2 2R' D2 R' 2U R 2F' R D 2F D' R' L D 2F D' L' U2 2L' U2 R' 2B' R"
    switch := rowWord% "L' 2B L2 D 2F D' L2 2B' L R D 2F' D' R' 2F R' 2U' R D2 2R 2B2 D2 R2 B' 2U B R2 D 2R2 D'" }

def refined40 : OneTurnStage :=
  { (physicalStages[40]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "2B2 U2 B' 2R B U2 R2 B' 2D B R2 U 2R2 U' L2 2U' L2 2B2 U2 B' 2R B U2 R2 B' 2D B R' 2B2 R' L2 2U L2 U 2R2 U'"
    switch := rowWord% "U 2R2 U' L2 2U' L2 R 2B2 R B' 2D' B R2 U2 B' 2R' B U2 2B2 L2 2U L2 U 2R2 2B' U'"
    cyclesOff := [[10, 17, 16, 13]]
    cyclesOn := [[11, 17, 16, 14]] }

def refined43 : OneTurnStage :=
  { (physicalStages[43]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "R2 B' 2U B R2 D 2R2 D' L' 2B L D2 2R D2 L' F 2D2 F' L 2B R2 B 2U B' R2 L2 2F2 L2 R2 2U2 R D' 2B2 D 2B R"
    switch := rowWord% "D 2R2 D' R2 B' 2U' B R2 D 2F' D' U2 2L U2 L2 B' 2D' B L2 2B L' F2 2D' F2 L R' 2B' R L' 2B' L"
    cyclesOff := [[16, 21, 23, 18]]
    cyclesOn := [[8, 9, 18, 20]] }

def refined44 : OneTurnStage :=
  { (physicalStages[44]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' L' 2B2 L' 2F2 L2 R2 B 2U' B' R2 2B' L' F 2D2 F' L D2 2R' D2 L' 2B' L"
    switch := rowWord% "L D 2F' D' L 2F2 L2 R2 B 2U' B' R2 2B' L' F 2D2 F' L D2 2R' D2 R' D' 2B2 D R' 2U2 R2 L' 2B L"
    cyclesOff := [[11, 19, 15, 16]]
    cyclesOn := [[10, 19, 12, 15]] }

def refined45 : OneTurnStage :=
  { (physicalStages[45]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "D2 2B2 2R' D2 R' 2U R 2F' R D 2F D' R' U2 2L' U2 R2 2U' R2 D 2F' D' U2 2L U2 L2 B' 2D' B L2 2B L' F2 2D' F2 L R' 2B R U' 2L2 U R2 2U' R2"
    switch := rowWord% "U' 2B' U R2 2U' R2 L2 2F2 L2 R2 B 2U' B' R2 2B' L' F 2D2 F' L D2 2R' D2 U' 2B U L' D' 2B' D L"
    cyclesOff := [[12, 19, 20, 16]]
    cyclesOn := [[15, 21, 16, 23]] }

def refined46 : OneTurnStage :=
  { (physicalStages[46]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "L R' 2U R L' 2B2 U B 2R2 B' U' R' 2D R U' 2F' U D2 2L' D2 L2 2U L' 2U' L' 2B' F R2 2D R2 F' D2 2L' D2 R 2B' R'"
    switch := rowWord% "R 2B R' D2 2L D2 F R2 2D' R2 F' 2B L 2U L 2U' L2 D2 2L D2 U 2B' U'"
    cyclesOff := [[10, 23, 12, 11]] }

def refined47 : OneTurnStage :=
  { (physicalStages[47]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "U F 2R F' U' R2 2B R' 2D2 R' F' R2 2D R2 F B' D2 2L D2 B U 2B U' R D 2B' D' 2B' R' U 2B' U'"
    switch := rowWord% "U 2B U' R 2B D 2B D' R' U 2B' U' L 2B L'"
    cyclesOff := [[8, 11, 9, 13]]
    cyclesOn := [[8, 14, 12, 13]] }

def refined48 : OneTurnStage :=
  { (physicalStages[48]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "R 2U' R 2F R2 F' R2 B' 2U2 B R2 F U2 2L' U2 L' 2D L2 D 2F D' L' R' D' 2B D R L' 2B L2 D 2F' D' L'"
    switch := rowWord% "L D 2F D' L2 2B' L R' D' 2B' D R L D 2F' D' L' R2 2U R2 U' 2B U R' D' 2B' D R U L 2F2 L' U' L' 2B L R' 2B R"
    cyclesOff := [[8, 9, 11, 15]]
    cyclesOn := [[8, 14, 9, 12]] }

def refined49 : OneTurnStage :=
  { (physicalStages[49]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "U 2R U' D2 2L D2 F' D 2L' D' F R' 2D' R 2B U 2B' U'"
    switch := rowWord% "U 2B U' R D 2B' D' R2 B 2D' B' R D2 2L D2 L2 2U' L2 R 2B' R' L2 2U L2 U 2R2 U'"
    cyclesOff := [[8, 13, 10, 11]]
    cyclesOn := [[8, 14, 11, 12]] }

def refined50 : OneTurnStage :=
  { (physicalStages[50]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "U' 2L' U 2B' R' 2U' R 2B F2 R' 2U R F2 D2 2R D' 2F D' L' 2B L U' 2L' U 2B' R' 2U' R 2B F2 R' 2U R F2 D2 2R D' 2F D' L' 2B' L U2 2L U2 R' 2B' R"
    switch := rowWord% "R' 2B R U2 2L' U2 L' 2B L D 2F' D 2R' D2 F2 R' 2U' R F2 2B' R' 2U R 2B U' 2L U L' 2B' L2 D 2F' D' L' R' 2B' R L' 2B' L"
    cyclesOff := [[8, 11, 12, 14]]
    cyclesOn := [[9, 10, 15, 11]] }

def refined51 : OneTurnStage :=
  { (physicalStages[51]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "R2 B' 2D2 B R2 L 2U2 F 2U' F' L' U2 2R U2 R' 2D2 R D 2B' D' L2 2U' L2 R 2B' R' U 2R2 U' L2 2U' L2"
    switch := rowWord% "L2 2U L2 U 2R2 U' R 2B R' L2 2U L2 D2 2L' D2 R' B 2D B' R D2 2L' D2 R 2B' R'"
    cyclesOff := [[8, 10, 12, 11]]
    cyclesOn := [[9, 13, 10, 14]] }

def refined54 : OneTurnStage :=
  { (physicalStages[54]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "L F2 2U2 F2 L' B D2 2L' D2 B' F' D 2L2 D' F L2 B 2U B' L2 2F2 U' 2R2 U L 2B' 2U L' 2B' B' D 2L D' B R2 B' 2D B R2 L 2B' L' R 2B R'"
    switch := rowWord% "R 2B' R' L 2B L' R2 B' 2D' B R2 B' D 2L' D' B 2B L 2U' L 2U2 L2 U' R' 2F R U R' B 2D' B' R D2 2L D2"
    cyclesOff := [[18, 21, 22, 19]]
    cyclesOn := [[16, 23, 22, 17]] }

def refined55 : OneTurnStage :=
  { (physicalStages[55]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "L2 2F L2 U' 2L2 U R B 2U' B' R' 2B' L' F' 2D2 F L U2 B 2L B' 2L2 U2 L' D' 2B2 D L R' 2B' R"
    switch := rowWord% "R' 2B R L' D' 2B2 D L U2 2L2 U2 L' 2B' L' 2F2 L2 R2 B 2U' B' R2 2B' L' F 2D2 F' L D2 2R' D2 L' 2B' L"
    cyclesOff := [[17, 19, 20, 21]]
    cyclesOn := [[18, 20, 23, 21]] }

def refined56 : OneTurnStage :=
  { (physicalStages[56]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "2B2 L 2U' L' F D2 2L' D2 F' B' D' 2L D B R2 2D' R2 U' R' 2F R U L2 2U' L2 2B2 U2 B' 2R B U2 R2 B' 2D B R' 2B R' U 2B U'"
    switch := rowWord% "U 2B' U' R 2B' R B' 2D' B R2 U2 B' 2R' B U2 2B2 L2 2U L2 U' R' 2F' R U R 2B2 R' L 2B' L' U 2B' U'"
    cyclesOff := [[16, 19, 23, 17]]
    cyclesOn := [[17, 21, 23, 18]] }

def refined57 : OneTurnStage :=
  { (physicalStages[57]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "D' 2F' D R2 2D R2 2B' L F 2U2 F' L' D2 2L' D2 U' L' 2F L U2 2R2 U' L2 2U' L2 2B2 U2 B' 2R B U2 R2 B' 2D B R2 L2 2U L2"
    switch := rowWord% "L2 2U' L2 R2 B' 2D' B R2 U2 B' 2R' B U2 2B2 L2 2U L2 U 2R2 U2 L' 2F' L U2 2B U' 2B' L' 2F L U' L' 2F L U L 2B L'"
    cyclesOff := [[16, 23], [19, 21]]
    cyclesOn := [[17, 23], [18, 21]] }

def refined58 : OneTurnStage :=
  { (physicalStages[58]'(by rw [physicalStages_length]; decide)) with
    baseline := rowWord% "D' 2B2 D R B' 2U' B R' 2F L F' 2D2 F L' U2 B 2L B' U2 L' 2B L D 2R2 D' R2 B' 2U' B R2 L' 2B' L R2 2U R2 B' D' 2R' D B R' 2B R"
    switch := rowWord% "R' 2B' R B' D' 2R D B R2 2U' R2 L' 2B L R2 B' 2U B R2 D 2R2 D' L' 2B' L R' D' 2B2 D R' 2U2 R2 L' 2B L"
    cyclesOff := [[16, 19, 20, 18]]
    cyclesOn := [[17, 18, 20, 19]] }

/-- Reuse the original physical schedule away from the listed positions. -/
def replacements : List (Nat × OneTurnStage) :=
  [(24, refined24),
   (25, refined25),
   (26, refined26),
   (27, refined27),
   (28, refined28),
   (29, refined29),
   (30, refined30),
   (31, refined31),
   (32, refined32),
   (33, refined33),
   (34, refined34),
   (35, refined35),
   (36, refined36),
   (40, refined40),
   (43, refined43),
   (44, refined44),
   (45, refined45),
   (46, refined46),
   (47, refined47),
   (48, refined48),
   (49, refined49),
   (50, refined50),
   (51, refined51),
   (54, refined54),
   (55, refined55),
   (56, refined56),
   (57, refined57),
   (58, refined58)]

def refinedStageAt (i : Fin 61) : OneTurnStage :=
  ((replacements.find? (fun r => r.1 == i.val)).map Prod.snd).getD (Slotnet61.stageAt i)

def refinedStages : List OneTurnStage := List.ofFn refinedStageAt

theorem refinedStages_length : refinedStages.length = 61 := List.length_ofFn

private theorem refinedStageAt_property (P : OneTurnStage → Prop)
    (hold : ∀ i, P (Slotnet61.stageAt i))
    (hnew : ∀ r ∈ replacements, P r.2) (i : Fin 61) :
    P (refinedStageAt i) := by
  unfold refinedStageAt
  cases h : replacements.find? (fun r => r.1 == i.val) with
  | none => exact hold i
  | some r => exact hnew r (List.mem_of_find?_eq_some h)

-- Keep the three checks from expanding the same move words concurrently.
set_option Elab.async false in
private theorem replacementChecks :
    replacements.all (fun r => r.2.checkReference) = true := by
  -- Keep each permutation check separate to bound the kernel's working set.
  simp only [replacements, List.all_cons, OneTurnStage.checkReference, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option Elab.async false in
private theorem replacementIdle :
    replacements.all (fun r => checkIdle r.2) = true := by
  simp only [replacements, List.all_cons, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem refinedStages_checked (t : OneTurnStage) (ht : t ∈ refinedStages) :
    t.checkReference = true := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  exact refinedStageAt_property (fun t => t.checkReference = true)
    (fun i => physicalStages_checked _ (stageAt_mem i)) (List.all_eq_true.mp replacementChecks) i

private theorem refined_column_axis (t : OneTurnStage) (ht : t ∈ refinedStages) : t.column.1 = .z := by
  have h : refinedStages.all (fun s => decide (s.column.1 = .z)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

-- Column turns on each side cancel whenever their quarter turns sum to zero modulo four.
private theorem refined_steps (side : Bool) :
    ColumnSchedule.signedSteps side refinedStages % 4 = 0 := by
  cases side <;> decide +kernel

theorem refined_column_form (t : OneTurnStage) (ht : t ∈ refinedStages) :
    t.column = SlotnetColumnFrame.column t.column.2.1.2 t.column.2.2 := by
  have ha := refined_column_axis t ht
  have hd := refinedStages_checked t ht
  simp only [OneTurnStage.checkReference, Bool.and_eq_true] at hd
  have hdepth := beq_iff_eq.mp hd.1.1.1.1.1
  rcases hcol : t.column with ⟨axis, ⟨depth, side⟩, angle⟩
  simp only [hcol] at ha hdepth ⊢
  simp only [SlotnetColumnFrame.column, ha, hdepth]

private theorem refined_reference_idle (t : OneTurnStage) (h : checkIdle t = true) :
    eval permutation (batchWord (m := 2) [] [] t.baseline) = 1 ∧
      eval permutation (batchWord (m := 2) [] [] t.switch) = 1 := by
  have reduced (word : List (Move 2)) (hw : (reduceSliceWord word).isEmpty = true) :
      eval permutation word = 1 := by
    rw [← eval_reduceSliceWord, List.isEmpty_iff.mp hw, eval_nil]
  simp only [checkIdle, Bool.and_eq_true] at h
  exact ⟨reduced _ h.1, reduced _ h.2⟩

def refinedSchedule : OneTurnSchedule where
  stages := refinedStages
  checked := by exact refinedStages_checked
  idle := fun t ht => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact refinedStageAt_property (fun t =>
      eval permutation (batchWord (m := 2) [] [] t.baseline) = 1 ∧
        eval permutation (batchWord (m := 2) [] [] t.switch) = 1)
      (fun i => physical_reference_idle _ (stageAt_mem i))
      (fun r hr => refined_reference_idle _ (List.all_eq_true.mp replacementIdle r hr)) i
  cancelReference := by
    have h : refinedStages.map OneTurnStage.column =
        refinedStages.map (fun t => t.columnAt (m := 2) 2) := by
      apply List.map_congr_left
      intro t ht
      rw [OneTurnStage.columnAt, refined_column_axis t ht]
      exact refined_column_form t ht
    rw [h]
    exact ColumnSchedule.cancel_at refinedStages refined_column_axis refined_steps 2
  cancelOver := by
    intro _ cols hn
    exact ColumnSchedule.cancel_over refinedStages refined_column_axis refined_steps cols hn

theorem refinedStageAt_mem (i : Fin 61) : refinedStageAt i ∈ refinedStages :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

/-- Index of a stage in the refined physical schedule. -/
noncomputable def refinedStageNumber (t : OneTurnStage) : Fin 61 := by
  classical
  exact if ht : t ∈ refinedStages then Classical.choose (List.mem_ofFn.mp ht) else 0

theorem refinedStageAt_refinedStageNumber (t : OneTurnStage) (ht : t ∈ refinedStages) :
    refinedStageAt (refinedStageNumber t) = t := by
  classical
  unfold refinedStageNumber
  rw [dite_eq_left ht]
  exact Classical.choose_spec (List.mem_ofFn.mp ht)

private theorem refinedStages_nodup : refinedStages.Nodup := by
  apply List.Nodup.of_map (f := fun t : OneTurnStage =>
    (t.cyclesOff, t.cyclesOn, t.baseline.length, t.switch.length))
  decide +kernel

theorem refinedStageNumber_refinedStageAt (i : Fin 61) : refinedStageNumber (refinedStageAt i) = i := by
  have hi : Function.Injective refinedStageAt := List.nodup_ofFn.mp refinedStages_nodup
  exact hi (refinedStageAt_refinedStageNumber _ (refinedStageAt_mem i))

theorem map_refinedStageNumber : refinedStages.map refinedStageNumber = List.finRange 61 := by
  simp only [refinedStages, List.map_ofFn, Function.comp_def, refinedStageNumber_refinedStageAt]
  rfl

private theorem replacementLimits :
    replacements.all (fun r => decide (r.2.baseline.length ≤ 64 ∧ r.2.switch.length ≤ 52)) = true := by
  simp only [replacements, List.all_cons, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem refinedStage_limits (i : Fin 61) :
    (refinedStageAt i).baseline.length ≤ 64 ∧ (refinedStageAt i).switch.length ≤ 52 :=
  refinedStageAt_property (fun t => t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)
    stageWord_limits (fun r hr => of_decide_eq_true (List.all_eq_true.mp replacementLimits r hr)) i

def refinedOptions : List (SwapOptions 24) :=
  split24 ++ (refinedFinish 0).map (liftOptions (Fin.castAdd 16)) ++
    ((refinedSplit16 ++ (refinedFinish 1).map (liftOptions (Fin.castAdd 8)) ++
      (refinedFinish 2).map (liftOptions (Fin.natAdd 8))).map (liftOptions (Fin.natAdd 8)))

theorem refinedStages_color :
    refinedStages.map (fun t b => colorOption t b) = colorStages refinedOptions := by
  apply colorStages_of_checked_options
  decide +kernel

theorem refined_route_eval (bits : List Bool) (hb : bits.length = 61) :
    eval id (refinedStages.map fun t => colorOption (C := Color) t
      (bits[(refinedStageNumber t).val]?.getD false)) = evalOptions (colorStages refinedOptions) bits := by
  have hword : (refinedStages.map fun t => colorOption (C := Color) t
      (bits[(refinedStageNumber t).val]?.getD false)) =
      (refinedStages.map (fun t b => colorOption (C := Color) t b)).zipWith (fun t b => t b) bits := by
    apply List.ext_getElem
    · simp [refinedStages_length, hb]
    · intro i hleft hright
      have hi : i < 61 := by simpa only [List.length_map, refinedStages_length] using hleft
      simp only [List.getElem_map, List.getElem_zipWith, refinedStages, List.getElem_ofFn,
        refinedStageNumber_refinedStageAt, Fin.val_mk]
      simp only [List.getElem?_eq_getElem (by rwa [hb]), Option.getD_some]
  rw [hword, refinedStages_color]
  rfl

end Rubik.Cube.Slotnet61.Lookahead
