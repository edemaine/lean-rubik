module

public import Rubik.OddHTMKernelAPrefixMask
public import Rubik.OddHTMKernelAMPrefixCanonical
public import Rubik.OddHTMKernelAMPrefixRepairPart0
public import Rubik.OddHTMKernelAMPrefixRepairPart1
public import Rubik.OddHTMKernelAMPrefixRepairPart2
public import Rubik.OddHTMKernelAMPrefixRepairPart3
public import Rubik.OddHTMKernelAMPrefixRepairPart4
public import Rubik.OddHTMKernelAMPrefixRepairPart5
public import Rubik.OddHTMKernelAMPrefixRepairPart6
public import Rubik.OddHTMKernelAMPrefixRepairPart7
public import Rubik.OddHTMKernelAMPrefixRepairPart8

import Mathlib.Tactic

/-! Saved eighteen-turn solutions for the holes in the one-turn certificate
after appending turn 12. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def amPrefixRepairWords : List CosetSolutionWord :=
  amPrefixRepairWordsPart0 ++
  amPrefixRepairWordsPart1 ++
  amPrefixRepairWordsPart2 ++
  amPrefixRepairWordsPart3 ++
  amPrefixRepairWordsPart4 ++
  amPrefixRepairWordsPart5 ++
  amPrefixRepairWordsPart6 ++
  amPrefixRepairWordsPart7 ++
  amPrefixRepairWordsPart8

private theorem amPrefixRepairWords_checked :
    amPrefixRepairWords.all (CosetSolutionWord.check [14, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, amPrefixRepairWords,
    amPrefixRepairWordsPart0_checked,
    amPrefixRepairWordsPart1_checked,
    amPrefixRepairWordsPart2_checked,
    amPrefixRepairWordsPart3_checked,
    amPrefixRepairWordsPart4_checked,
    amPrefixRepairWordsPart5_checked,
    amPrefixRepairWordsPart6_checked,
    amPrefixRepairWordsPart7_checked,
    amPrefixRepairWordsPart8_checked]

private theorem amPrefixRepairWords_positions :
    amPrefixRepairWords.map CosetSolutionWord.position = aPrefixHolePositions := by
  decide +kernel

private theorem amPrefixUndo_correct :
    eval action (([14, 2] : List (Fin 18)).map turnAt) = (eval action (amPrefix.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

theorem amPrefixRepairs_sound (c : Fin 40320) :
    CosetRowSound (eval action (amPrefix.map turnAt)) 18 c (aPrefixHoles c) := by
  have sound := CosetSolutionWord.rows_sound amPrefixUndo_correct amPrefixRepairWords_checked c
  simpa only [CosetSolutionWord.rows, aPrefixHoles, ← amPrefixRepairWords_positions,
    List.map_map, Function.comp_def] using sound

theorem amPrefix_solved_from_masked_rows
    (rows : ∀ c, CosetRowSound (eval action (aPrefix.map turnAt)) 17 c (physicalBits ^^^ aPrefixHoles c))
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action (amPrefix.map turnAt))) :
    SolvedBy 18 g :=
  aPrefixExtension_solved_of_repairs [12] rows amPrefixRepairs_sound reachable phase

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
