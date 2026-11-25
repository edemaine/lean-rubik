module

public import Rubik.OddHTMKernelAPrefixMask
public import Rubik.OddHTMKernelANPrefixCanonical
public import Rubik.OddHTMKernelANPrefixRepairPart0
public import Rubik.OddHTMKernelANPrefixRepairPart1
public import Rubik.OddHTMKernelANPrefixRepairPart2
public import Rubik.OddHTMKernelANPrefixRepairPart3
public import Rubik.OddHTMKernelANPrefixRepairPart4
public import Rubik.OddHTMKernelANPrefixRepairPart5
public import Rubik.OddHTMKernelANPrefixRepairPart6
public import Rubik.OddHTMKernelANPrefixRepairPart7
public import Rubik.OddHTMKernelANPrefixRepairPart8

import Mathlib.Tactic

/-! Saved eighteen-turn solutions for the holes in the one-turn certificate
after appending turn 13. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def anPrefixRepairWords : List CosetSolutionWord :=
  anPrefixRepairWordsPart0 ++
  anPrefixRepairWordsPart1 ++
  anPrefixRepairWordsPart2 ++
  anPrefixRepairWordsPart3 ++
  anPrefixRepairWordsPart4 ++
  anPrefixRepairWordsPart5 ++
  anPrefixRepairWordsPart6 ++
  anPrefixRepairWordsPart7 ++
  anPrefixRepairWordsPart8

private theorem anPrefixRepairWords_checked :
    anPrefixRepairWords.all (CosetSolutionWord.check [13, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, anPrefixRepairWords,
    anPrefixRepairWordsPart0_checked,
    anPrefixRepairWordsPart1_checked,
    anPrefixRepairWordsPart2_checked,
    anPrefixRepairWordsPart3_checked,
    anPrefixRepairWordsPart4_checked,
    anPrefixRepairWordsPart5_checked,
    anPrefixRepairWordsPart6_checked,
    anPrefixRepairWordsPart7_checked,
    anPrefixRepairWordsPart8_checked]

private theorem anPrefixRepairWords_positions :
    anPrefixRepairWords.map CosetSolutionWord.position = aPrefixHolePositions := by
  decide +kernel

private theorem anPrefixUndo_correct :
    eval action (([13, 2] : List (Fin 18)).map turnAt) = (eval action (anPrefix.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

theorem anPrefixRepairs_sound (c : Fin 40320) :
    CosetRowSound (eval action (anPrefix.map turnAt)) 18 c (aPrefixHoles c) := by
  have sound := CosetSolutionWord.rows_sound anPrefixUndo_correct anPrefixRepairWords_checked c
  simpa only [CosetSolutionWord.rows, aPrefixHoles, ← anPrefixRepairWords_positions,
    List.map_map, Function.comp_def] using sound

theorem anPrefix_solved_from_masked_rows
    (rows : ∀ c, CosetRowSound (eval action (aPrefix.map turnAt)) 17 c (physicalBits ^^^ aPrefixHoles c))
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action (anPrefix.map turnAt))) :
    SolvedBy 18 g :=
  aPrefixExtension_solved_of_repairs [13] rows anPrefixRepairs_sound reachable phase

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
