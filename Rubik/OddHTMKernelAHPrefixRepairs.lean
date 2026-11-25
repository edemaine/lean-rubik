module

public import Rubik.OddHTMKernelAPrefixMask
public import Rubik.OddHTMKernelAHPrefixCanonical
public import Rubik.OddHTMKernelAHPrefixRepairPart0
public import Rubik.OddHTMKernelAHPrefixRepairPart1
public import Rubik.OddHTMKernelAHPrefixRepairPart2
public import Rubik.OddHTMKernelAHPrefixRepairPart3
public import Rubik.OddHTMKernelAHPrefixRepairPart4
public import Rubik.OddHTMKernelAHPrefixRepairPart5
public import Rubik.OddHTMKernelAHPrefixRepairPart6
public import Rubik.OddHTMKernelAHPrefixRepairPart7
public import Rubik.OddHTMKernelAHPrefixRepairPart8

import Mathlib.Tactic

/-! Saved eighteen-turn solutions for the holes in the one-turn certificate
after appending turn 7. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def ahPrefixRepairWords : List CosetSolutionWord :=
  ahPrefixRepairWordsPart0 ++
  ahPrefixRepairWordsPart1 ++
  ahPrefixRepairWordsPart2 ++
  ahPrefixRepairWordsPart3 ++
  ahPrefixRepairWordsPart4 ++
  ahPrefixRepairWordsPart5 ++
  ahPrefixRepairWordsPart6 ++
  ahPrefixRepairWordsPart7 ++
  ahPrefixRepairWordsPart8

private theorem ahPrefixRepairWords_checked :
    ahPrefixRepairWords.all (CosetSolutionWord.check [7, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, ahPrefixRepairWords,
    ahPrefixRepairWordsPart0_checked,
    ahPrefixRepairWordsPart1_checked,
    ahPrefixRepairWordsPart2_checked,
    ahPrefixRepairWordsPart3_checked,
    ahPrefixRepairWordsPart4_checked,
    ahPrefixRepairWordsPart5_checked,
    ahPrefixRepairWordsPart6_checked,
    ahPrefixRepairWordsPart7_checked,
    ahPrefixRepairWordsPart8_checked]

private theorem ahPrefixRepairWords_positions :
    ahPrefixRepairWords.map CosetSolutionWord.position = aPrefixHolePositions := by
  decide +kernel

private theorem ahPrefixUndo_correct :
    eval action (([7, 2] : List (Fin 18)).map turnAt) = (eval action (ahPrefix.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

theorem ahPrefixRepairs_sound (c : Fin 40320) :
    CosetRowSound (eval action (ahPrefix.map turnAt)) 18 c (aPrefixHoles c) := by
  have sound := CosetSolutionWord.rows_sound ahPrefixUndo_correct ahPrefixRepairWords_checked c
  simpa only [CosetSolutionWord.rows, aPrefixHoles, ← ahPrefixRepairWords_positions,
    List.map_map, Function.comp_def] using sound

theorem ahPrefix_solved_from_masked_rows
    (rows : ∀ c, CosetRowSound (eval action (aPrefix.map turnAt)) 17 c (physicalBits ^^^ aPrefixHoles c))
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action (ahPrefix.map turnAt))) :
    SolvedBy 18 g :=
  aPrefixExtension_solved_of_repairs [7] rows ahPrefixRepairs_sound reachable phase

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
