module

public import Rubik.OddHTMKernelAPrefixMask
public import Rubik.OddHTMKernelAGPrefixPoints
public import Rubik.OddHTMKernelAGPrefixHoleRepairsPart0
public import Rubik.OddHTMKernelAGPrefixHoleRepairsPart1
public import Rubik.OddHTMKernelAGPrefixHoleRepairsPart2
public import Rubik.OddHTMKernelAGPrefixHoleRepairsPart3
public import Rubik.OddHTMKernelAGPrefixHoleRepairsPart4
public import Rubik.OddHTMKernelAGPrefixHoleRepairsPart5
public import Rubik.OddHTMKernelAGPrefixHoleRepairsPart6
public import Rubik.OddHTMKernelAGPrefixHoleRepairsPart7
public import Rubik.OddHTMKernelAGPrefixHoleRepairsPart8

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def agPrefixHoleWords : List CosetSolutionWord :=
  agPrefixHoleWordsPart0 ++ agPrefixHoleWordsPart1 ++ agPrefixHoleWordsPart2 ++ agPrefixHoleWordsPart3 ++ agPrefixHoleWordsPart4 ++ agPrefixHoleWordsPart5 ++ agPrefixHoleWordsPart6 ++ agPrefixHoleWordsPart7 ++ agPrefixHoleWordsPart8

private theorem agPrefixHoleWords_checked :
    agPrefixHoleWords.all (CosetSolutionWord.check [8, 2] 18) = true := by
  simp only [agPrefixHoleWords, List.all_append, Bool.and_self,
    agPrefixHoleWordsPart0_checked, agPrefixHoleWordsPart1_checked, agPrefixHoleWordsPart2_checked, agPrefixHoleWordsPart3_checked, agPrefixHoleWordsPart4_checked, agPrefixHoleWordsPart5_checked, agPrefixHoleWordsPart6_checked, agPrefixHoleWordsPart7_checked, agPrefixHoleWordsPart8_checked]

private theorem agPrefixHoleWords_positions :
    agPrefixHoleWords.map CosetSolutionWord.position = aPrefixHolePositions := by
  decide +kernel

private theorem agPrefixUndo_correct :
    eval action (([8, 2] : List (Fin 18)).map turnAt) = (eval action (agPrefix.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

theorem agPrefixHoleRepairs_sound (c : Fin 40320) :
    CosetRowSound (eval action (agPrefix.map turnAt)) 18 c (aPrefixHoles c) := by
  have sound := CosetSolutionWord.rows_sound agPrefixUndo_correct agPrefixHoleWords_checked c
  simpa only [CosetSolutionWord.rows, aPrefixHoles, ← agPrefixHoleWords_positions,
    List.map_map, Function.comp_def] using sound

theorem agPrefix_solved_from_masked_rows
    (rows : ∀ c, CosetRowSound (eval action (aPrefix.map turnAt)) 17 c (physicalBits ^^^ aPrefixHoles c))
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action (agPrefix.map turnAt))) : SolvedBy 18 g :=
  aPrefixExtension_solved_of_repairs [6] rows agPrefixHoleRepairs_sound reachable phase

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
