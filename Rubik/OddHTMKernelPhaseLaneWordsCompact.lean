module

public import Rubik.OddHTMFastPhaseWord
public import Rubik.OddHTMKernelFastRepairLanes
public import Rubik.OddHTMKernelPhaseLaneWords

/-! Use the compact word and lane checks on saved subgroup witnesses. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

def checkSubgroupWordCompact (radius : Nat) (word : CosetSolutionWord) : Bool :=
  decide (word.length ≤ radius) && checkCompactPhaseSolution word.length word.code word.position

theorem checkSubgroupWordCompact_eq (radius : Nat) :
    checkSubgroupWordCompact radius = checkSubgroupWord radius := by
  funext word
  simp only [checkSubgroupWordCompact, checkSubgroupWord, checkCompactPhaseSolution_eq]

def solutionWordLanesFast (words : List CosetSolutionWord) (corner : Fin 40320) : RawLanes :=
  Vector.ofFn (cosetRepairLaneFast (words.map CosetSolutionWord.position) corner)

theorem solutionWordLanesFast_eq (words : List CosetSolutionWord) (corner : Fin 40320) :
    solutionWordLanesFast words corner = solutionWordLanes words corner := by
  unfold solutionWordLanesFast solutionWordLanes
  rw [show cosetRepairLaneFast (words.map CosetSolutionWord.position) corner =
    cosetRepairLane (words.map CosetSolutionWord.position) corner from funext (cosetRepairLaneFast_eq _ _)]

def SubgroupLaneWordRow.checkCompact (radius : Nat) (row : SubgroupLaneWordRow) : Bool :=
  row.words.all (checkSubgroupWordCompact radius) && decide (row.lanes = solutionWordLanesFast row.words row.corner)

theorem SubgroupLaneWordRow.checkCompact_eq (radius : Nat) :
    SubgroupLaneWordRow.checkCompact radius = SubgroupLaneWordRow.check radius := by
  funext row
  simp only [SubgroupLaneWordRow.checkCompact, SubgroupLaneWordRow.check, checkSubgroupWordCompact_eq,
    solutionWordLanesFast_eq]

theorem savedLaneWordRows_sound_compact {radius : Nat} {rows : List SubgroupLaneWordRow}
    (checked : rows.all (SubgroupLaneWordRow.checkCompact radius) = true) (corner : Fin 40320) :
    RawLaneSound radius corner (savedLaneWordRows rows corner) :=
  savedLaneWordRows_sound (by simpa only [SubgroupLaneWordRow.checkCompact_eq] using checked) corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
