module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch8
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch9
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup52 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart93 ++
  depthFiveMBKBMRepairPart94 ++
  depthFiveMBKBMRepairPart95 ++
  depthFiveMBKBMRepairPart96 ++
  depthFiveMBKBMRepairPart97 ++
  depthFiveMBKBMRepairPart98

theorem depthFiveMBKBMRepairGroup52_checked :
    depthFiveMBKBMRepairGroup52.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup52, List.all_append, depthFiveMBKBMRepairPart93_checked, depthFiveMBKBMRepairPart94_checked, depthFiveMBKBMRepairPart95_checked, depthFiveMBKBMRepairPart96_checked, depthFiveMBKBMRepairPart97_checked, depthFiveMBKBMRepairPart98_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
