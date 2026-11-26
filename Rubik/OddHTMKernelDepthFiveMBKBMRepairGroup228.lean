module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch47
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup228 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart406 ++
  depthFiveMBKBMRepairPart407

theorem depthFiveMBKBMRepairGroup228_checked :
    depthFiveMBKBMRepairGroup228.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup228, List.all_append, depthFiveMBKBMRepairPart406_checked, depthFiveMBKBMRepairPart407_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
