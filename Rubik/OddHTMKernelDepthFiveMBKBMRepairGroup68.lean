module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch11
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch12
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup68 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart118 ++
  depthFiveMBKBMRepairPart119 ++
  depthFiveMBKBMRepairPart120 ++
  depthFiveMBKBMRepairPart121 ++
  depthFiveMBKBMRepairPart122 ++
  depthFiveMBKBMRepairPart123 ++
  depthFiveMBKBMRepairPart124 ++
  depthFiveMBKBMRepairPart125 ++
  depthFiveMBKBMRepairPart126 ++
  depthFiveMBKBMRepairPart127

theorem depthFiveMBKBMRepairGroup68_checked :
    depthFiveMBKBMRepairGroup68.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup68, List.all_append, depthFiveMBKBMRepairPart118_checked, depthFiveMBKBMRepairPart119_checked, depthFiveMBKBMRepairPart120_checked, depthFiveMBKBMRepairPart121_checked, depthFiveMBKBMRepairPart122_checked, depthFiveMBKBMRepairPart123_checked, depthFiveMBKBMRepairPart124_checked, depthFiveMBKBMRepairPart125_checked, depthFiveMBKBMRepairPart126_checked, depthFiveMBKBMRepairPart127_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
