module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch74
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup346 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart617 ++
  depthFiveMBKBMRepairPart618 ++
  depthFiveMBKBMRepairPart619 ++
  depthFiveMBKBMRepairPart620 ++
  depthFiveMBKBMRepairPart621 ++
  depthFiveMBKBMRepairPart622 ++
  depthFiveMBKBMRepairPart623

theorem depthFiveMBKBMRepairGroup346_checked :
    depthFiveMBKBMRepairGroup346.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup346, List.all_append, depthFiveMBKBMRepairPart617_checked, depthFiveMBKBMRepairPart618_checked, depthFiveMBKBMRepairPart619_checked, depthFiveMBKBMRepairPart620_checked, depthFiveMBKBMRepairPart621_checked, depthFiveMBKBMRepairPart622_checked, depthFiveMBKBMRepairPart623_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
