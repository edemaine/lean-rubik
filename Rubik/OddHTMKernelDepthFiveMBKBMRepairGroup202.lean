module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch42
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup202 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart362 ++
  depthFiveMBKBMRepairPart363 ++
  depthFiveMBKBMRepairPart364 ++
  depthFiveMBKBMRepairPart365

theorem depthFiveMBKBMRepairGroup202_checked :
    depthFiveMBKBMRepairGroup202.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup202, List.all_append, depthFiveMBKBMRepairPart362_checked, depthFiveMBKBMRepairPart363_checked, depthFiveMBKBMRepairPart364_checked, depthFiveMBKBMRepairPart365_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
