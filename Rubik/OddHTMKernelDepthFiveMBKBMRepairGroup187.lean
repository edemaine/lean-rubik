module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch38
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch39
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup187 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart335 ++
  depthFiveMBKBMRepairPart336

theorem depthFiveMBKBMRepairGroup187_checked :
    depthFiveMBKBMRepairGroup187.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup187, List.all_append, depthFiveMBKBMRepairPart335_checked, depthFiveMBKBMRepairPart336_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
