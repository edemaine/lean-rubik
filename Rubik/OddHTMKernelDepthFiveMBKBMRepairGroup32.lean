module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch3
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup32 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart50 ++
  depthFiveMBKBMRepairPart51 ++
  depthFiveMBKBMRepairPart52 ++
  depthFiveMBKBMRepairPart53

theorem depthFiveMBKBMRepairGroup32_checked :
    depthFiveMBKBMRepairGroup32.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup32, List.all_append, depthFiveMBKBMRepairPart50_checked, depthFiveMBKBMRepairPart51_checked, depthFiveMBKBMRepairPart52_checked, depthFiveMBKBMRepairPart53_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
