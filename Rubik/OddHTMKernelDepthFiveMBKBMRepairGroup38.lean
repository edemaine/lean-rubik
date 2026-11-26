module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch4
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup38 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart63 ++
  depthFiveMBKBMRepairPart64 ++
  depthFiveMBKBMRepairPart65 ++
  depthFiveMBKBMRepairPart66 ++
  depthFiveMBKBMRepairPart67 ++
  depthFiveMBKBMRepairPart68 ++
  depthFiveMBKBMRepairPart69

theorem depthFiveMBKBMRepairGroup38_checked :
    depthFiveMBKBMRepairGroup38.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup38, List.all_append, depthFiveMBKBMRepairPart63_checked, depthFiveMBKBMRepairPart64_checked, depthFiveMBKBMRepairPart65_checked, depthFiveMBKBMRepairPart66_checked, depthFiveMBKBMRepairPart67_checked, depthFiveMBKBMRepairPart68_checked, depthFiveMBKBMRepairPart69_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
