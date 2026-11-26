module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch52
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch53
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup252 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart443 ++
  depthFiveMBKBMRepairPart444 ++
  depthFiveMBKBMRepairPart445 ++
  depthFiveMBKBMRepairPart446 ++
  depthFiveMBKBMRepairPart447 ++
  depthFiveMBKBMRepairPart448 ++
  depthFiveMBKBMRepairPart449

theorem depthFiveMBKBMRepairGroup252_checked :
    depthFiveMBKBMRepairGroup252.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup252, List.all_append, depthFiveMBKBMRepairPart443_checked, depthFiveMBKBMRepairPart444_checked, depthFiveMBKBMRepairPart445_checked, depthFiveMBKBMRepairPart446_checked, depthFiveMBKBMRepairPart447_checked, depthFiveMBKBMRepairPart448_checked, depthFiveMBKBMRepairPart449_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
