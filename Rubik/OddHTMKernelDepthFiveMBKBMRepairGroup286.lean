module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch60
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch61
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup286 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart510 ++
  depthFiveMBKBMRepairPart511 ++
  depthFiveMBKBMRepairPart512 ++
  depthFiveMBKBMRepairPart513 ++
  depthFiveMBKBMRepairPart514 ++
  depthFiveMBKBMRepairPart515

theorem depthFiveMBKBMRepairGroup286_checked :
    depthFiveMBKBMRepairGroup286.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup286, List.all_append, depthFiveMBKBMRepairPart510_checked, depthFiveMBKBMRepairPart511_checked, depthFiveMBKBMRepairPart512_checked, depthFiveMBKBMRepairPart513_checked, depthFiveMBKBMRepairPart514_checked, depthFiveMBKBMRepairPart515_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
