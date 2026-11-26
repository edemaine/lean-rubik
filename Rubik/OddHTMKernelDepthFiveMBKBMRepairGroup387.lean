module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch83
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch84
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup387 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart691 ++
  depthFiveMBKBMRepairPart692 ++
  depthFiveMBKBMRepairPart693 ++
  depthFiveMBKBMRepairPart694 ++
  depthFiveMBKBMRepairPart695 ++
  depthFiveMBKBMRepairPart696 ++
  depthFiveMBKBMRepairPart697 ++
  depthFiveMBKBMRepairPart698 ++
  depthFiveMBKBMRepairPart699

theorem depthFiveMBKBMRepairGroup387_checked :
    depthFiveMBKBMRepairGroup387.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup387, List.all_append, depthFiveMBKBMRepairPart691_checked, depthFiveMBKBMRepairPart692_checked, depthFiveMBKBMRepairPart693_checked, depthFiveMBKBMRepairPart694_checked, depthFiveMBKBMRepairPart695_checked, depthFiveMBKBMRepairPart696_checked, depthFiveMBKBMRepairPart697_checked, depthFiveMBKBMRepairPart698_checked, depthFiveMBKBMRepairPart699_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
