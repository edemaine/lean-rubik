module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch15
public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch16
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup86 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart149 ++
  depthFiveMBKBMRepairPart150 ++
  depthFiveMBKBMRepairPart151 ++
  depthFiveMBKBMRepairPart152 ++
  depthFiveMBKBMRepairPart153 ++
  depthFiveMBKBMRepairPart154 ++
  depthFiveMBKBMRepairPart155 ++
  depthFiveMBKBMRepairPart156 ++
  depthFiveMBKBMRepairPart157 ++
  depthFiveMBKBMRepairPart158

theorem depthFiveMBKBMRepairGroup86_checked :
    depthFiveMBKBMRepairGroup86.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup86, List.all_append, depthFiveMBKBMRepairPart149_checked, depthFiveMBKBMRepairPart150_checked, depthFiveMBKBMRepairPart151_checked, depthFiveMBKBMRepairPart152_checked, depthFiveMBKBMRepairPart153_checked, depthFiveMBKBMRepairPart154_checked, depthFiveMBKBMRepairPart155_checked, depthFiveMBKBMRepairPart156_checked, depthFiveMBKBMRepairPart157_checked, depthFiveMBKBMRepairPart158_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
