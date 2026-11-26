module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairBatch25
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMRepairGroup125 : List CosetSolutionColumn :=
  depthFiveMBKBMRepairPart224 ++
  depthFiveMBKBMRepairPart225 ++
  depthFiveMBKBMRepairPart226 ++
  depthFiveMBKBMRepairPart227 ++
  depthFiveMBKBMRepairPart228

theorem depthFiveMBKBMRepairGroup125_checked :
    depthFiveMBKBMRepairGroup125.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  simp only [depthFiveMBKBMRepairGroup125, List.all_append, depthFiveMBKBMRepairPart224_checked, depthFiveMBKBMRepairPart225_checked, depthFiveMBKBMRepairPart226_checked, depthFiveMBKBMRepairPart227_checked, depthFiveMBKBMRepairPart228_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
