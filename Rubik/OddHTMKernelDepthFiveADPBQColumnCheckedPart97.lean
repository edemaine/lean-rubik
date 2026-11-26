module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart97
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions388 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock388 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock388 depthFiveADPBQColumnExceptions388

private theorem depthFiveADPBQColumnBlock388_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 388 depthFiveADMHQColumnBlock388 depthFiveADPBQColumnExceptions388 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock388_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 388 depthFiveADPBQColumnBlock388 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock388_checked depthFiveADPBQColumnBlock388_reuse

def depthFiveADPBQColumnExceptions389 : ADPBQColumnExceptions := [
  (50, [⟨0, 5805, 0, false, 5805⟩, ⟨2, 10245, 11, false, 1869⟩, ⟨3, 24946, 14, true, 885⟩, ⟨4, 10297, 3, false, 173⟩, ⟨5, 20589, 11, false, 3045⟩, ⟨7, 24910, 14, true, 3095⟩, ⟨8, 5857, 3, false, 214⟩, ⟨9, 35833, 2, true, 163⟩, ⟨10, 7541, 9, false, 6053⟩, ⟨11, 36552, 3, false, 451⟩, ⟨12, 14566, 14, true, 1893⟩, ⟨14, 12461, 9, false, 6454⟩])
]

def depthFiveADPBQColumnBlock389 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock389 depthFiveADPBQColumnExceptions389

private theorem depthFiveADPBQColumnBlock389_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 389 depthFiveADMHQColumnBlock389 depthFiveADPBQColumnExceptions389 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock389_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 389 depthFiveADPBQColumnBlock389 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock389_checked depthFiveADPBQColumnBlock389_reuse

def depthFiveADPBQColumnExceptions390 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock390 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock390 depthFiveADPBQColumnExceptions390

private theorem depthFiveADPBQColumnBlock390_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 390 depthFiveADMHQColumnBlock390 depthFiveADPBQColumnExceptions390 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock390_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 390 depthFiveADPBQColumnBlock390 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock390_checked depthFiveADPBQColumnBlock390_reuse

def depthFiveADPBQColumnExceptions391 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock391 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock391 depthFiveADPBQColumnExceptions391

private theorem depthFiveADPBQColumnBlock391_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 391 depthFiveADMHQColumnBlock391 depthFiveADPBQColumnExceptions391 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock391_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 391 depthFiveADPBQColumnBlock391 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock391_checked depthFiveADPBQColumnBlock391_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
