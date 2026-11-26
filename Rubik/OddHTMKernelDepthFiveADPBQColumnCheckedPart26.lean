module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart26
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions104 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock104 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock104 depthFiveADPBQColumnExceptions104

private theorem depthFiveADPBQColumnBlock104_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 104 depthFiveADMHQColumnBlock104 depthFiveADPBQColumnExceptions104 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock104_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 104 depthFiveADPBQColumnBlock104 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock104_checked depthFiveADPBQColumnBlock104_reuse

def depthFiveADPBQColumnExceptions105 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock105 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock105 depthFiveADPBQColumnExceptions105

private theorem depthFiveADPBQColumnBlock105_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 105 depthFiveADMHQColumnBlock105 depthFiveADPBQColumnExceptions105 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock105_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 105 depthFiveADPBQColumnBlock105 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock105_checked depthFiveADPBQColumnBlock105_reuse

def depthFiveADPBQColumnExceptions106 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock106 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock106 depthFiveADPBQColumnExceptions106

private theorem depthFiveADPBQColumnBlock106_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 106 depthFiveADMHQColumnBlock106 depthFiveADPBQColumnExceptions106 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock106_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 106 depthFiveADPBQColumnBlock106 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock106_checked depthFiveADPBQColumnBlock106_reuse

def depthFiveADPBQColumnExceptions107 : ADPBQColumnExceptions := [
  (33, [⟨0, 24087, 5, false, 6881⟩, ⟨1, 7062, 3, false, 5510⟩, ⟨3, 6881, 0, false, 6881⟩, ⟨4, 38299, 13, false, 5510⟩, ⟨5, 14073, 4, false, 6993⟩, ⟨6, 11382, 8, false, 5510⟩, ⟨7, 11201, 11, false, 6881⟩, ⟨8, 38819, 9, false, 6881⟩, ⟨10, 37327, 8, true, 5200⟩, ⟨11, 8517, 7, false, 6993⟩, ⟨12, 22456, 13, true, 5200⟩, ⟨13, 9025, 0, false, 9025⟩, ⟨20, 6899, 5, true, 6635⟩, ⟨26, 24102, 6, false, 5429⟩, ⟨29, 14073, 4, false, 6993⟩, ⟨43, 37327, 8, true, 5200⟩, ⟨44, 11219, 9, false, 6639⟩, ⟨50, 7047, 0, false, 7047⟩, ⟨86, 38694, 14, false, 5429⟩, ⟨105, 24172, 10, false, 5429⟩])
]

def depthFiveADPBQColumnBlock107 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock107 depthFiveADPBQColumnExceptions107

private theorem depthFiveADPBQColumnBlock107_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 107 depthFiveADMHQColumnBlock107 depthFiveADPBQColumnExceptions107 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock107_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 107 depthFiveADPBQColumnBlock107 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock107_checked depthFiveADPBQColumnBlock107_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
