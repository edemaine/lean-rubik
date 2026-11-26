module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart16
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions64 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock64 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock64 depthFiveADPBQColumnExceptions64

private theorem depthFiveADPBQColumnBlock64_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 64 depthFiveADMHQColumnBlock64 depthFiveADPBQColumnExceptions64 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock64_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 64 depthFiveADPBQColumnBlock64 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock64_checked depthFiveADPBQColumnBlock64_reuse

def depthFiveADPBQColumnExceptions65 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock65 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock65 depthFiveADPBQColumnExceptions65

private theorem depthFiveADPBQColumnBlock65_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 65 depthFiveADMHQColumnBlock65 depthFiveADPBQColumnExceptions65 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock65_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 65 depthFiveADPBQColumnBlock65 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock65_checked depthFiveADPBQColumnBlock65_reuse

def depthFiveADPBQColumnExceptions66 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock66 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock66 depthFiveADPBQColumnExceptions66

private theorem depthFiveADPBQColumnBlock66_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 66 depthFiveADMHQColumnBlock66 depthFiveADPBQColumnExceptions66 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock66_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 66 depthFiveADPBQColumnBlock66 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock66_checked depthFiveADPBQColumnBlock66_reuse

def depthFiveADPBQColumnExceptions67 : ADPBQColumnExceptions := [
  (32, [⟨0, 26610, 9, false, 17954⟩, ⟨1, 2180, 13, true, 68⟩, ⟨2, 25892, 2, false, 1388⟩, ⟨3, 4320, 4, false, 2⟩, ⟨4, 30528, 2, false, 740⟩, ⟨5, 15792, 8, false, 330⟩, ⟨6, 17540, 8, false, 15932⟩, ⟨7, 20040, 8, true, 68⟩, ⟨8, 31250, 6, false, 1388⟩, ⟨9, 15428, 11, false, 1028⟩, ⟨10, 32402, 13, false, 330⟩, ⟨12, 30186, 5, false, 1028⟩, ⟨13, 1392, 3, false, 330⟩, ⟨15, 29538, 1, false, 330⟩, ⟨22, 15792, 8, false, 330⟩, ⟨35, 31250, 6, false, 1388⟩, ⟨39, 15194, 9, false, 1338⟩, ⟨41, 33090, 12, true, 1412⟩, ⟨48, 20040, 8, true, 68⟩, ⟨59, 15186, 14, false, 290⟩, ⟨91, 15738, 2, false, 290⟩])
]

def depthFiveADPBQColumnBlock67 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock67 depthFiveADPBQColumnExceptions67

private theorem depthFiveADPBQColumnBlock67_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 67 depthFiveADMHQColumnBlock67 depthFiveADPBQColumnExceptions67 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock67_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 67 depthFiveADPBQColumnBlock67 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock67_checked depthFiveADPBQColumnBlock67_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
