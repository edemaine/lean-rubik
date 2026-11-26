module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart32
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions128 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock128 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock128 depthFiveADPBQColumnExceptions128

private theorem depthFiveADPBQColumnBlock128_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 128 depthFiveADMHQColumnBlock128 depthFiveADPBQColumnExceptions128 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock128_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 128 depthFiveADPBQColumnBlock128 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock128_checked depthFiveADPBQColumnBlock128_reuse

def depthFiveADPBQColumnExceptions129 : ADPBQColumnExceptions := [
  (30, [⟨1, 9137, 1, false, 1869⟩, ⟨3, 8286, 9, false, 173⟩, ⟨4, 37251, 4, true, 885⟩, ⟨5, 13174, 3, false, 6053⟩, ⟨6, 13817, 13, false, 5805⟩, ⟨7, 13086, 9, false, 214⟩, ⟨8, 40133, 4, true, 3095⟩, ⟨9, 13853, 4, true, 1149⟩, ⟨10, 40097, 1, false, 3045⟩, ⟨11, 9173, 4, true, 1893⟩, ⟨12, 21984, 9, false, 451⟩, ⟨13, 8374, 3, false, 6454⟩, ⟨103, 19263, 5, false, 8927⟩])
]

def depthFiveADPBQColumnBlock129 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock129 depthFiveADPBQColumnExceptions129

private theorem depthFiveADPBQColumnBlock129_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 129 depthFiveADMHQColumnBlock129 depthFiveADPBQColumnExceptions129 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock129_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 129 depthFiveADPBQColumnBlock129 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock129_checked depthFiveADPBQColumnBlock129_reuse

def depthFiveADPBQColumnExceptions130 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock130 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock130 depthFiveADPBQColumnExceptions130

private theorem depthFiveADPBQColumnBlock130_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 130 depthFiveADMHQColumnBlock130 depthFiveADPBQColumnExceptions130 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock130_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 130 depthFiveADPBQColumnBlock130 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock130_checked depthFiveADPBQColumnBlock130_reuse

def depthFiveADPBQColumnExceptions131 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock131 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock131 depthFiveADPBQColumnExceptions131

private theorem depthFiveADPBQColumnBlock131_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 131 depthFiveADMHQColumnBlock131 depthFiveADPBQColumnExceptions131 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock131_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 131 depthFiveADPBQColumnBlock131 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock131_checked depthFiveADPBQColumnBlock131_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
