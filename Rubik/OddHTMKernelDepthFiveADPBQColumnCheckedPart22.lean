module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart22
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions88 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock88 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock88 depthFiveADPBQColumnExceptions88

private theorem depthFiveADPBQColumnBlock88_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 88 depthFiveADMHQColumnBlock88 depthFiveADPBQColumnExceptions88 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock88_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 88 depthFiveADPBQColumnBlock88 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock88_checked depthFiveADPBQColumnBlock88_reuse

def depthFiveADPBQColumnExceptions89 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock89 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock89 depthFiveADPBQColumnExceptions89

private theorem depthFiveADPBQColumnBlock89_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 89 depthFiveADMHQColumnBlock89 depthFiveADPBQColumnExceptions89 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock89_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 89 depthFiveADPBQColumnBlock89 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock89_checked depthFiveADPBQColumnBlock89_reuse

def depthFiveADPBQColumnExceptions90 : ADPBQColumnExceptions := [
  (45, [⟨0, 24946, 14, true, 885⟩, ⟨1, 5857, 3, false, 214⟩, ⟨2, 24910, 14, true, 3095⟩, ⟨3, 5805, 0, false, 5805⟩, ⟨5, 14566, 14, true, 1893⟩, ⟨6, 10297, 3, false, 173⟩, ⟨7, 10245, 11, false, 1869⟩, ⟨9, 12461, 9, false, 6454⟩, ⟨10, 36552, 3, false, 451⟩, ⟨11, 7541, 9, false, 6053⟩, ⟨12, 20589, 11, false, 3045⟩, ⟨13, 10006, 14, true, 1149⟩, ⟨117, 16345, 12, true, 1255⟩])
]

def depthFiveADPBQColumnBlock90 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock90 depthFiveADPBQColumnExceptions90

private theorem depthFiveADPBQColumnBlock90_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 90 depthFiveADMHQColumnBlock90 depthFiveADPBQColumnExceptions90 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock90_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 90 depthFiveADPBQColumnBlock90 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock90_checked depthFiveADPBQColumnBlock90_reuse

def depthFiveADPBQColumnExceptions91 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock91 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock91 depthFiveADPBQColumnExceptions91

private theorem depthFiveADPBQColumnBlock91_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 91 depthFiveADMHQColumnBlock91 depthFiveADPBQColumnExceptions91 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock91_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 91 depthFiveADPBQColumnBlock91 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock91_checked depthFiveADPBQColumnBlock91_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
