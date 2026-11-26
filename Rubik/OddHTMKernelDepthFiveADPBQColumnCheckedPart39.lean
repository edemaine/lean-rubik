module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart39
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions156 : ADPBQColumnExceptions := [
  (22, [⟨0, 21308, 4, true, 8938⟩, ⟨1, 7541, 9, false, 6053⟩, ⟨2, 20589, 11, false, 3045⟩, ⟨3, 10006, 14, true, 1149⟩, ⟨5, 10245, 11, false, 1869⟩, ⟨6, 12461, 9, false, 6454⟩, ⟨7, 14566, 14, true, 1893⟩, ⟨8, 36552, 3, false, 451⟩, ⟨9, 10297, 3, false, 173⟩, ⟨11, 5857, 3, false, 214⟩, ⟨13, 5805, 0, false, 5805⟩, ⟨15, 24946, 14, true, 885⟩, ⟨117, 17081, 11, false, 6233⟩])
]

def depthFiveADPBQColumnBlock156 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock156 depthFiveADPBQColumnExceptions156

private theorem depthFiveADPBQColumnBlock156_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 156 depthFiveADMHQColumnBlock156 depthFiveADPBQColumnExceptions156 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock156_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 156 depthFiveADPBQColumnBlock156 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock156_checked depthFiveADPBQColumnBlock156_reuse

def depthFiveADPBQColumnExceptions157 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock157 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock157 depthFiveADPBQColumnExceptions157

private theorem depthFiveADPBQColumnBlock157_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 157 depthFiveADMHQColumnBlock157 depthFiveADPBQColumnExceptions157 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock157_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 157 depthFiveADPBQColumnBlock157 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock157_checked depthFiveADPBQColumnBlock157_reuse

def depthFiveADPBQColumnExceptions158 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock158 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock158 depthFiveADPBQColumnExceptions158

private theorem depthFiveADPBQColumnBlock158_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 158 depthFiveADMHQColumnBlock158 depthFiveADPBQColumnExceptions158 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock158_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 158 depthFiveADPBQColumnBlock158 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock158_checked depthFiveADPBQColumnBlock158_reuse

def depthFiveADPBQColumnExceptions159 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock159 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock159 depthFiveADPBQColumnExceptions159

private theorem depthFiveADPBQColumnBlock159_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 159 depthFiveADMHQColumnBlock159 depthFiveADPBQColumnExceptions159 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock159_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 159 depthFiveADPBQColumnBlock159 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock159_checked depthFiveADPBQColumnBlock159_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
