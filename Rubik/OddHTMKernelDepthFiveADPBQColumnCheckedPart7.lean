module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart7
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions28 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock28 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock28 depthFiveADPBQColumnExceptions28

private theorem depthFiveADPBQColumnBlock28_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 28 depthFiveADMHQColumnBlock28 depthFiveADPBQColumnExceptions28 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock28_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 28 depthFiveADPBQColumnBlock28 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock28_checked depthFiveADPBQColumnBlock28_reuse

def depthFiveADPBQColumnExceptions29 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock29 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock29 depthFiveADPBQColumnExceptions29

private theorem depthFiveADPBQColumnBlock29_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 29 depthFiveADMHQColumnBlock29 depthFiveADPBQColumnExceptions29 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock29_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 29 depthFiveADPBQColumnBlock29 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock29_checked depthFiveADPBQColumnBlock29_reuse

def depthFiveADPBQColumnExceptions30 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock30 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock30 depthFiveADPBQColumnExceptions30

private theorem depthFiveADPBQColumnBlock30_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 30 depthFiveADMHQColumnBlock30 depthFiveADPBQColumnExceptions30 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock30_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 30 depthFiveADPBQColumnBlock30 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock30_checked depthFiveADPBQColumnBlock30_reuse

def depthFiveADPBQColumnExceptions31 : ADPBQColumnExceptions := [
  (9, [⟨0, 29029, 13, false, 8552⟩, ⟨1, 1869, 0, false, 1869⟩, ⟨3, 1993, 8, false, 173⟩, ⟨5, 18936, 8, false, 451⟩, ⟨6, 16941, 11, false, 5805⟩, ⟨7, 17041, 8, false, 214⟩, ⟨8, 33272, 6, true, 3095⟩, ⟨10, 32096, 6, true, 1893⟩, ⟨11, 3045, 0, false, 3045⟩, ⟨12, 28621, 5, false, 6053⟩, ⟨13, 3817, 10, true, 163⟩, ⟨15, 27205, 5, false, 6454⟩, ⟨32, 29266, 6, true, 6387⟩, ⟨107, 525, 0, true, 449⟩])
]

def depthFiveADPBQColumnBlock31 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock31 depthFiveADPBQColumnExceptions31

private theorem depthFiveADPBQColumnBlock31_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 31 depthFiveADMHQColumnBlock31 depthFiveADPBQColumnExceptions31 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock31_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 31 depthFiveADPBQColumnBlock31 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock31_checked depthFiveADPBQColumnBlock31_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
