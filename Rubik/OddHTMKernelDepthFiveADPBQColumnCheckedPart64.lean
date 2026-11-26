module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart64
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions256 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock256 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock256 depthFiveADPBQColumnExceptions256

private theorem depthFiveADPBQColumnBlock256_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 256 depthFiveADMHQColumnBlock256 depthFiveADPBQColumnExceptions256 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock256_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 256 depthFiveADPBQColumnBlock256 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock256_checked depthFiveADPBQColumnBlock256_reuse

def depthFiveADPBQColumnExceptions257 : ADPBQColumnExceptions := [
  (19, [⟨1, 16195, 3, false, 3045⟩, ⟨2, 35264, 1, false, 6053⟩, ⟨4, 27637, 1, false, 6454⟩, ⟨6, 355, 12, true, 163⟩, ⟨7, 627, 11, false, 451⟩, ⟨8, 27399, 7, true, 1893⟩, ⟨10, 16117, 3, false, 1869⟩, ⟨11, 27467, 7, true, 3095⟩, ⟨12, 704, 11, false, 214⟩, ⟨13, 34599, 7, true, 885⟩, ⟨14, 277, 11, false, 173⟩, ⟨15, 16544, 8, false, 5805⟩])
]

def depthFiveADPBQColumnBlock257 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock257 depthFiveADPBQColumnExceptions257

private theorem depthFiveADPBQColumnBlock257_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 257 depthFiveADMHQColumnBlock257 depthFiveADPBQColumnExceptions257 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock257_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 257 depthFiveADPBQColumnBlock257 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock257_checked depthFiveADPBQColumnBlock257_reuse

def depthFiveADPBQColumnExceptions258 : ADPBQColumnExceptions := [
  (32, [⟨0, 34599, 7, true, 885⟩, ⟨1, 16117, 3, false, 1869⟩, ⟨3, 16544, 8, false, 5805⟩, ⟨5, 35264, 1, false, 6053⟩, ⟨6, 277, 11, false, 173⟩, ⟨7, 704, 11, false, 214⟩, ⟨8, 27467, 7, true, 3095⟩, ⟨9, 27637, 1, false, 6454⟩, ⟨10, 16195, 3, false, 3045⟩, ⟨11, 27399, 7, true, 1893⟩, ⟨12, 627, 11, false, 451⟩, ⟨13, 34667, 7, true, 1149⟩])
]

def depthFiveADPBQColumnBlock258 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock258 depthFiveADPBQColumnExceptions258

private theorem depthFiveADPBQColumnBlock258_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 258 depthFiveADMHQColumnBlock258 depthFiveADPBQColumnExceptions258 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock258_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 258 depthFiveADPBQColumnBlock258 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock258_checked depthFiveADPBQColumnBlock258_reuse

def depthFiveADPBQColumnExceptions259 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock259 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock259 depthFiveADPBQColumnExceptions259

private theorem depthFiveADPBQColumnBlock259_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 259 depthFiveADMHQColumnBlock259 depthFiveADPBQColumnExceptions259 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock259_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 259 depthFiveADPBQColumnBlock259 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock259_checked depthFiveADPBQColumnBlock259_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
