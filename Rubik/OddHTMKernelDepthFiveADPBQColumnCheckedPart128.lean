module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart128
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions512 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock512 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock512 depthFiveADPBQColumnExceptions512

private theorem depthFiveADPBQColumnBlock512_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 512 depthFiveADMHQColumnBlock512 depthFiveADPBQColumnExceptions512 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock512_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 512 depthFiveADPBQColumnBlock512 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock512_checked depthFiveADPBQColumnBlock512_reuse

def depthFiveADPBQColumnExceptions513 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock513 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock513 depthFiveADPBQColumnExceptions513

private theorem depthFiveADPBQColumnBlock513_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 513 depthFiveADMHQColumnBlock513 depthFiveADPBQColumnExceptions513 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock513_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 513 depthFiveADPBQColumnBlock513 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock513_checked depthFiveADPBQColumnBlock513_reuse

def depthFiveADPBQColumnExceptions514 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock514 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock514 depthFiveADPBQColumnExceptions514

private theorem depthFiveADPBQColumnBlock514_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 514 depthFiveADMHQColumnBlock514 depthFiveADPBQColumnExceptions514 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock514_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 514 depthFiveADPBQColumnBlock514 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock514_checked depthFiveADPBQColumnBlock514_reuse

def depthFiveADPBQColumnExceptions515 : ADPBQColumnExceptions := [
  (40, [⟨0, 15194, 9, false, 1338⟩, ⟨1, 29780, 15, true, 1412⟩, ⟨2, 794, 10, false, 290⟩, ⟨4, 786, 0, false, 786⟩, ⟨6, 29810, 4, false, 17900⟩, ⟨7, 33090, 12, true, 1412⟩, ⟨8, 15186, 14, false, 290⟩, ⟨9, 4988, 10, false, 1052⟩, ⟨10, 25458, 14, false, 1032⟩, ⟨11, 19508, 7, false, 1052⟩, ⟨12, 31634, 4, false, 1052⟩, ⟨13, 17352, 7, false, 1032⟩, ⟨14, 26226, 14, false, 1052⟩, ⟨15, 30842, 4, false, 1032⟩, ⟨24, 29780, 15, true, 1412⟩, ⟨31, 15738, 2, false, 290⟩, ⟨33, 620, 11, true, 68⟩, ⟨37, 786, 0, false, 786⟩, ⟨41, 16080, 9, true, 68⟩, ⟨50, 962, 6, false, 290⟩, ⟨54, 32468, 7, true, 1412⟩, ⟨114, 12958, 5, false, 1917⟩]),
  (60, [⟨2, 810, 0, false, 810⟩, ⟨4, 770, 10, true, 290⟩, ⟨5, 2492, 0, true, 1388⟩, ⟨6, 29826, 14, false, 1412⟩, ⟨8, 15170, 6, false, 978⟩, ⟨9, 4968, 4, false, 68⟩, ⟨10, 25442, 15, false, 68⟩, ⟨11, 19488, 14, false, 68⟩, ⟨12, 31650, 3, true, 1388⟩, ⟨14, 26210, 9, true, 1388⟩, ⟨15, 30858, 2, false, 68⟩, ⟨16, 33020, 15, false, 1412⟩, ⟨24, 29760, 14, false, 810⟩, ⟨25, 33020, 15, false, 1412⟩, ⟨115, 20543, 2, false, 2267⟩])
]

def depthFiveADPBQColumnBlock515 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock515 depthFiveADPBQColumnExceptions515

private theorem depthFiveADPBQColumnBlock515_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 515 depthFiveADMHQColumnBlock515 depthFiveADPBQColumnExceptions515 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock515_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 515 depthFiveADPBQColumnBlock515 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock515_checked depthFiveADPBQColumnBlock515_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
