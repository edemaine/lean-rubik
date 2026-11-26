module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart3
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions12 : ADPBQColumnExceptions := [
  (18, [⟨0, 29810, 4, false, 17900⟩, ⟨1, 794, 10, false, 290⟩, ⟨2, 29780, 15, true, 1412⟩, ⟨3, 786, 0, false, 786⟩, ⟨4, 33000, 12, false, 2762⟩, ⟨5, 19508, 7, false, 1052⟩, ⟨7, 15186, 14, false, 290⟩, ⟨8, 33090, 12, true, 1412⟩, ⟨9, 17352, 7, false, 1032⟩, ⟨10, 31634, 4, false, 1052⟩, ⟨11, 2472, 10, false, 1032⟩, ⟨13, 4988, 10, false, 1052⟩, ⟨14, 30842, 4, false, 1032⟩, ⟨15, 26226, 14, false, 1052⟩, ⟨21, 29780, 15, true, 1412⟩, ⟨23, 27452, 7, false, 1388⟩, ⟨24, 794, 10, false, 290⟩, ⟨25, 786, 0, false, 786⟩, ⟨31, 32468, 7, true, 1412⟩, ⟨32, 29780, 15, true, 1412⟩, ⟨44, 32468, 7, true, 1412⟩, ⟨52, 962, 6, false, 290⟩, ⟨101, 12656, 9, true, 1169⟩])
]

def depthFiveADPBQColumnBlock12 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock12 depthFiveADPBQColumnExceptions12

private theorem depthFiveADPBQColumnBlock12_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 12 depthFiveADMHQColumnBlock12 depthFiveADPBQColumnExceptions12 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock12_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 12 depthFiveADPBQColumnBlock12 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock12_checked depthFiveADPBQColumnBlock12_reuse

def depthFiveADPBQColumnExceptions13 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock13 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock13 depthFiveADPBQColumnExceptions13

private theorem depthFiveADPBQColumnBlock13_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 13 depthFiveADMHQColumnBlock13 depthFiveADPBQColumnExceptions13 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock13_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 13 depthFiveADPBQColumnBlock13 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock13_checked depthFiveADPBQColumnBlock13_reuse

def depthFiveADPBQColumnExceptions14 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock14 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock14 depthFiveADPBQColumnExceptions14

private theorem depthFiveADPBQColumnBlock14_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 14 depthFiveADMHQColumnBlock14 depthFiveADPBQColumnExceptions14 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock14_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 14 depthFiveADPBQColumnBlock14 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock14_checked depthFiveADPBQColumnBlock14_reuse

def depthFiveADPBQColumnExceptions15 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock15 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock15 depthFiveADPBQColumnExceptions15

private theorem depthFiveADPBQColumnBlock15_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 15 depthFiveADMHQColumnBlock15 depthFiveADPBQColumnExceptions15 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock15_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 15 depthFiveADPBQColumnBlock15 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock15_checked depthFiveADPBQColumnBlock15_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
