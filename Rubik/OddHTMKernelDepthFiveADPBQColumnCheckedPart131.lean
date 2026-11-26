module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart131
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions524 : ADPBQColumnExceptions := [
  (10, [⟨0, 16898, 11, false, 6306⟩, ⟨1, 29354, 4, true, 1186⟩, ⟨2, 1796, 10, true, 1387⟩, ⟨3, 33546, 1, false, 6306⟩, ⟨4, 2064, 0, false, 2064⟩, ⟨6, 28872, 6, false, 2064⟩, ⟨7, 33188, 7, true, 1387⟩, ⟨8, 17202, 14, true, 1186⟩, ⟨9, 3636, 3, false, 2244⟩, ⟨10, 28780, 5, true, 2241⟩, ⟨11, 19236, 6, false, 3647⟩, ⟨12, 31940, 2, false, 12332⟩, ⟨13, 18465, 2, false, 9537⟩, ⟨14, 27240, 4, false, 2236⟩, ⟨15, 34127, 1, false, 9537⟩, ⟨21, 1796, 10, true, 1387⟩, ⟨24, 29354, 4, true, 1186⟩, ⟨30, 32394, 3, true, 1387⟩, ⟨31, 18046, 7, false, 297⟩, ⟨32, 1796, 10, true, 1387⟩, ⟨35, 17202, 14, true, 1186⟩, ⟨48, 33188, 7, true, 1387⟩, ⟨52, 26906, 9, true, 1382⟩, ⟨54, 34530, 3, true, 1382⟩, ⟨55, 18465, 2, false, 9537⟩, ⟨89, 33465, 2, false, 7415⟩])
]

def depthFiveADPBQColumnBlock524 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock524 depthFiveADPBQColumnExceptions524

private theorem depthFiveADPBQColumnBlock524_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 524 depthFiveADMHQColumnBlock524 depthFiveADPBQColumnExceptions524 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock524_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 524 depthFiveADPBQColumnBlock524 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock524_checked depthFiveADPBQColumnBlock524_reuse

def depthFiveADPBQColumnExceptions525 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock525 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock525 depthFiveADPBQColumnExceptions525

private theorem depthFiveADPBQColumnBlock525_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 525 depthFiveADMHQColumnBlock525 depthFiveADPBQColumnExceptions525 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock525_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 525 depthFiveADPBQColumnBlock525 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock525_checked depthFiveADPBQColumnBlock525_reuse

def depthFiveADPBQColumnExceptions526 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock526 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock526 depthFiveADPBQColumnExceptions526

private theorem depthFiveADPBQColumnBlock526_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 526 depthFiveADMHQColumnBlock526 depthFiveADPBQColumnExceptions526 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock526_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 526 depthFiveADPBQColumnBlock526 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock526_checked depthFiveADPBQColumnBlock526_reuse

def depthFiveADPBQColumnExceptions527 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock527 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock527 depthFiveADPBQColumnExceptions527

private theorem depthFiveADPBQColumnBlock527_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 527 depthFiveADMHQColumnBlock527 depthFiveADPBQColumnExceptions527 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock527_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 527 depthFiveADPBQColumnBlock527 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock527_checked depthFiveADPBQColumnBlock527_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
