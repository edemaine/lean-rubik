module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart133
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions532 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock532 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock532 depthFiveADPBQColumnExceptions532

private theorem depthFiveADPBQColumnBlock532_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 532 depthFiveADMHQColumnBlock532 depthFiveADPBQColumnExceptions532 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock532_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 532 depthFiveADPBQColumnBlock532 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock532_checked depthFiveADPBQColumnBlock532_reuse

def depthFiveADPBQColumnExceptions533 : ADPBQColumnExceptions := [
  (15, [⟨0, 18465, 2, false, 9537⟩, ⟨1, 28780, 5, true, 2241⟩, ⟨2, 2985, 7, false, 2241⟩, ⟨3, 34127, 1, false, 9537⟩, ⟨4, 3636, 3, false, 2244⟩, ⟨5, 1796, 10, true, 1387⟩, ⟨6, 27240, 4, false, 2236⟩, ⟨7, 31940, 2, false, 12332⟩, ⟨8, 19236, 6, false, 3647⟩, ⟨9, 2064, 0, false, 2064⟩, ⟨10, 29354, 4, true, 1186⟩, ⟨11, 17202, 14, true, 1186⟩, ⟨12, 33188, 7, true, 1387⟩, ⟨13, 16898, 11, false, 6306⟩, ⟨14, 28872, 6, false, 2064⟩, ⟨22, 1796, 10, true, 1387⟩, ⟨29, 1796, 10, true, 1387⟩, ⟨34, 18465, 2, false, 9537⟩, ⟨36, 34116, 3, false, 2241⟩, ⟨39, 26906, 9, true, 1382⟩, ⟨40, 17202, 14, true, 1186⟩, ⟨41, 18821, 8, true, 1186⟩, ⟨42, 17202, 14, true, 1186⟩, ⟨44, 19247, 5, false, 17615⟩, ⟨45, 29354, 4, true, 1186⟩, ⟨56, 26906, 9, true, 1382⟩, ⟨60, 33188, 7, true, 1387⟩, ⟨110, 33465, 2, false, 7415⟩])
]

def depthFiveADPBQColumnBlock533 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock533 depthFiveADPBQColumnExceptions533

private theorem depthFiveADPBQColumnBlock533_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 533 depthFiveADMHQColumnBlock533 depthFiveADPBQColumnExceptions533 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock533_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 533 depthFiveADPBQColumnBlock533 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock533_checked depthFiveADPBQColumnBlock533_reuse

def depthFiveADPBQColumnExceptions534 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock534 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock534 depthFiveADPBQColumnExceptions534

private theorem depthFiveADPBQColumnBlock534_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 534 depthFiveADMHQColumnBlock534 depthFiveADPBQColumnExceptions534 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock534_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 534 depthFiveADPBQColumnBlock534 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock534_checked depthFiveADPBQColumnBlock534_reuse

def depthFiveADPBQColumnExceptions535 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock535 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock535 depthFiveADPBQColumnExceptions535

private theorem depthFiveADPBQColumnBlock535_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 535 depthFiveADMHQColumnBlock535 depthFiveADPBQColumnExceptions535 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock535_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 535 depthFiveADPBQColumnBlock535 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock535_checked depthFiveADPBQColumnBlock535_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
