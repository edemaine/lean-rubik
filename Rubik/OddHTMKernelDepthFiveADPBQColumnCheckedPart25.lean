module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart25
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions100 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock100 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock100 depthFiveADPBQColumnExceptions100

private theorem depthFiveADPBQColumnBlock100_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 100 depthFiveADMHQColumnBlock100 depthFiveADPBQColumnExceptions100 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock100_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 100 depthFiveADPBQColumnBlock100 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock100_checked depthFiveADPBQColumnBlock100_reuse

def depthFiveADPBQColumnExceptions101 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock101 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock101 depthFiveADPBQColumnExceptions101

private theorem depthFiveADPBQColumnBlock101_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 101 depthFiveADMHQColumnBlock101 depthFiveADPBQColumnExceptions101 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock101_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 101 depthFiveADPBQColumnBlock101 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock101_checked depthFiveADPBQColumnBlock101_reuse

def depthFiveADPBQColumnExceptions102 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock102 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock102 depthFiveADPBQColumnExceptions102

private theorem depthFiveADPBQColumnBlock102_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 102 depthFiveADMHQColumnBlock102 depthFiveADPBQColumnExceptions102 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock102_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 102 depthFiveADPBQColumnBlock102 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock102_checked depthFiveADPBQColumnBlock102_reuse

def depthFiveADPBQColumnExceptions103 : ADPBQColumnExceptions := [
  (15, [⟨1, 6616, 0, false, 6616⟩, ⟨3, 6607, 8, false, 5171⟩, ⟨5, 13902, 3, false, 5429⟩, ⟨6, 10936, 11, false, 6616⟩, ⟨7, 10927, 3, false, 5171⟩, ⟨8, 38682, 12, false, 5191⟩, ⟨9, 13121, 2, false, 6881⟩, ⟨10, 37293, 2, true, 6635⟩, ⟨11, 8321, 7, true, 6635⟩, ⟨12, 22705, 5, false, 5429⟩, ⟨13, 9222, 15, false, 5510⟩, ⟨14, 40197, 7, false, 6881⟩, ⟨15, 22009, 10, false, 5510⟩, ⟨18, 23956, 10, true, 5200⟩, ⟨22, 13902, 3, false, 5429⟩, ⟨26, 23956, 10, true, 5200⟩, ⟨29, 13902, 3, false, 5429⟩, ⟨34, 24218, 4, false, 5191⟩, ⟨42, 8321, 7, true, 6635⟩, ⟨45, 37293, 2, true, 6635⟩, ⟨119, 3979, 15, false, 1108⟩]),
  (24, [⟨1, 6607, 8, false, 5171⟩, ⟨3, 6616, 0, false, 6616⟩, ⟨4, 38682, 12, false, 5191⟩, ⟨5, 13917, 10, true, 6635⟩, ⟨6, 10927, 3, false, 5171⟩, ⟨7, 10936, 11, false, 6616⟩, ⟨9, 13105, 2, false, 5510⟩, ⟨10, 37278, 8, false, 5429⟩, ⟨11, 8305, 9, false, 5429⟩, ⟨12, 22721, 15, true, 6635⟩, ⟨13, 9237, 15, false, 6881⟩, ⟨14, 40182, 7, false, 5510⟩, ⟨15, 22025, 10, false, 6881⟩, ⟨22, 13917, 10, true, 6635⟩, ⟨29, 13917, 10, true, 6635⟩, ⟨30, 38868, 2, true, 5200⟩, ⟨40, 8305, 9, false, 5429⟩, ⟨60, 22721, 15, true, 6635⟩, ⟨119, 3974, 6, true, 446⟩])
]

def depthFiveADPBQColumnBlock103 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock103 depthFiveADPBQColumnExceptions103

private theorem depthFiveADPBQColumnBlock103_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 103 depthFiveADMHQColumnBlock103 depthFiveADPBQColumnExceptions103 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock103_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 103 depthFiveADPBQColumnBlock103 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock103_checked depthFiveADPBQColumnBlock103_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
