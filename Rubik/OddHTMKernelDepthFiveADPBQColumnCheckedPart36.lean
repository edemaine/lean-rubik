module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart36
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions144 : ADPBQColumnExceptions := [
  (6, [⟨0, 22009, 10, false, 5510⟩, ⟨1, 8321, 7, true, 6635⟩, ⟨2, 22705, 5, false, 5429⟩, ⟨3, 9222, 15, false, 5510⟩, ⟨4, 40197, 7, false, 6881⟩, ⟨5, 10927, 3, false, 5171⟩, ⟨6, 13121, 2, false, 6881⟩, ⟨7, 13902, 3, false, 5429⟩, ⟨8, 37293, 2, true, 6635⟩, ⟨10, 38682, 12, false, 5191⟩, ⟨11, 6616, 0, false, 6616⟩, ⟨13, 6607, 8, false, 5171⟩, ⟨15, 24218, 4, false, 5191⟩, ⟨19, 8321, 7, true, 6635⟩, ⟨21, 22705, 5, false, 5429⟩, ⟨24, 8321, 7, true, 6635⟩, ⟨31, 12107, 14, true, 6635⟩, ⟨48, 13902, 3, false, 5429⟩, ⟨51, 13902, 3, false, 5429⟩, ⟨107, 29171, 15, false, 1145⟩]),
  (21, [⟨0, 22025, 10, false, 6881⟩, ⟨1, 8305, 9, false, 5429⟩, ⟨2, 22721, 15, true, 6635⟩, ⟨3, 9237, 15, false, 6881⟩, ⟨4, 40182, 7, false, 5510⟩, ⟨5, 10936, 11, false, 6616⟩, ⟨6, 13105, 2, false, 5510⟩, ⟨7, 13917, 10, true, 6635⟩, ⟨8, 37278, 8, false, 5429⟩, ⟨9, 10927, 3, false, 5171⟩, ⟨10, 38666, 2, false, 9025⟩, ⟨11, 6607, 8, false, 5171⟩, ⟨12, 24218, 4, false, 5191⟩, ⟨19, 8305, 9, false, 5429⟩, ⟨32, 22721, 15, true, 6635⟩, ⟨35, 37278, 8, false, 5429⟩, ⟨41, 6988, 7, true, 5200⟩, ⟨42, 6607, 8, false, 5171⟩, ⟨120, 10454, 15, true, 41⟩])
]

def depthFiveADPBQColumnBlock144 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock144 depthFiveADPBQColumnExceptions144

private theorem depthFiveADPBQColumnBlock144_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 144 depthFiveADMHQColumnBlock144 depthFiveADPBQColumnExceptions144 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock144_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 144 depthFiveADPBQColumnBlock144 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock144_checked depthFiveADPBQColumnBlock144_reuse

def depthFiveADPBQColumnExceptions145 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock145 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock145 depthFiveADPBQColumnExceptions145

private theorem depthFiveADPBQColumnBlock145_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 145 depthFiveADMHQColumnBlock145 depthFiveADPBQColumnExceptions145 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock145_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 145 depthFiveADPBQColumnBlock145 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock145_checked depthFiveADPBQColumnBlock145_reuse

def depthFiveADPBQColumnExceptions146 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock146 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock146 depthFiveADPBQColumnExceptions146

private theorem depthFiveADPBQColumnBlock146_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 146 depthFiveADMHQColumnBlock146 depthFiveADPBQColumnExceptions146 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock146_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 146 depthFiveADPBQColumnBlock146 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock146_checked depthFiveADPBQColumnBlock146_reuse

def depthFiveADPBQColumnExceptions147 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock147 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock147 depthFiveADPBQColumnExceptions147

private theorem depthFiveADPBQColumnBlock147_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 147 depthFiveADMHQColumnBlock147 depthFiveADPBQColumnExceptions147 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock147_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 147 depthFiveADPBQColumnBlock147 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock147_checked depthFiveADPBQColumnBlock147_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
