module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart66
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions264 : ADPBQColumnExceptions := [
  (2, [⟨0, 33546, 1, false, 6306⟩, ⟨1, 17202, 14, true, 1186⟩, ⟨2, 33188, 7, true, 1387⟩, ⟨3, 16898, 11, false, 6306⟩, ⟨4, 28872, 6, false, 2064⟩, ⟨5, 31940, 2, false, 12332⟩, ⟨6, 2064, 0, false, 2064⟩, ⟨7, 1796, 10, true, 1387⟩, ⟨8, 29354, 4, true, 1186⟩, ⟨9, 27240, 4, false, 2236⟩, ⟨10, 19236, 6, false, 3647⟩, ⟨11, 28780, 5, true, 2241⟩, ⟨12, 2985, 7, false, 2241⟩, ⟨13, 34127, 1, false, 9537⟩, ⟨14, 3636, 3, false, 2244⟩, ⟨15, 18465, 2, false, 9537⟩, ⟨19, 17202, 14, true, 1186⟩, ⟨21, 33188, 7, true, 1387⟩, ⟨24, 17202, 14, true, 1186⟩, ⟨26, 32394, 3, true, 1387⟩, ⟨35, 29354, 4, true, 1186⟩, ⟨48, 1796, 10, true, 1387⟩, ⟨51, 1796, 10, true, 1387⟩, ⟨52, 34530, 3, true, 1382⟩, ⟨54, 26906, 9, true, 1382⟩, ⟨69, 18465, 2, false, 9537⟩, ⟨82, 33465, 2, false, 7415⟩])
]

def depthFiveADPBQColumnBlock264 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock264 depthFiveADPBQColumnExceptions264

private theorem depthFiveADPBQColumnBlock264_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 264 depthFiveADMHQColumnBlock264 depthFiveADPBQColumnExceptions264 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock264_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 264 depthFiveADPBQColumnBlock264 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock264_checked depthFiveADPBQColumnBlock264_reuse

def depthFiveADPBQColumnExceptions265 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock265 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock265 depthFiveADPBQColumnExceptions265

private theorem depthFiveADPBQColumnBlock265_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 265 depthFiveADMHQColumnBlock265 depthFiveADPBQColumnExceptions265 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock265_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 265 depthFiveADPBQColumnBlock265 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock265_checked depthFiveADPBQColumnBlock265_reuse

def depthFiveADPBQColumnExceptions266 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock266 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock266 depthFiveADPBQColumnExceptions266

private theorem depthFiveADPBQColumnBlock266_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 266 depthFiveADMHQColumnBlock266 depthFiveADPBQColumnExceptions266 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock266_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 266 depthFiveADPBQColumnBlock266 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock266_checked depthFiveADPBQColumnBlock266_reuse

def depthFiveADPBQColumnExceptions267 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock267 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock267 depthFiveADPBQColumnExceptions267

private theorem depthFiveADPBQColumnBlock267_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 267 depthFiveADMHQColumnBlock267 depthFiveADPBQColumnExceptions267 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock267_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 267 depthFiveADPBQColumnBlock267 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock267_checked depthFiveADPBQColumnBlock267_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
