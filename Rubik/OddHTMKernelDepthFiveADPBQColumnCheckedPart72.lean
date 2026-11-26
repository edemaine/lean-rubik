module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart72
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions288 : ADPBQColumnExceptions := [
  (33, [⟨0, 34127, 1, false, 9537⟩, ⟨1, 19236, 6, false, 3647⟩, ⟨2, 31940, 2, false, 12332⟩, ⟨3, 18465, 2, false, 9537⟩, ⟨4, 27240, 4, false, 2236⟩, ⟨5, 33188, 7, true, 1387⟩, ⟨6, 3636, 3, false, 2244⟩, ⟨7, 2985, 7, false, 2241⟩, ⟨8, 28780, 5, true, 2241⟩, ⟨9, 28872, 6, false, 2064⟩, ⟨10, 17202, 14, true, 1186⟩, ⟨11, 29354, 4, true, 1186⟩, ⟨12, 1796, 10, true, 1387⟩, ⟨13, 33546, 1, false, 6306⟩, ⟨14, 2064, 0, false, 2064⟩, ⟨15, 16898, 11, false, 6306⟩, ⟨16, 18465, 2, false, 9537⟩, ⟨18, 34116, 3, false, 2241⟩, ⟨25, 18465, 2, false, 9537⟩, ⟨29, 33188, 7, true, 1387⟩, ⟨32, 31940, 2, false, 12332⟩, ⟨33, 18821, 8, true, 1186⟩, ⟨39, 34530, 3, true, 1382⟩, ⟨42, 29354, 4, true, 1186⟩, ⟨43, 17202, 14, true, 1186⟩, ⟨45, 17202, 14, true, 1186⟩, ⟨56, 34530, 3, true, 1382⟩, ⟨67, 1796, 10, true, 1387⟩, ⟨109, 33465, 2, false, 7415⟩])
]

def depthFiveADPBQColumnBlock288 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock288 depthFiveADPBQColumnExceptions288

private theorem depthFiveADPBQColumnBlock288_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 288 depthFiveADMHQColumnBlock288 depthFiveADPBQColumnExceptions288 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock288_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 288 depthFiveADPBQColumnBlock288 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock288_checked depthFiveADPBQColumnBlock288_reuse

def depthFiveADPBQColumnExceptions289 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock289 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock289 depthFiveADPBQColumnExceptions289

private theorem depthFiveADPBQColumnBlock289_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 289 depthFiveADMHQColumnBlock289 depthFiveADPBQColumnExceptions289 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock289_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 289 depthFiveADPBQColumnBlock289 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock289_checked depthFiveADPBQColumnBlock289_reuse

def depthFiveADPBQColumnExceptions290 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock290 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock290 depthFiveADPBQColumnExceptions290

private theorem depthFiveADPBQColumnBlock290_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 290 depthFiveADMHQColumnBlock290 depthFiveADPBQColumnExceptions290 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock290_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 290 depthFiveADPBQColumnBlock290 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock290_checked depthFiveADPBQColumnBlock290_reuse

def depthFiveADPBQColumnExceptions291 : ADPBQColumnExceptions := [
  (62, [⟨0, 33848, 1, false, 173⟩, ⟨2, 31880, 9, false, 1869⟩, ⟨4, 26821, 5, false, 5805⟩, ⟨5, 33566, 9, false, 3045⟩, ⟨6, 3899, 10, true, 885⟩, ⟨7, 3567, 10, true, 3095⟩, ⟨8, 28093, 1, false, 214⟩, ⟨10, 16861, 11, false, 6053⟩, ⟨11, 28810, 1, false, 451⟩, ⟨12, 2123, 10, true, 1893⟩, ⟨13, 33134, 6, true, 163⟩, ⟨15, 17240, 11, false, 6454⟩])
]

def depthFiveADPBQColumnBlock291 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock291 depthFiveADPBQColumnExceptions291

private theorem depthFiveADPBQColumnBlock291_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 291 depthFiveADMHQColumnBlock291 depthFiveADPBQColumnExceptions291 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock291_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 291 depthFiveADPBQColumnBlock291 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock291_checked depthFiveADPBQColumnBlock291_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
