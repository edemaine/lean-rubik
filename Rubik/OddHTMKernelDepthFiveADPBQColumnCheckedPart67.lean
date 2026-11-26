module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart67
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions268 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock268 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock268 depthFiveADPBQColumnExceptions268

private theorem depthFiveADPBQColumnBlock268_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 268 depthFiveADMHQColumnBlock268 depthFiveADPBQColumnExceptions268 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock268_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 268 depthFiveADPBQColumnBlock268 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock268_checked depthFiveADPBQColumnBlock268_reuse

def depthFiveADPBQColumnExceptions269 : ADPBQColumnExceptions := [
  (24, [⟨0, 33134, 6, true, 163⟩, ⟨1, 16861, 11, false, 6053⟩, ⟨2, 33566, 9, false, 3045⟩, ⟨3, 17240, 11, false, 6454⟩, ⟨5, 31880, 9, false, 1869⟩, ⟨7, 2123, 10, true, 1893⟩, ⟨8, 28810, 1, false, 451⟩, ⟨9, 26821, 5, false, 5805⟩, ⟨11, 28093, 1, false, 214⟩, ⟨12, 3567, 10, true, 3095⟩, ⟨13, 33848, 1, false, 173⟩, ⟨14, 3899, 10, true, 885⟩])
]

def depthFiveADPBQColumnBlock269 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock269 depthFiveADPBQColumnExceptions269

private theorem depthFiveADPBQColumnBlock269_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 269 depthFiveADMHQColumnBlock269 depthFiveADPBQColumnExceptions269 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock269_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 269 depthFiveADPBQColumnBlock269 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock269_checked depthFiveADPBQColumnBlock269_reuse

def depthFiveADPBQColumnExceptions270 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock270 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock270 depthFiveADPBQColumnExceptions270

private theorem depthFiveADPBQColumnBlock270_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 270 depthFiveADMHQColumnBlock270 depthFiveADPBQColumnExceptions270 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock270_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 270 depthFiveADPBQColumnBlock270 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock270_checked depthFiveADPBQColumnBlock270_reuse

def depthFiveADPBQColumnExceptions271 : ADPBQColumnExceptions := [
  (28, [⟨0, 30858, 2, false, 68⟩, ⟨1, 19488, 14, false, 68⟩, ⟨2, 31650, 3, true, 1388⟩, ⟨3, 17372, 13, true, 1388⟩, ⟨6, 4968, 4, false, 68⟩, ⟨7, 2492, 0, true, 1388⟩, ⟨8, 25442, 15, false, 68⟩, ⟨9, 29826, 14, false, 1412⟩, ⟨10, 15170, 6, false, 978⟩, ⟨11, 29760, 14, false, 810⟩, ⟨12, 810, 0, false, 810⟩, ⟨14, 770, 10, true, 290⟩, ⟨16, 17372, 13, true, 1388⟩, ⟨19, 19488, 14, false, 68⟩, ⟨25, 17372, 13, true, 1388⟩, ⟨28, 600, 2, false, 72⟩])
]

def depthFiveADPBQColumnBlock271 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock271 depthFiveADPBQColumnExceptions271

private theorem depthFiveADPBQColumnBlock271_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 271 depthFiveADMHQColumnBlock271 depthFiveADPBQColumnExceptions271 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock271_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 271 depthFiveADPBQColumnBlock271 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock271_checked depthFiveADPBQColumnBlock271_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
