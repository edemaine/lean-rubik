module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart83
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions332 : ADPBQColumnExceptions := [
  (60, [⟨1, 36552, 3, false, 451⟩, ⟨2, 14566, 14, true, 1893⟩, ⟨4, 12461, 9, false, 6454⟩, ⟨5, 24910, 14, true, 3095⟩, ⟨6, 35833, 2, true, 163⟩, ⟨7, 20589, 11, false, 3045⟩, ⟨8, 7541, 9, false, 6053⟩, ⟨10, 5857, 3, false, 214⟩, ⟨12, 10245, 11, false, 1869⟩, ⟨13, 24946, 14, true, 885⟩, ⟨14, 10297, 3, false, 173⟩, ⟨15, 5805, 0, false, 5805⟩, ⟨98, 20075, 8, false, 8927⟩])
]

def depthFiveADPBQColumnBlock332 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock332 depthFiveADPBQColumnExceptions332

private theorem depthFiveADPBQColumnBlock332_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 332 depthFiveADMHQColumnBlock332 depthFiveADPBQColumnExceptions332 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock332_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 332 depthFiveADPBQColumnBlock332 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock332_checked depthFiveADPBQColumnBlock332_reuse

def depthFiveADPBQColumnExceptions333 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock333 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock333 depthFiveADPBQColumnExceptions333

private theorem depthFiveADPBQColumnBlock333_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 333 depthFiveADMHQColumnBlock333 depthFiveADPBQColumnExceptions333 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock333_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 333 depthFiveADPBQColumnBlock333 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock333_checked depthFiveADPBQColumnBlock333_reuse

def depthFiveADPBQColumnExceptions334 : ADPBQColumnExceptions := [
  (31, [⟨0, 9537, 0, false, 9537⟩, ⟨1, 36460, 4, false, 3647⟩, ⟨3, 21407, 7, false, 9537⟩, ⟨5, 24740, 15, true, 1387⟩, ⟨6, 35644, 2, false, 2244⟩, ⟨7, 20663, 2, false, 2241⟩, ⟨8, 7404, 3, true, 2241⟩, ⟨9, 38040, 1, false, 2064⟩, ⟨10, 6194, 6, true, 1186⟩, ⟨11, 37674, 12, true, 1186⟩, ⟨12, 10628, 2, true, 1387⟩, ⟨13, 24626, 10, false, 6306⟩, ⟨14, 10512, 4, false, 2064⟩, ⟨15, 6306, 0, false, 6306⟩, ⟨22, 24740, 15, true, 1387⟩, ⟨23, 7506, 5, true, 1387⟩, ⟨25, 21407, 7, false, 9537⟩, ⟨28, 9532, 5, false, 2241⟩, ⟨29, 24740, 15, true, 1387⟩, ⟨33, 7506, 5, true, 1387⟩, ⟨40, 37674, 12, true, 1186⟩, ⟨43, 6194, 6, true, 1186⟩, ⟨44, 7415, 0, false, 7415⟩, ⟨49, 20552, 9, true, 1186⟩, ⟨61, 38040, 1, false, 2064⟩, ⟨66, 10512, 4, false, 2064⟩, ⟨83, 7590, 5, false, 297⟩])
]

def depthFiveADPBQColumnBlock334 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock334 depthFiveADPBQColumnExceptions334

private theorem depthFiveADPBQColumnBlock334_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 334 depthFiveADMHQColumnBlock334 depthFiveADPBQColumnExceptions334 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock334_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 334 depthFiveADPBQColumnBlock334 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock334_checked depthFiveADPBQColumnBlock334_reuse

def depthFiveADPBQColumnExceptions335 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock335 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock335 depthFiveADPBQColumnExceptions335

private theorem depthFiveADPBQColumnBlock335_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 335 depthFiveADMHQColumnBlock335 depthFiveADPBQColumnExceptions335 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock335_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 335 depthFiveADPBQColumnBlock335 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock335_checked depthFiveADPBQColumnBlock335_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
