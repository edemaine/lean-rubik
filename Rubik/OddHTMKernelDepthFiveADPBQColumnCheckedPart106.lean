module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart106
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions424 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock424 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock424 depthFiveADPBQColumnExceptions424

private theorem depthFiveADPBQColumnBlock424_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 424 depthFiveADMHQColumnBlock424 depthFiveADPBQColumnExceptions424 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock424_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 424 depthFiveADPBQColumnBlock424 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock424_checked depthFiveADPBQColumnBlock424_reuse

def depthFiveADPBQColumnExceptions425 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock425 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock425 depthFiveADPBQColumnExceptions425

private theorem depthFiveADPBQColumnBlock425_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 425 depthFiveADMHQColumnBlock425 depthFiveADPBQColumnExceptions425 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock425_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 425 depthFiveADPBQColumnBlock425 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock425_checked depthFiveADPBQColumnBlock425_reuse

def depthFiveADPBQColumnExceptions426 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock426 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock426 depthFiveADPBQColumnExceptions426

private theorem depthFiveADPBQColumnBlock426_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 426 depthFiveADMHQColumnBlock426 depthFiveADPBQColumnExceptions426 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock426_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 426 depthFiveADPBQColumnBlock426 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock426_checked depthFiveADPBQColumnBlock426_reuse

def depthFiveADPBQColumnExceptions427 : ADPBQColumnExceptions := [
  (34, [⟨0, 674, 4, false, 330⟩, ⟨1, 34578, 13, false, 290⟩, ⟨2, 16514, 8, true, 1412⟩, ⟨3, 27362, 6, false, 330⟩, ⟨4, 16146, 14, false, 1028⟩, ⟨6, 35250, 12, false, 1028⟩, ⟨7, 27650, 9, true, 1412⟩, ⟨8, 306, 11, false, 290⟩, ⟨9, 34850, 10, false, 15932⟩, ⟨10, 18, 11, false, 2⟩, ⟨11, 34866, 2, false, 15932⟩, ⟨12, 15842, 8, false, 740⟩, ⟨14, 15858, 3, false, 740⟩, ⟨15, 2, 0, false, 2⟩, ⟨16, 27362, 6, false, 330⟩, ⟨19, 34578, 13, false, 290⟩, ⟨24, 34578, 13, false, 290⟩, ⟨31, 25488, 5, false, 290⟩, ⟨48, 27650, 9, true, 1412⟩, ⟨50, 31580, 1, true, 1412⟩, ⟨98, 7084, 5, false, 1467⟩])
]

def depthFiveADPBQColumnBlock427 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock427 depthFiveADPBQColumnExceptions427

private theorem depthFiveADPBQColumnBlock427_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 427 depthFiveADMHQColumnBlock427 depthFiveADPBQColumnExceptions427 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock427_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 427 depthFiveADPBQColumnBlock427 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock427_checked depthFiveADPBQColumnBlock427_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
