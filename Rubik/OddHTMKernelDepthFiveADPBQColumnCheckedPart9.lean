module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart9
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions36 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock36 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock36 depthFiveADPBQColumnExceptions36

private theorem depthFiveADPBQColumnBlock36_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 36 depthFiveADMHQColumnBlock36 depthFiveADPBQColumnExceptions36 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock36_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 36 depthFiveADPBQColumnBlock36 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock36_checked depthFiveADPBQColumnBlock36_reuse

def depthFiveADPBQColumnExceptions37 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock37 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock37 depthFiveADPBQColumnExceptions37

private theorem depthFiveADPBQColumnBlock37_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 37 depthFiveADMHQColumnBlock37 depthFiveADPBQColumnExceptions37 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock37_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 37 depthFiveADPBQColumnBlock37 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock37_checked depthFiveADPBQColumnBlock37_reuse

def depthFiveADPBQColumnExceptions38 : ADPBQColumnExceptions := [
  (40, [⟨1, 4988, 10, false, 1052⟩, ⟨2, 26226, 14, false, 1052⟩, ⟨3, 2472, 10, false, 1032⟩, ⟨4, 31634, 4, false, 1052⟩, ⟨5, 17298, 7, false, 290⟩, ⟨6, 19508, 7, false, 1052⟩, ⟨7, 17352, 7, false, 1032⟩, ⟨8, 30842, 4, false, 1032⟩, ⟨9, 19442, 8, false, 786⟩, ⟨10, 30908, 2, true, 1412⟩, ⟨11, 4922, 4, false, 290⟩, ⟨12, 26234, 6, true, 1412⟩, ⟨13, 2418, 1, false, 1338⟩, ⟨20, 31032, 3, true, 68⟩, ⟨22, 17298, 7, false, 290⟩, ⟨29, 17298, 7, false, 290⟩, ⟨39, 17946, 14, true, 1412⟩, ⟨42, 4922, 4, false, 290⟩, ⟨45, 30908, 2, true, 1412⟩, ⟨56, 17946, 14, true, 1412⟩, ⟨64, 30330, 12, false, 290⟩])
]

def depthFiveADPBQColumnBlock38 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock38 depthFiveADPBQColumnExceptions38

private theorem depthFiveADPBQColumnBlock38_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 38 depthFiveADMHQColumnBlock38 depthFiveADPBQColumnExceptions38 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock38_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 38 depthFiveADPBQColumnBlock38 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock38_checked depthFiveADPBQColumnBlock38_reuse

def depthFiveADPBQColumnExceptions39 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock39 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock39 depthFiveADPBQColumnExceptions39

private theorem depthFiveADPBQColumnBlock39_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 39 depthFiveADMHQColumnBlock39 depthFiveADPBQColumnExceptions39 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock39_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 39 depthFiveADPBQColumnBlock39 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock39_checked depthFiveADPBQColumnBlock39_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
