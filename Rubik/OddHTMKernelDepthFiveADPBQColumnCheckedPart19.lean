module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart19
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions76 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock76 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock76 depthFiveADPBQColumnExceptions76

private theorem depthFiveADPBQColumnBlock76_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 76 depthFiveADMHQColumnBlock76 depthFiveADPBQColumnExceptions76 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock76_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 76 depthFiveADPBQColumnBlock76 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock76_checked depthFiveADPBQColumnBlock76_reuse

def depthFiveADPBQColumnExceptions77 : ADPBQColumnExceptions := [
  (60, [⟨0, 26226, 14, false, 1052⟩, ⟨1, 2472, 10, false, 1032⟩, ⟨3, 4988, 10, false, 1052⟩, ⟨4, 30842, 4, false, 1032⟩, ⟨5, 15186, 14, false, 290⟩, ⟨6, 17352, 7, false, 1032⟩, ⟨7, 19508, 7, false, 1052⟩, ⟨8, 31634, 4, false, 1052⟩, ⟨9, 15194, 9, false, 1338⟩, ⟨10, 33090, 12, true, 1412⟩, ⟨11, 794, 10, false, 290⟩, ⟨12, 29780, 15, true, 1412⟩, ⟨13, 786, 0, false, 786⟩, ⟨14, 33000, 12, false, 2762⟩, ⟨18, 16080, 9, true, 68⟩, ⟨22, 15186, 14, false, 290⟩, ⟨39, 15738, 2, false, 290⟩, ⟨42, 794, 10, false, 290⟩, ⟨47, 30194, 4, true, 1412⟩, ⟨68, 30194, 4, true, 1412⟩, ⟨78, 962, 6, false, 290⟩, ⟨101, 11928, 5, true, 41⟩])
]

def depthFiveADPBQColumnBlock77 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock77 depthFiveADPBQColumnExceptions77

private theorem depthFiveADPBQColumnBlock77_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 77 depthFiveADMHQColumnBlock77 depthFiveADPBQColumnExceptions77 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock77_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 77 depthFiveADPBQColumnBlock77 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock77_checked depthFiveADPBQColumnBlock77_reuse

def depthFiveADPBQColumnExceptions78 : ADPBQColumnExceptions := [
  (0, [⟨0, 26160, 15, false, 330⟩, ⟨1, 2468, 0, true, 1412⟩, ⟨2, 25488, 5, false, 290⟩, ⟨3, 4992, 10, false, 330⟩, ⟨4, 30932, 2, false, 1028⟩, ⟨5, 15120, 3, false, 2⟩, ⟨6, 17348, 7, false, 1028⟩, ⟨7, 19512, 3, false, 290⟩, ⟨8, 31580, 1, true, 1412⟩, ⟨11, 740, 0, false, 740⟩, ⟨15, 29850, 2, false, 17954⟩, ⟨17, 26160, 15, false, 330⟩, ⟨21, 25488, 5, false, 290⟩, ⟨23, 29588, 13, false, 1388⟩, ⟨24, 2468, 0, true, 1412⟩, ⟨32, 25488, 5, false, 290⟩, ⟨46, 31580, 1, true, 1412⟩, ⟨70, 16514, 8, true, 1412⟩, ⟨120, 26650, 7, true, 184⟩])
]

def depthFiveADPBQColumnBlock78 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock78 depthFiveADPBQColumnExceptions78

private theorem depthFiveADPBQColumnBlock78_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 78 depthFiveADMHQColumnBlock78 depthFiveADPBQColumnExceptions78 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock78_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 78 depthFiveADPBQColumnBlock78 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock78_checked depthFiveADPBQColumnBlock78_reuse

def depthFiveADPBQColumnExceptions79 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock79 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock79 depthFiveADPBQColumnExceptions79

private theorem depthFiveADPBQColumnBlock79_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 79 depthFiveADMHQColumnBlock79 depthFiveADPBQColumnExceptions79 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock79_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 79 depthFiveADPBQColumnBlock79 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock79_checked depthFiveADPBQColumnBlock79_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
