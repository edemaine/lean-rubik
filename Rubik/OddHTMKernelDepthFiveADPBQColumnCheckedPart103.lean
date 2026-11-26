module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart103
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions412 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock412 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock412 depthFiveADPBQColumnExceptions412

private theorem depthFiveADPBQColumnBlock412_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 412 depthFiveADMHQColumnBlock412 depthFiveADPBQColumnExceptions412 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock412_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 412 depthFiveADPBQColumnBlock412 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock412_checked depthFiveADPBQColumnBlock412_reuse

def depthFiveADPBQColumnExceptions413 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock413 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock413 depthFiveADPBQColumnExceptions413

private theorem depthFiveADPBQColumnBlock413_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 413 depthFiveADMHQColumnBlock413 depthFiveADPBQColumnExceptions413 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock413_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 413 depthFiveADPBQColumnBlock413 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock413_checked depthFiveADPBQColumnBlock413_reuse

def depthFiveADPBQColumnExceptions414 : ADPBQColumnExceptions := [
  (24, [⟨0, 4410, 12, false, 1032⟩, ⟨1, 31220, 15, false, 1052⟩, ⟨2, 20130, 12, false, 1052⟩, ⟨3, 26520, 15, false, 1032⟩, ⟨4, 17570, 6, false, 1052⟩, ⟨5, 30194, 4, true, 1412⟩, ⟨6, 30572, 2, false, 1052⟩, ⟨7, 25848, 2, false, 1032⟩, ⟨10, 962, 6, false, 290⟩, ⟨11, 32468, 7, true, 1412⟩, ⟨12, 15738, 2, false, 290⟩, ⟨13, 29592, 4, false, 2762⟩, ⟨14, 15362, 9, false, 786⟩, ⟨15, 1338, 0, false, 1338⟩, ⟨16, 26520, 15, false, 1032⟩, ⟨18, 92, 0, true, 68⟩, ⟨30, 15888, 5, true, 68⟩, ⟨45, 962, 6, false, 290⟩, ⟨47, 33090, 12, true, 1412⟩, ⟨60, 15738, 2, false, 290⟩, ⟨79, 15186, 14, false, 290⟩, ⟨107, 12406, 5, true, 1431⟩])
]

def depthFiveADPBQColumnBlock414 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock414 depthFiveADPBQColumnExceptions414

private theorem depthFiveADPBQColumnBlock414_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 414 depthFiveADMHQColumnBlock414 depthFiveADPBQColumnExceptions414 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock414_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 414 depthFiveADPBQColumnBlock414 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock414_checked depthFiveADPBQColumnBlock414_reuse

def depthFiveADPBQColumnExceptions415 : ADPBQColumnExceptions := [
  (10, [⟨0, 4386, 7, true, 68⟩, ⟨1, 31290, 3, false, 1052⟩, ⟨2, 20106, 5, false, 1052⟩, ⟨3, 26570, 8, false, 1388⟩, ⟨4, 17594, 9, false, 1388⟩, ⟨5, 30120, 1, false, 1032⟩, ⟨6, 30498, 2, true, 68⟩, ⟨7, 25802, 8, false, 1032⟩, ⟨8, 2234, 9, false, 1032⟩, ⟨9, 32660, 1, false, 1388⟩, ⟨10, 1032, 0, false, 1032⟩, ⟨12, 15788, 11, false, 1052⟩, ⟨14, 15432, 12, true, 68⟩, ⟨15, 1388, 0, false, 1388⟩, ⟨18, 18, 11, false, 2⟩, ⟨25, 26570, 8, false, 1388⟩, ⟨26, 18, 11, false, 2⟩, ⟨30, 15842, 8, false, 740⟩, ⟨31, 28034, 12, false, 17954⟩, ⟨61, 32660, 1, false, 1388⟩, ⟨62, 28050, 4, false, 17954⟩, ⟨66, 15432, 12, true, 68⟩, ⟨74, 15432, 12, true, 68⟩, ⟨98, 9805, 11, true, 9747⟩, ⟨103, 31517, 4, false, 999⟩, ⟨112, 20657, 2, false, 1473⟩, ⟨114, 8597, 4, true, 1355⟩, ⟨115, 14831, 3, false, 7409⟩, ⟨117, 5833, 3, true, 202⟩, ⟨120, 37630, 5, false, 2747⟩]),
  (26, [⟨0, 4370, 10, true, 68⟩, ⟨2, 20090, 8, false, 1052⟩, ⟨3, 26586, 5, false, 1388⟩, ⟨4, 17610, 3, false, 1388⟩, ⟨5, 30140, 1, false, 1052⟩, ⟨6, 30482, 15, true, 68⟩, ⟨7, 25818, 5, false, 1032⟩, ⟨8, 2250, 3, false, 1032⟩, ⟨10, 1052, 0, false, 1052⟩, ⟨11, 32472, 13, false, 1032⟩, ⟨12, 15768, 11, false, 1032⟩, ⟨13, 29588, 13, false, 1388⟩, ⟨14, 15452, 11, false, 1388⟩, ⟨15, 1368, 4, true, 68⟩, ⟨26, 2, 0, false, 2⟩, ⟨76, 30482, 15, true, 68⟩, ⟨98, 9797, 8, false, 2747⟩, ⟨103, 31525, 3, true, 905⟩, ⟨107, 12366, 9, true, 202⟩, ⟨112, 20641, 2, false, 79⟩, ⟨114, 8605, 11, true, 7659⟩, ⟨117, 5849, 0, false, 5849⟩, ⟨119, 37028, 10, true, 6416⟩, ⟨120, 37616, 1, true, 9747⟩]),
  (50, [⟨0, 4320, 4, false, 2⟩, ⟨1, 31250, 6, false, 1388⟩, ⟨2, 20040, 8, true, 68⟩, ⟨3, 26610, 9, false, 17954⟩, ⟨5, 30186, 5, false, 1028⟩, ⟨6, 30528, 2, false, 740⟩, ⟨7, 25892, 2, false, 1388⟩, ⟨8, 2180, 13, true, 68⟩, ⟨10, 1028, 0, false, 1028⟩, ⟨11, 32402, 13, false, 330⟩, ⟨12, 15792, 8, false, 330⟩, ⟨13, 29538, 1, false, 330⟩, ⟨14, 15428, 11, false, 1028⟩, ⟨15, 1392, 3, false, 330⟩, ⟨21, 20040, 8, true, 68⟩, ⟨23, 33090, 12, true, 1412⟩, ⟨24, 31250, 6, false, 1388⟩, ⟨31, 27980, 15, false, 1388⟩, ⟨32, 20040, 8, true, 68⟩, ⟨60, 15792, 8, false, 330⟩, ⟨96, 30194, 4, true, 1412⟩])
]

def depthFiveADPBQColumnBlock415 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock415 depthFiveADPBQColumnExceptions415

private theorem depthFiveADPBQColumnBlock415_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 415 depthFiveADMHQColumnBlock415 depthFiveADPBQColumnExceptions415 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock415_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 415 depthFiveADPBQColumnBlock415 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock415_checked depthFiveADPBQColumnBlock415_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
