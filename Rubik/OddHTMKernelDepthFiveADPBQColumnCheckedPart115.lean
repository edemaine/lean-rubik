module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart115
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions460 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock460 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock460 depthFiveADPBQColumnExceptions460

private theorem depthFiveADPBQColumnBlock460_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 460 depthFiveADMHQColumnBlock460 depthFiveADPBQColumnExceptions460 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock460_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 460 depthFiveADPBQColumnBlock460 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock460_checked depthFiveADPBQColumnBlock460_reuse

def depthFiveADPBQColumnExceptions461 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock461 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock461 depthFiveADPBQColumnExceptions461

private theorem depthFiveADPBQColumnBlock461_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 461 depthFiveADMHQColumnBlock461 depthFiveADPBQColumnExceptions461 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock461_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 461 depthFiveADPBQColumnBlock461 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock461_checked depthFiveADPBQColumnBlock461_reuse

def depthFiveADPBQColumnExceptions462 : ADPBQColumnExceptions := [
  (0, [⟨0, 1388, 0, false, 1388⟩, ⟨2, 15788, 11, false, 1052⟩, ⟨3, 29568, 14, true, 68⟩, ⟨4, 15432, 12, true, 68⟩, ⟨5, 25802, 8, false, 1032⟩, ⟨6, 32660, 1, false, 1388⟩, ⟨7, 30120, 1, false, 1032⟩, ⟨8, 1032, 0, false, 1032⟩, ⟨9, 30498, 2, true, 68⟩, ⟨10, 2234, 9, false, 1032⟩, ⟨11, 31290, 3, false, 1052⟩, ⟨13, 26570, 8, false, 1388⟩, ⟨14, 17594, 9, false, 1388⟩, ⟨15, 4386, 7, true, 68⟩, ⟨17, 1388, 0, false, 1388⟩, ⟨26, 740, 0, false, 740⟩, ⟨34, 1388, 0, false, 1388⟩, ⟨36, 15120, 3, false, 2⟩, ⟨37, 15432, 12, true, 68⟩, ⟨55, 26570, 8, false, 1388⟩, ⟨61, 30498, 2, true, 68⟩, ⟨66, 17594, 9, false, 1388⟩, ⟨98, 8605, 11, true, 7659⟩, ⟨101, 1725, 10, true, 1259⟩, ⟨103, 33913, 3, true, 182⟩, ⟨107, 11806, 14, false, 999⟩, ⟨114, 9797, 8, false, 2747⟩, ⟨120, 37028, 10, true, 6416⟩]),
  (20, [⟨0, 1368, 4, true, 68⟩, ⟨1, 32472, 13, false, 1032⟩, ⟨2, 15768, 11, false, 1032⟩, ⟨3, 29588, 13, false, 1388⟩, ⟨4, 15452, 11, false, 1388⟩, ⟨5, 25818, 5, false, 1032⟩, ⟨6, 32640, 6, true, 68⟩, ⟨8, 1052, 0, false, 1052⟩, ⟨9, 30482, 15, true, 68⟩, ⟨10, 2250, 3, false, 1032⟩, ⟨12, 20090, 8, false, 1052⟩, ⟨13, 26586, 5, false, 1388⟩, ⟨14, 17610, 3, false, 1388⟩, ⟨15, 4370, 10, true, 68⟩, ⟨18, 720, 8, false, 2⟩, ⟨20, 29850, 2, false, 17954⟩, ⟨26, 720, 8, false, 2⟩, ⟨44, 29834, 12, false, 15932⟩, ⟨47, 34866, 2, false, 15932⟩, ⟨65, 30482, 15, true, 68⟩, ⟨101, 1710, 9, true, 182⟩, ⟨103, 33929, 7, true, 1259⟩, ⟨107, 11792, 9, true, 905⟩, ⟨114, 9805, 11, true, 9747⟩, ⟨120, 37008, 14, false, 747⟩]),
  (24, [⟨0, 1338, 0, false, 1338⟩, ⟨1, 32468, 7, true, 1412⟩, ⟨2, 15738, 2, false, 290⟩, ⟨3, 29592, 4, false, 2762⟩, ⟨4, 15362, 9, false, 786⟩, ⟨5, 25848, 2, false, 1032⟩, ⟨6, 32706, 12, false, 17900⟩, ⟨7, 30194, 4, true, 1412⟩, ⟨8, 962, 6, false, 290⟩, ⟨11, 31220, 15, false, 1052⟩, ⟨12, 20130, 12, false, 1052⟩, ⟨13, 26520, 15, false, 1032⟩, ⟨14, 17570, 6, false, 1052⟩, ⟨22, 25848, 2, false, 1032⟩, ⟨24, 32468, 7, true, 1412⟩, ⟨28, 33000, 12, false, 2762⟩, ⟨32, 15738, 2, false, 290⟩, ⟨35, 962, 6, false, 290⟩, ⟨58, 15186, 14, false, 290⟩, ⟨75, 33090, 12, true, 1412⟩, ⟨117, 5091, 8, false, 942⟩])
]

def depthFiveADPBQColumnBlock462 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock462 depthFiveADPBQColumnExceptions462

private theorem depthFiveADPBQColumnBlock462_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 462 depthFiveADMHQColumnBlock462 depthFiveADPBQColumnExceptions462 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock462_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 462 depthFiveADPBQColumnBlock462 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock462_checked depthFiveADPBQColumnBlock462_reuse

def depthFiveADPBQColumnExceptions463 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock463 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock463 depthFiveADPBQColumnExceptions463

private theorem depthFiveADPBQColumnBlock463_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 463 depthFiveADMHQColumnBlock463 depthFiveADPBQColumnExceptions463 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock463_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 463 depthFiveADPBQColumnBlock463 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock463_checked depthFiveADPBQColumnBlock463_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
