module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart17
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions68 : ADPBQColumnExceptions := [
  (18, [⟨0, 26586, 5, false, 1388⟩, ⟨1, 2250, 3, false, 1032⟩, ⟨2, 25818, 5, false, 1032⟩, ⟨3, 4370, 10, true, 68⟩, ⟨4, 30482, 15, true, 68⟩, ⟨5, 15768, 11, false, 1032⟩, ⟨6, 17610, 3, false, 1388⟩, ⟨7, 20090, 8, false, 1052⟩, ⟨8, 31274, 9, false, 1052⟩, ⟨9, 15452, 11, false, 1388⟩, ⟨10, 32472, 13, false, 1032⟩, ⟨11, 1052, 0, false, 1052⟩, ⟨13, 1368, 4, true, 68⟩, ⟨14, 32640, 6, true, 68⟩, ⟨15, 29588, 13, false, 1388⟩, ⟨20, 34850, 10, false, 15932⟩, ⟨23, 29850, 2, false, 17954⟩, ⟨26, 15858, 3, false, 740⟩, ⟨28, 28034, 12, false, 17954⟩, ⟨37, 30482, 15, true, 68⟩, ⟨68, 29834, 12, false, 15932⟩, ⟨98, 33778, 12, true, 7124⟩, ⟨103, 5117, 8, true, 1422⟩, ⟨114, 35016, 4, false, 747⟩, ⟨115, 3583, 0, true, 2359⟩, ⟨117, 33913, 3, true, 182⟩, ⟨119, 27598, 14, true, 1355⟩, ⟨120, 26986, 14, false, 927⟩]),
  (34, [⟨0, 26570, 8, false, 1388⟩, ⟨1, 2234, 9, false, 1032⟩, ⟨2, 25802, 8, false, 1032⟩, ⟨3, 4386, 7, true, 68⟩, ⟨4, 30498, 2, true, 68⟩, ⟨5, 15788, 11, false, 1052⟩, ⟨6, 17594, 9, false, 1388⟩, ⟨8, 31290, 3, false, 1052⟩, ⟨9, 15432, 12, true, 68⟩, ⟨11, 1032, 0, false, 1032⟩, ⟨12, 30120, 1, false, 1032⟩, ⟨13, 1388, 0, false, 1388⟩, ⟨14, 32660, 1, false, 1388⟩, ⟨17, 26570, 8, false, 1388⟩, ⟨26, 15842, 8, false, 740⟩, ⟨31, 34850, 10, false, 15932⟩, ⟨34, 26570, 8, false, 1388⟩, ⟨36, 18, 11, false, 2⟩, ⟨37, 30498, 2, true, 68⟩, ⟨55, 1388, 0, false, 1388⟩, ⟨61, 15432, 12, true, 68⟩, ⟨66, 32660, 1, false, 1388⟩, ⟨98, 33771, 4, false, 927⟩, ⟨101, 11792, 9, true, 905⟩, ⟨103, 5125, 3, true, 918⟩, ⟨107, 1710, 9, true, 182⟩, ⟨115, 3592, 10, true, 1943⟩, ⟨119, 27584, 1, true, 7659⟩, ⟨120, 26979, 6, true, 7124⟩]),
  (58, [⟨0, 26520, 15, false, 1032⟩, ⟨1, 2210, 6, false, 1032⟩, ⟨2, 25848, 2, false, 1032⟩, ⟨3, 4410, 12, false, 1032⟩, ⟨4, 30572, 2, false, 1052⟩, ⟨5, 15738, 2, false, 290⟩, ⟨6, 17570, 6, false, 1052⟩, ⟨7, 20130, 12, false, 1052⟩, ⟨8, 31220, 15, false, 1052⟩, ⟨9, 15362, 9, false, 786⟩, ⟨10, 32468, 7, true, 1412⟩, ⟨11, 962, 6, false, 290⟩, ⟨12, 30194, 4, true, 1412⟩, ⟨13, 1338, 0, false, 1338⟩, ⟨14, 32706, 12, false, 17900⟩, ⟨15, 29592, 4, false, 2762⟩, ⟨17, 26520, 15, false, 1032⟩, ⟨22, 15738, 2, false, 290⟩, ⟨26, 15888, 5, true, 68⟩, ⟨36, 92, 0, true, 68⟩, ⟨39, 15186, 14, false, 290⟩, ⟨42, 962, 6, false, 290⟩, ⟨103, 5156, 13, false, 3020⟩, ⟨107, 1758, 10, true, 1164⟩, ⟨120, 26884, 14, true, 760⟩])
]

def depthFiveADPBQColumnBlock68 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock68 depthFiveADPBQColumnExceptions68

private theorem depthFiveADPBQColumnBlock68_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 68 depthFiveADMHQColumnBlock68 depthFiveADPBQColumnExceptions68 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock68_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 68 depthFiveADPBQColumnBlock68 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock68_checked depthFiveADPBQColumnBlock68_reuse

def depthFiveADPBQColumnExceptions69 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock69 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock69 depthFiveADPBQColumnExceptions69

private theorem depthFiveADPBQColumnBlock69_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 69 depthFiveADMHQColumnBlock69 depthFiveADPBQColumnExceptions69 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock69_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 69 depthFiveADPBQColumnBlock69 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock69_checked depthFiveADPBQColumnBlock69_reuse

def depthFiveADPBQColumnExceptions70 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock70 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock70 depthFiveADPBQColumnExceptions70

private theorem depthFiveADPBQColumnBlock70_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 70 depthFiveADMHQColumnBlock70 depthFiveADPBQColumnExceptions70 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock70_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 70 depthFiveADPBQColumnBlock70 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock70_checked depthFiveADPBQColumnBlock70_reuse

def depthFiveADPBQColumnExceptions71 : ADPBQColumnExceptions := [
  (18, [⟨0, 26012, 11, false, 17900⟩, ⟨1, 2778, 10, false, 1338⟩, ⟨2, 25290, 11, false, 2762⟩, ⟨4, 30290, 4, false, 1338⟩, ⟨5, 15452, 11, false, 1388⟩, ⟨6, 17880, 3, false, 2762⟩, ⟨7, 19700, 3, false, 17900⟩, ⟨8, 31008, 4, false, 786⟩, ⟨10, 32640, 6, true, 68⟩, ⟨11, 1368, 4, true, 68⟩, ⟨12, 29588, 13, false, 1388⟩, ⟨13, 1052, 0, false, 1052⟩, ⟨14, 32472, 13, false, 1032⟩, ⟨20, 34562, 1, false, 290⟩, ⟨24, 2778, 10, false, 1338⟩, ⟨28, 27666, 5, true, 1412⟩, ⟨29, 15452, 11, false, 1388⟩, ⟨31, 35234, 4, false, 1028⟩, ⟨36, 290, 0, false, 290⟩, ⟨38, 27666, 5, true, 1412⟩, ⟨39, 15432, 12, true, 68⟩, ⟨44, 35234, 4, false, 1028⟩, ⟨46, 31008, 4, false, 786⟩, ⟨86, 2448, 9, false, 290⟩, ⟨92, 2448, 9, false, 290⟩, ⟨104, 19532, 13, true, 1412⟩, ⟨105, 19532, 13, true, 1412⟩, ⟨109, 19532, 13, true, 1412⟩]),
  (34, [⟨0, 25992, 8, false, 2762⟩, ⟨1, 2762, 0, false, 2762⟩, ⟨2, 25274, 2, false, 1338⟩, ⟨5, 15432, 12, true, 68⟩, ⟨6, 17900, 0, false, 17900⟩, ⟨7, 19680, 12, false, 786⟩, ⟨8, 31028, 8, false, 17900⟩, ⟨9, 15788, 11, false, 1052⟩, ⟨10, 32660, 1, false, 1388⟩, ⟨11, 1388, 0, false, 1388⟩, ⟨12, 29568, 14, true, 68⟩, ⟨15, 30120, 1, false, 1032⟩, ⟨17, 25992, 8, false, 2762⟩, ⟨18, 16514, 8, true, 1412⟩, ⟨19, 2762, 0, false, 2762⟩, ⟨20, 34578, 13, false, 290⟩, ⟨21, 25274, 2, false, 1338⟩, ⟨28, 27650, 9, true, 1412⟩, ⟨29, 15432, 12, true, 68⟩, ⟨30, 306, 11, false, 290⟩, ⟨32, 25274, 2, false, 1338⟩, ⟨36, 306, 11, false, 290⟩, ⟨44, 35250, 12, false, 1028⟩, ⟨48, 19680, 12, false, 786⟩, ⟨50, 27362, 6, false, 330⟩, ⟨86, 2468, 0, true, 1412⟩, ⟨88, 25488, 5, false, 290⟩, ⟨92, 2468, 0, true, 1412⟩, ⟨104, 19512, 3, false, 290⟩])
]

def depthFiveADPBQColumnBlock71 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock71 depthFiveADPBQColumnExceptions71

private theorem depthFiveADPBQColumnBlock71_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 71 depthFiveADMHQColumnBlock71 depthFiveADPBQColumnExceptions71 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock71_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 71 depthFiveADPBQColumnBlock71 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock71_checked depthFiveADPBQColumnBlock71_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
