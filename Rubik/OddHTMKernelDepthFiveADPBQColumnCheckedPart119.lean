module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart119
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions476 : ADPBQColumnExceptions := [
  (18, [⟨0, 17610, 3, false, 1388⟩, ⟨1, 25818, 5, false, 1032⟩, ⟨3, 30482, 15, true, 68⟩, ⟨4, 4370, 10, true, 68⟩, ⟨5, 1052, 0, false, 1052⟩, ⟨6, 26586, 5, false, 1388⟩, ⟨7, 31274, 9, false, 1052⟩, ⟨8, 20090, 8, false, 1052⟩, ⟨10, 30140, 1, false, 1052⟩, ⟨11, 15768, 11, false, 1032⟩, ⟨12, 32472, 13, false, 1032⟩, ⟨13, 15452, 11, false, 1388⟩, ⟨14, 29588, 13, false, 1388⟩, ⟨15, 32640, 6, true, 68⟩, ⟨16, 30482, 15, true, 68⟩, ⟨20, 2, 0, false, 2⟩, ⟨23, 720, 8, false, 2⟩, ⟨25, 30482, 15, true, 68⟩, ⟨31, 15842, 8, false, 740⟩, ⟨33, 720, 8, false, 2⟩, ⟨49, 29850, 2, false, 17954⟩, ⟨66, 29588, 13, false, 1388⟩, ⟨74, 29588, 13, false, 1388⟩, ⟨76, 26586, 5, false, 1388⟩, ⟨98, 12381, 13, false, 5849⟩, ⟨103, 37008, 14, false, 747⟩, ⟨107, 33771, 4, false, 927⟩, ⟨112, 39667, 7, false, 1892⟩, ⟨115, 24262, 1, false, 1189⟩, ⟨117, 26979, 6, true, 7124⟩, ⟨119, 5125, 3, true, 918⟩]),
  (34, [⟨0, 17594, 9, false, 1388⟩, ⟨1, 25802, 8, false, 1032⟩, ⟨2, 2234, 9, false, 1032⟩, ⟨3, 30498, 2, true, 68⟩, ⟨4, 4386, 7, true, 68⟩, ⟨5, 1032, 0, false, 1032⟩, ⟨6, 26570, 8, false, 1388⟩, ⟨8, 20106, 5, false, 1052⟩, ⟨9, 1388, 0, false, 1388⟩, ⟨10, 30120, 1, false, 1032⟩, ⟨12, 32492, 13, false, 1052⟩, ⟨13, 15432, 12, true, 68⟩, ⟨14, 29568, 14, true, 68⟩, ⟨15, 32660, 1, false, 1388⟩, ⟨25, 30498, 2, true, 68⟩, ⟨30, 34866, 2, false, 15932⟩, ⟨47, 15140, 11, false, 740⟩, ⟨55, 15432, 12, true, 68⟩, ⟨98, 12366, 9, true, 202⟩, ⟨101, 8605, 11, true, 7659⟩, ⟨103, 37028, 10, true, 6416⟩, ⟨107, 33778, 12, true, 7124⟩, ⟨114, 11806, 14, false, 999⟩, ⟨115, 24248, 15, true, 359⟩, ⟨117, 26986, 14, false, 927⟩, ⟨119, 5117, 8, true, 1422⟩])
]

def depthFiveADPBQColumnBlock476 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock476 depthFiveADPBQColumnExceptions476

private theorem depthFiveADPBQColumnBlock476_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 476 depthFiveADMHQColumnBlock476 depthFiveADPBQColumnExceptions476 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock476_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 476 depthFiveADPBQColumnBlock476 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock476_checked depthFiveADPBQColumnBlock476_reuse

def depthFiveADPBQColumnExceptions477 : ADPBQColumnExceptions := [
  (0, [⟨1, 25892, 2, false, 1388⟩, ⟨2, 2180, 13, true, 68⟩, ⟨4, 4320, 4, false, 2⟩, ⟨5, 1028, 0, false, 1028⟩, ⟨6, 26610, 9, false, 17954⟩, ⟨7, 31250, 6, false, 1388⟩, ⟨8, 20040, 8, true, 68⟩, ⟨9, 1392, 3, false, 330⟩, ⟨11, 15792, 8, false, 330⟩, ⟨12, 32402, 13, false, 330⟩, ⟨13, 15428, 11, false, 1028⟩, ⟨14, 29538, 1, false, 330⟩, ⟨15, 32714, 9, false, 1028⟩, ⟨21, 2180, 13, true, 68⟩, ⟨23, 794, 10, false, 290⟩, ⟨32, 2180, 13, true, 68⟩, ⟨35, 20040, 8, true, 68⟩, ⟨39, 29810, 4, false, 17900⟩, ⟨53, 29780, 15, true, 1412⟩, ⟨60, 32402, 13, false, 330⟩, ⟨89, 32468, 7, true, 1412⟩])
]

def depthFiveADPBQColumnBlock477 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock477 depthFiveADPBQColumnExceptions477

private theorem depthFiveADPBQColumnBlock477_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 477 depthFiveADMHQColumnBlock477 depthFiveADPBQColumnExceptions477 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock477_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 477 depthFiveADPBQColumnBlock477 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock477_checked depthFiveADPBQColumnBlock477_reuse

def depthFiveADPBQColumnExceptions478 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock478 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock478 depthFiveADPBQColumnExceptions478

private theorem depthFiveADPBQColumnBlock478_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 478 depthFiveADMHQColumnBlock478 depthFiveADPBQColumnExceptions478 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock478_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 478 depthFiveADPBQColumnBlock478 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock478_checked depthFiveADPBQColumnBlock478_reuse

def depthFiveADPBQColumnExceptions479 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock479 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock479 depthFiveADPBQColumnExceptions479

private theorem depthFiveADPBQColumnBlock479_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 479 depthFiveADMHQColumnBlock479 depthFiveADPBQColumnExceptions479 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock479_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 479 depthFiveADPBQColumnBlock479 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock479_checked depthFiveADPBQColumnBlock479_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
