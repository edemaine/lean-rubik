module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart68
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions272 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock272 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock272 depthFiveADPBQColumnExceptions272

private theorem depthFiveADPBQColumnBlock272_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 272 depthFiveADMHQColumnBlock272 depthFiveADPBQColumnExceptions272 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock272_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 272 depthFiveADPBQColumnBlock272 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock272_checked depthFiveADPBQColumnBlock272_reuse

def depthFiveADPBQColumnExceptions273 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock273 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock273 depthFiveADPBQColumnExceptions273

private theorem depthFiveADPBQColumnBlock273_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 273 depthFiveADMHQColumnBlock273 depthFiveADPBQColumnExceptions273 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock273_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 273 depthFiveADPBQColumnBlock273 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock273_checked depthFiveADPBQColumnBlock273_reuse

def depthFiveADPBQColumnExceptions274 : ADPBQColumnExceptions := [
  (4, [⟨1, 20040, 8, true, 68⟩, ⟨2, 31250, 6, false, 1388⟩, ⟨4, 26610, 9, false, 17954⟩, ⟨5, 32402, 13, false, 330⟩, ⟨6, 4320, 4, false, 2⟩, ⟨7, 2180, 13, true, 68⟩, ⟨8, 25892, 2, false, 1388⟩, ⟨9, 29538, 1, false, 330⟩, ⟨10, 15792, 8, false, 330⟩, ⟨12, 1028, 0, false, 1028⟩, ⟨13, 32714, 9, false, 1028⟩, ⟨14, 1392, 3, false, 330⟩, ⟨15, 15428, 11, false, 1028⟩, ⟨17, 30528, 2, false, 740⟩, ⟨21, 31250, 6, false, 1388⟩, ⟨22, 32402, 13, false, 330⟩, ⟨23, 15186, 14, false, 290⟩, ⟨41, 794, 10, false, 290⟩, ⟨48, 2180, 13, true, 68⟩, ⟨49, 33090, 12, true, 1412⟩, ⟨52, 34890, 12, false, 1388⟩, ⟨82, 32468, 7, true, 1412⟩]),
  (58, [⟨0, 30498, 2, true, 68⟩, ⟨2, 31290, 3, false, 1052⟩, ⟨3, 17594, 9, false, 1388⟩, ⟨4, 26570, 8, false, 1388⟩, ⟨5, 32492, 13, false, 1052⟩, ⟨6, 4386, 7, true, 68⟩, ⟨7, 2234, 9, false, 1032⟩, ⟨8, 25802, 8, false, 1032⟩, ⟨9, 29568, 14, true, 68⟩, ⟨11, 30120, 1, false, 1032⟩, ⟨12, 1032, 0, false, 1032⟩, ⟨13, 32660, 1, false, 1388⟩, ⟨14, 1388, 0, false, 1388⟩, ⟨15, 15432, 12, true, 68⟩, ⟨18, 34866, 2, false, 15932⟩, ⟨23, 15120, 3, false, 2⟩, ⟨25, 17594, 9, false, 1388⟩, ⟨26, 34866, 2, false, 15932⟩, ⟨34, 30498, 2, true, 68⟩, ⟨41, 740, 0, false, 740⟩, ⟨56, 33066, 4, false, 15932⟩, ⟨98, 1725, 10, true, 1259⟩, ⟨101, 35016, 4, false, 747⟩, ⟨117, 37616, 1, true, 9747⟩, ⟨119, 31525, 3, true, 905⟩, ⟨120, 33913, 3, true, 182⟩])
]

def depthFiveADPBQColumnBlock274 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock274 depthFiveADPBQColumnExceptions274

private theorem depthFiveADPBQColumnBlock274_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 274 depthFiveADMHQColumnBlock274 depthFiveADPBQColumnExceptions274 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock274_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 274 depthFiveADPBQColumnBlock274 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock274_checked depthFiveADPBQColumnBlock274_reuse

def depthFiveADPBQColumnExceptions275 : ADPBQColumnExceptions := [
  (10, [⟨0, 30482, 15, true, 68⟩, ⟨1, 20090, 8, false, 1052⟩, ⟨2, 31274, 9, false, 1052⟩, ⟨3, 17610, 3, false, 1388⟩, ⟨4, 26586, 5, false, 1388⟩, ⟨5, 32472, 13, false, 1032⟩, ⟨6, 4370, 10, true, 68⟩, ⟨8, 25818, 5, false, 1032⟩, ⟨9, 29588, 13, false, 1388⟩, ⟨10, 15768, 11, false, 1032⟩, ⟨11, 30140, 1, false, 1052⟩, ⟨13, 32640, 6, true, 68⟩, ⟨14, 1368, 4, true, 68⟩, ⟨15, 15452, 11, false, 1388⟩, ⟨16, 17610, 3, false, 1388⟩, ⟨17, 30482, 15, true, 68⟩, ⟨28, 2, 0, false, 2⟩, ⟨30, 28034, 12, false, 17954⟩, ⟨34, 30482, 15, true, 68⟩, ⟨37, 26586, 5, false, 1388⟩, ⟨38, 2, 0, false, 2⟩, ⟨49, 33066, 4, false, 15932⟩, ⟨61, 29588, 13, false, 1388⟩, ⟨65, 29588, 13, false, 1388⟩, ⟨66, 1368, 4, true, 68⟩, ⟨98, 1710, 9, true, 182⟩, ⟨101, 35036, 7, true, 6416⟩, ⟨103, 27584, 1, true, 7659⟩, ⟨117, 37630, 5, false, 2747⟩, ⟨119, 31517, 4, false, 999⟩])
]

def depthFiveADPBQColumnBlock275 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock275 depthFiveADPBQColumnExceptions275

private theorem depthFiveADPBQColumnBlock275_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 275 depthFiveADMHQColumnBlock275 depthFiveADPBQColumnExceptions275 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock275_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 275 depthFiveADPBQColumnBlock275 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock275_checked depthFiveADPBQColumnBlock275_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
