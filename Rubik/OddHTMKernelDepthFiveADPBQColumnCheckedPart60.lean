module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart60
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions240 : ADPBQColumnExceptions := [
  (2, [⟨1, 15738, 2, false, 290⟩, ⟨2, 32468, 7, true, 1412⟩, ⟨3, 15362, 9, false, 786⟩, ⟨4, 29592, 4, false, 2762⟩, ⟨5, 31220, 15, false, 1052⟩, ⟨7, 962, 6, false, 290⟩, ⟨8, 30194, 4, true, 1412⟩, ⟨9, 26520, 15, false, 1032⟩, ⟨10, 20130, 12, false, 1052⟩, ⟨12, 2210, 6, false, 1032⟩, ⟨13, 30572, 2, false, 1052⟩, ⟨14, 4410, 12, false, 1032⟩, ⟨23, 15888, 5, true, 68⟩, ⟨24, 15738, 2, false, 290⟩, ⟨31, 794, 10, false, 290⟩, ⟨32, 32468, 7, true, 1412⟩, ⟨35, 30194, 4, true, 1412⟩, ⟨44, 794, 10, false, 290⟩, ⟨50, 15186, 14, false, 290⟩, ⟨70, 29780, 15, true, 1412⟩, ⟨114, 1758, 10, true, 1164⟩])
]

def depthFiveADPBQColumnBlock240 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock240 depthFiveADPBQColumnExceptions240

private theorem depthFiveADPBQColumnBlock240_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 240 depthFiveADMHQColumnBlock240 depthFiveADPBQColumnExceptions240 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock240_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 240 depthFiveADPBQColumnBlock240 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock240_checked depthFiveADPBQColumnBlock240_reuse

def depthFiveADPBQColumnExceptions241 : ADPBQColumnExceptions := [
  (4, [⟨1, 15792, 8, false, 330⟩, ⟨2, 32402, 13, false, 330⟩, ⟨3, 15428, 11, false, 1028⟩, ⟨4, 29538, 1, false, 330⟩, ⟨5, 31250, 6, false, 1388⟩, ⟨6, 1392, 3, false, 330⟩, ⟨7, 1028, 0, false, 1028⟩, ⟨8, 30186, 5, false, 1028⟩, ⟨9, 26610, 9, false, 17954⟩, ⟨10, 20040, 8, true, 68⟩, ⟨11, 25892, 2, false, 1388⟩, ⟨12, 2180, 13, true, 68⟩, ⟨14, 4320, 4, false, 2⟩, ⟨20, 15186, 14, false, 290⟩, ⟨26, 33090, 12, true, 1412⟩, ⟨28, 794, 10, false, 290⟩, ⟨32, 32402, 13, false, 330⟩, ⟨36, 29780, 15, true, 1412⟩, ⟨52, 33000, 12, false, 2762⟩, ⟨67, 2180, 13, true, 68⟩, ⟨109, 32468, 7, true, 1412⟩]),
  (8, [⟨0, 32660, 1, false, 1388⟩, ⟨2, 32492, 13, false, 1052⟩, ⟨3, 15432, 12, true, 68⟩, ⟨4, 29568, 14, true, 68⟩, ⟨5, 31290, 3, false, 1052⟩, ⟨6, 1388, 0, false, 1388⟩, ⟨7, 1032, 0, false, 1032⟩, ⟨8, 30120, 1, false, 1032⟩, ⟨9, 26570, 8, false, 1388⟩, ⟨10, 20106, 5, false, 1052⟩, ⟨11, 25802, 8, false, 1032⟩, ⟨12, 2234, 9, false, 1032⟩, ⟨13, 30498, 2, true, 68⟩, ⟨14, 4386, 7, true, 68⟩, ⟨15, 17594, 9, false, 1388⟩, ⟨18, 33050, 10, false, 17954⟩, ⟨30, 29834, 12, false, 15932⟩, ⟨34, 32660, 1, false, 1388⟩, ⟨41, 18, 11, false, 2⟩, ⟨55, 30498, 2, true, 68⟩, ⟨98, 2302, 5, true, 1422⟩, ⟨101, 33771, 4, false, 927⟩, ⟨103, 26979, 6, true, 7124⟩, ⟨107, 8597, 4, true, 1355⟩, ⟨112, 28183, 13, true, 2359⟩, ⟨114, 1710, 9, true, 182⟩, ⟨117, 37008, 14, false, 747⟩]),
  (28, [⟨0, 32640, 6, true, 68⟩, ⟨1, 15768, 11, false, 1032⟩, ⟨2, 32472, 13, false, 1032⟩, ⟨3, 15452, 11, false, 1388⟩, ⟨4, 29588, 13, false, 1388⟩, ⟨5, 31274, 9, false, 1052⟩, ⟨8, 30140, 1, false, 1052⟩, ⟨9, 26586, 5, false, 1388⟩, ⟨10, 20090, 8, false, 1052⟩, ⟨11, 25818, 5, false, 1032⟩, ⟨12, 2250, 3, false, 1032⟩, ⟨13, 30482, 15, true, 68⟩, ⟨15, 17610, 3, false, 1388⟩, ⟨16, 15452, 11, false, 1388⟩, ⟨17, 32640, 6, true, 68⟩, ⟨20, 15140, 11, false, 740⟩, ⟨28, 720, 8, false, 2⟩, ⟨34, 32640, 6, true, 68⟩, ⟨37, 29588, 13, false, 1388⟩, ⟨39, 34866, 2, false, 15932⟩, ⟨49, 34850, 10, false, 15932⟩, ⟨61, 26586, 5, false, 1388⟩, ⟨65, 26586, 5, false, 1388⟩, ⟨98, 2288, 9, true, 918⟩, ⟨101, 33778, 12, true, 7124⟩, ⟨103, 26986, 14, false, 927⟩, ⟨107, 8605, 11, true, 7659⟩, ⟨112, 28192, 7, true, 1943⟩, ⟨119, 33913, 3, true, 182⟩, ⟨120, 31525, 3, true, 905⟩])
]

def depthFiveADPBQColumnBlock241 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock241 depthFiveADPBQColumnExceptions241

private theorem depthFiveADPBQColumnBlock241_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 241 depthFiveADMHQColumnBlock241 depthFiveADPBQColumnExceptions241 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock241_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 241 depthFiveADPBQColumnBlock241 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock241_checked depthFiveADPBQColumnBlock241_reuse

def depthFiveADPBQColumnExceptions242 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock242 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock242 depthFiveADPBQColumnExceptions242

private theorem depthFiveADPBQColumnBlock242_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 242 depthFiveADMHQColumnBlock242 depthFiveADPBQColumnExceptions242 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock242_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 242 depthFiveADPBQColumnBlock242 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock242_checked depthFiveADPBQColumnBlock242_reuse

def depthFiveADPBQColumnExceptions243 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock243 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock243 depthFiveADPBQColumnExceptions243

private theorem depthFiveADPBQColumnBlock243_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 243 depthFiveADMHQColumnBlock243 depthFiveADPBQColumnExceptions243 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock243_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 243 depthFiveADPBQColumnBlock243 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock243_checked depthFiveADPBQColumnBlock243_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
