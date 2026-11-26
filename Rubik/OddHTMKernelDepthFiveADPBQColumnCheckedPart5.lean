module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions20 : ADPBQColumnExceptions := [
  (58, [⟨0, 29592, 4, false, 2762⟩, ⟨1, 962, 6, false, 290⟩, ⟨2, 30194, 4, true, 1412⟩, ⟨3, 1338, 0, false, 1338⟩, ⟨5, 20130, 12, false, 1052⟩, ⟨7, 15738, 2, false, 290⟩, ⟨8, 32468, 7, true, 1412⟩, ⟨9, 17570, 6, false, 1052⟩, ⟨10, 31220, 15, false, 1052⟩, ⟨11, 2210, 6, false, 1032⟩, ⟨13, 4410, 12, false, 1032⟩, ⟨14, 30572, 2, false, 1052⟩, ⟨15, 26520, 15, false, 1032⟩, ⟨16, 1338, 0, false, 1338⟩, ⟨21, 30194, 4, true, 1412⟩, ⟨24, 962, 6, false, 290⟩, ⟨25, 1338, 0, false, 1338⟩, ⟨31, 33090, 12, true, 1412⟩, ⟨32, 30194, 4, true, 1412⟩, ⟨33, 27980, 15, false, 1388⟩, ⟨44, 33090, 12, true, 1412⟩, ⟨50, 29780, 15, true, 1412⟩, ⟨52, 794, 10, false, 290⟩, ⟨54, 15186, 14, false, 290⟩, ⟨101, 12440, 9, true, 2363⟩])
]

def depthFiveADPBQColumnBlock20 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock20 depthFiveADPBQColumnExceptions20

private theorem depthFiveADPBQColumnBlock20_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 20 depthFiveADMHQColumnBlock20 depthFiveADPBQColumnExceptions20 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock20_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 20 depthFiveADPBQColumnBlock20 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock20_checked depthFiveADPBQColumnBlock20_reuse

def depthFiveADPBQColumnExceptions21 : ADPBQColumnExceptions := [
  (24, [⟨0, 29588, 13, false, 1388⟩, ⟨2, 30140, 1, false, 1052⟩, ⟨3, 1368, 4, true, 68⟩, ⟨4, 32640, 6, true, 68⟩, ⟨5, 20090, 8, false, 1052⟩, ⟨6, 15452, 11, false, 1388⟩, ⟨7, 15768, 11, false, 1032⟩, ⟨8, 32472, 13, false, 1032⟩, ⟨9, 17610, 3, false, 1388⟩, ⟨10, 31274, 9, false, 1052⟩, ⟨11, 2250, 3, false, 1032⟩, ⟨12, 25818, 5, false, 1032⟩, ⟨13, 4370, 10, true, 68⟩, ⟨14, 30482, 15, true, 68⟩, ⟨15, 26586, 5, false, 1388⟩, ⟨18, 15140, 11, false, 740⟩, ⟨26, 15140, 11, false, 740⟩, ⟨36, 720, 8, false, 2⟩, ⟨37, 32640, 6, true, 68⟩, ⟨50, 29834, 12, false, 15932⟩, ⟨56, 15842, 8, false, 740⟩, ⟨74, 30482, 15, true, 68⟩, ⟨98, 35036, 7, true, 6416⟩, ⟨103, 5833, 3, true, 202⟩, ⟨107, 2302, 5, true, 1422⟩, ⟨112, 15637, 2, true, 359⟩, ⟨114, 33771, 4, false, 927⟩, ⟨117, 31517, 4, false, 999⟩, ⟨120, 27584, 1, true, 7659⟩]),
  (44, [⟨1, 1032, 0, false, 1032⟩, ⟨2, 30120, 1, false, 1032⟩, ⟨3, 1388, 0, false, 1388⟩, ⟨4, 32660, 1, false, 1388⟩, ⟨5, 20106, 5, false, 1052⟩, ⟨6, 15432, 12, true, 68⟩, ⟨7, 15788, 11, false, 1052⟩, ⟨8, 32492, 13, false, 1052⟩, ⟨9, 17594, 9, false, 1388⟩, ⟨10, 31290, 3, false, 1052⟩, ⟨11, 2234, 9, false, 1032⟩, ⟨12, 25802, 8, false, 1032⟩, ⟨13, 4386, 7, true, 68⟩, ⟨14, 30498, 2, true, 68⟩, ⟨15, 26570, 8, false, 1388⟩, ⟨16, 1388, 0, false, 1388⟩, ⟨18, 15120, 3, false, 2⟩, ⟨25, 1388, 0, false, 1388⟩, ⟨30, 740, 0, false, 740⟩, ⟨44, 33066, 4, false, 15932⟩, ⟨62, 33050, 10, false, 17954⟩, ⟨66, 30498, 2, true, 68⟩, ⟨69, 26570, 8, false, 1388⟩, ⟨74, 30498, 2, true, 68⟩, ⟨98, 35016, 4, false, 747⟩, ⟨101, 12366, 9, true, 202⟩, ⟨103, 5849, 0, false, 5849⟩, ⟨107, 2288, 9, true, 918⟩, ⟨114, 33778, 12, true, 7124⟩, ⟨115, 4742, 10, false, 1892⟩, ⟨119, 26986, 14, false, 927⟩])
]

def depthFiveADPBQColumnBlock21 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock21 depthFiveADPBQColumnExceptions21

private theorem depthFiveADPBQColumnBlock21_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 21 depthFiveADMHQColumnBlock21 depthFiveADPBQColumnExceptions21 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock21_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 21 depthFiveADPBQColumnBlock21 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock21_checked depthFiveADPBQColumnBlock21_reuse

def depthFiveADPBQColumnExceptions22 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock22 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock22 depthFiveADPBQColumnExceptions22

private theorem depthFiveADPBQColumnBlock22_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 22 depthFiveADMHQColumnBlock22 depthFiveADPBQColumnExceptions22 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock22_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 22 depthFiveADPBQColumnBlock22 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock22_checked depthFiveADPBQColumnBlock22_reuse

def depthFiveADPBQColumnExceptions23 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock23 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock23 depthFiveADPBQColumnExceptions23

private theorem depthFiveADPBQColumnBlock23_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 23 depthFiveADMHQColumnBlock23 depthFiveADPBQColumnExceptions23 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock23_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 23 depthFiveADPBQColumnBlock23 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock23_checked depthFiveADPBQColumnBlock23_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
