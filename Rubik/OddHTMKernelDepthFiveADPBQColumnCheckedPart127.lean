module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart127
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions508 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock508 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock508 depthFiveADPBQColumnExceptions508

private theorem depthFiveADPBQColumnBlock508_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 508 depthFiveADMHQColumnBlock508 depthFiveADPBQColumnExceptions508 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock508_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 508 depthFiveADPBQColumnBlock508 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock508_checked depthFiveADPBQColumnBlock508_reuse

def depthFiveADPBQColumnExceptions509 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock509 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock509 depthFiveADPBQColumnExceptions509

private theorem depthFiveADPBQColumnBlock509_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 509 depthFiveADMHQColumnBlock509 depthFiveADPBQColumnExceptions509 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock509_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 509 depthFiveADPBQColumnBlock509 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock509_checked depthFiveADPBQColumnBlock509_reuse

def depthFiveADPBQColumnExceptions510 : ADPBQColumnExceptions := [
  (0, [⟨0, 15452, 11, false, 1388⟩, ⟨1, 30140, 1, false, 1052⟩, ⟨3, 32640, 6, true, 68⟩, ⟨5, 2250, 3, false, 1032⟩, ⟨6, 29588, 13, false, 1388⟩, ⟨7, 32472, 13, false, 1032⟩, ⟨8, 15768, 11, false, 1032⟩, ⟨9, 4370, 10, true, 68⟩, ⟨10, 25818, 5, false, 1032⟩, ⟨12, 31274, 9, false, 1052⟩, ⟨13, 17610, 3, false, 1388⟩, ⟨14, 26586, 5, false, 1388⟩, ⟨15, 30482, 15, true, 68⟩, ⟨16, 32640, 6, true, 68⟩, ⟨17, 15452, 11, false, 1388⟩, ⟨23, 2, 0, false, 2⟩, ⟨25, 32640, 6, true, 68⟩, ⟨28, 15140, 11, false, 740⟩, ⟨33, 2, 0, false, 2⟩, ⟨47, 15842, 8, false, 740⟩, ⟨49, 28034, 12, false, 17954⟩, ⟨74, 26586, 5, false, 1388⟩, ⟨98, 11806, 14, false, 999⟩, ⟨101, 9797, 8, false, 2747⟩, ⟨103, 37616, 1, true, 9747⟩, ⟨107, 35016, 4, false, 747⟩, ⟨112, 36671, 9, false, 7409⟩, ⟨114, 12366, 9, true, 202⟩, ⟨115, 20661, 15, false, 1473⟩]),
  (20, [⟨1, 30120, 1, false, 1032⟩, ⟨2, 1032, 0, false, 1032⟩, ⟨3, 32660, 1, false, 1388⟩, ⟨4, 1388, 0, false, 1388⟩, ⟨5, 2234, 9, false, 1032⟩, ⟨6, 29568, 14, true, 68⟩, ⟨7, 32492, 13, false, 1052⟩, ⟨8, 15788, 11, false, 1052⟩, ⟨9, 4386, 7, true, 68⟩, ⟨10, 25802, 8, false, 1032⟩, ⟨11, 20106, 5, false, 1052⟩, ⟨13, 17594, 9, false, 1388⟩, ⟨14, 26570, 8, false, 1388⟩, ⟨15, 30498, 2, true, 68⟩, ⟨33, 18, 11, false, 2⟩, ⟨69, 30498, 2, true, 68⟩, ⟨98, 11792, 9, true, 905⟩, ⟨101, 9805, 11, true, 9747⟩, ⟨103, 37630, 5, false, 2747⟩, ⟨107, 35036, 7, true, 6416⟩, ⟨114, 12381, 13, false, 5849⟩, ⟨115, 20646, 15, false, 79⟩, ⟨117, 27584, 1, true, 7659⟩, ⟨119, 5833, 3, true, 202⟩]),
  (50, [⟨0, 15378, 2, true, 290⟩, ⟨4, 1322, 4, true, 290⟩, ⟨5, 2226, 7, false, 68⟩, ⟨6, 29612, 7, false, 1412⟩, ⟨7, 32448, 6, false, 810⟩, ⟨8, 15722, 8, false, 810⟩, ⟨9, 4394, 10, false, 68⟩, ⟨10, 25868, 11, true, 1388⟩, ⟨11, 20114, 8, true, 1388⟩, ⟨12, 31200, 6, false, 68⟩, ⟨14, 26540, 1, true, 1388⟩, ⟨15, 30552, 12, false, 68⟩, ⟨16, 32690, 6, false, 1412⟩, ⟨23, 72, 0, false, 72⟩, ⟨26, 29826, 14, false, 1412⟩])
]

def depthFiveADPBQColumnBlock510 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock510 depthFiveADPBQColumnExceptions510

private theorem depthFiveADPBQColumnBlock510_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 510 depthFiveADMHQColumnBlock510 depthFiveADPBQColumnExceptions510 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock510_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 510 depthFiveADPBQColumnBlock510 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock510_checked depthFiveADPBQColumnBlock510_reuse

def depthFiveADPBQColumnExceptions511 : ADPBQColumnExceptions := [
  (2, [⟨0, 15362, 9, false, 786⟩, ⟨1, 30194, 4, true, 1412⟩, ⟨2, 962, 6, false, 290⟩, ⟨3, 32706, 12, false, 17900⟩, ⟨4, 1338, 0, false, 1338⟩, ⟨6, 29592, 4, false, 2762⟩, ⟨7, 32468, 7, true, 1412⟩, ⟨8, 15738, 2, false, 290⟩, ⟨11, 20130, 12, false, 1052⟩, ⟨12, 31220, 15, false, 1052⟩, ⟨14, 26520, 15, false, 1032⟩, ⟨15, 30572, 2, false, 1052⟩, ⟨17, 15362, 9, false, 786⟩, ⟨24, 30194, 4, true, 1412⟩, ⟨31, 15186, 14, false, 290⟩, ⟨32, 962, 6, false, 290⟩, ⟨35, 15738, 2, false, 290⟩, ⟨50, 794, 10, false, 290⟩, ⟨52, 29780, 15, true, 1412⟩, ⟨119, 5858, 8, false, 824⟩])
]

def depthFiveADPBQColumnBlock511 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock511 depthFiveADPBQColumnExceptions511

private theorem depthFiveADPBQColumnBlock511_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 511 depthFiveADMHQColumnBlock511 depthFiveADPBQColumnExceptions511 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock511_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 511 depthFiveADPBQColumnBlock511 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock511_checked depthFiveADPBQColumnBlock511_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
