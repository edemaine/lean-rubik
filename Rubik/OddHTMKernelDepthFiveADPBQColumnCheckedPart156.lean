module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart156
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions624 : ADPBQColumnExceptions := [
  (49, [⟨0, 13024, 2, false, 6616⟩, ⟨1, 22917, 15, false, 6993⟩, ⟨2, 8056, 1, true, 5200⟩, ⟨4, 8767, 8, false, 5191⟩, ⟨5, 6881, 0, false, 6881⟩, ⟨6, 22180, 4, false, 5171⟩, ⟨7, 37127, 12, false, 6993⟩, ⟨8, 13759, 3, true, 5200⟩, ⟨9, 7062, 3, false, 5510⟩, ⟨10, 24087, 5, false, 6881⟩, ⟨12, 38299, 13, false, 5510⟩, ⟨13, 11201, 11, false, 6881⟩, ⟨14, 23883, 1, false, 5510⟩, ⟨15, 38819, 9, false, 6881⟩, ⟨19, 22917, 15, false, 6993⟩, ⟨21, 8056, 1, true, 5200⟩, ⟨22, 6881, 0, false, 6881⟩, ⟨50, 23609, 2, false, 6993⟩, ⟨71, 24172, 10, false, 5429⟩, ⟨78, 11027, 9, false, 7047⟩, ⟨81, 11367, 0, true, 6635⟩, ⟨82, 38316, 2, false, 5429⟩])
]

def depthFiveADPBQColumnBlock624 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock624 depthFiveADPBQColumnExceptions624

private theorem depthFiveADPBQColumnBlock624_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 624 depthFiveADMHQColumnBlock624 depthFiveADPBQColumnExceptions624 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock624_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 624 depthFiveADPBQColumnBlock624 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock624_checked depthFiveADPBQColumnBlock624_reuse

def depthFiveADPBQColumnExceptions625 : ADPBQColumnExceptions := [
  (19, [⟨0, 13070, 6, true, 5200⟩, ⟨1, 22887, 5, false, 6959⟩, ⟨2, 8151, 3, false, 6959⟩, ⟨3, 40019, 9, false, 6993⟩, ⟨4, 8795, 8, false, 6993⟩, ⟨6, 22083, 4, true, 5200⟩, ⟨7, 37099, 9, false, 6948⟩, ⟨9, 6993, 0, false, 6993⟩, ⟨11, 11313, 11, false, 6959⟩, ⟨12, 38351, 13, false, 6959⟩, ⟨13, 11268, 15, true, 5200⟩, ⟨14, 23956, 10, true, 5200⟩, ⟨15, 38879, 1, false, 6993⟩, ⟨17, 13070, 6, true, 5200⟩, ⟨55, 11268, 15, true, 5200⟩, ⟨73, 11268, 15, true, 5200⟩, ⟨79, 10927, 3, false, 5171⟩, ⟨98, 29383, 8, true, 7659⟩, ⟨101, 15997, 12, true, 1259⟩, ⟨103, 560, 0, true, 182⟩, ⟨107, 16585, 13, true, 918⟩, ⟨115, 28196, 13, false, 3596⟩, ⟨117, 4173, 0, true, 905⟩]),
  (23, [⟨0, 13075, 12, true, 5200⟩, ⟨1, 22883, 8, false, 6959⟩, ⟨2, 8147, 9, false, 6959⟩, ⟨3, 40023, 3, false, 6993⟩, ⟨4, 8799, 5, false, 6993⟩, ⟨5, 6959, 0, false, 6959⟩, ⟨8, 13707, 5, false, 6948⟩, ⟨9, 6988, 7, true, 5200⟩, ⟨10, 24033, 1, false, 6959⟩, ⟨12, 38340, 13, false, 6948⟩, ⟨13, 11279, 11, false, 6993⟩, ⟨14, 23961, 13, false, 6993⟩, ⟨15, 38868, 2, true, 5200⟩, ⟨17, 13075, 12, true, 5200⟩, ⟨57, 22090, 14, true, 5200⟩, ⟨61, 6988, 7, true, 5200⟩, ⟨76, 22090, 14, true, 5200⟩, ⟨101, 15989, 9, false, 5849⟩, ⟨103, 574, 0, true, 202⟩, ⟨107, 16601, 13, true, 905⟩, ⟨112, 31942, 15, false, 11564⟩, ⟨115, 28176, 14, false, 79⟩, ⟨117, 4158, 0, true, 918⟩, ⟨120, 18631, 5, true, 7659⟩])
]

def depthFiveADPBQColumnBlock625 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock625 depthFiveADPBQColumnExceptions625

private theorem depthFiveADPBQColumnBlock625_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 625 depthFiveADMHQColumnBlock625 depthFiveADPBQColumnExceptions625 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock625_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 625 depthFiveADPBQColumnBlock625 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock625_checked depthFiveADPBQColumnBlock625_reuse

def depthFiveADPBQColumnExceptions626 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock626 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock626 depthFiveADPBQColumnExceptions626

private theorem depthFiveADPBQColumnBlock626_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 626 depthFiveADMHQColumnBlock626 depthFiveADPBQColumnExceptions626 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock626_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 626 depthFiveADPBQColumnBlock626 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock626_checked depthFiveADPBQColumnBlock626_reuse

def depthFiveADPBQColumnExceptions627 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock627 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock627 depthFiveADPBQColumnExceptions627

private theorem depthFiveADPBQColumnBlock627_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 627 depthFiveADMHQColumnBlock627 depthFiveADPBQColumnExceptions627 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock627_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 627 depthFiveADPBQColumnBlock627 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock627_checked depthFiveADPBQColumnBlock627_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
