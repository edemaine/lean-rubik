module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart151
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions604 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock604 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock604 depthFiveADPBQColumnExceptions604

private theorem depthFiveADPBQColumnBlock604_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 604 depthFiveADMHQColumnBlock604 depthFiveADPBQColumnExceptions604 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock604_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 604 depthFiveADPBQColumnBlock604 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock604_checked depthFiveADPBQColumnBlock604_reuse

def depthFiveADPBQColumnExceptions605 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock605 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock605 depthFiveADPBQColumnExceptions605

private theorem depthFiveADPBQColumnBlock605_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 605 depthFiveADMHQColumnBlock605 depthFiveADPBQColumnExceptions605 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock605_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 605 depthFiveADPBQColumnBlock605 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock605_checked depthFiveADPBQColumnBlock605_reuse

def depthFiveADPBQColumnExceptions606 : ADPBQColumnExceptions := [
  (35, [⟨1, 24087, 5, false, 6881⟩, ⟨2, 6881, 0, false, 6881⟩, ⟨3, 38819, 9, false, 6881⟩, ⟨4, 7062, 3, false, 5510⟩, ⟨5, 8056, 1, true, 5200⟩, ⟨6, 23883, 1, false, 5510⟩, ⟨7, 38299, 13, false, 5510⟩, ⟨8, 11382, 8, false, 5510⟩, ⟨9, 8767, 8, false, 5191⟩, ⟨10, 22917, 15, false, 6993⟩, ⟨11, 13759, 3, true, 5200⟩, ⟨12, 37127, 12, false, 6993⟩, ⟨13, 13024, 2, false, 6616⟩, ⟨17, 11201, 11, false, 6881⟩, ⟨18, 10959, 9, true, 6635⟩, ⟨20, 38694, 14, false, 5429⟩, ⟨22, 8056, 1, true, 5200⟩, ⟨29, 8056, 1, true, 5200⟩, ⟨40, 13759, 3, true, 5200⟩, ⟨50, 24209, 10, false, 9059⟩, ⟨70, 11027, 9, false, 7047⟩, ⟨92, 24102, 6, false, 5429⟩, ⟨109, 38316, 2, false, 5429⟩])
]

def depthFiveADPBQColumnBlock606 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock606 depthFiveADPBQColumnExceptions606

private theorem depthFiveADPBQColumnBlock606_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 606 depthFiveADMHQColumnBlock606 depthFiveADPBQColumnExceptions606 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock606_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 606 depthFiveADPBQColumnBlock606 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock606_checked depthFiveADPBQColumnBlock606_reuse

def depthFiveADPBQColumnExceptions607 : ADPBQColumnExceptions := [
  (20, [⟨0, 11279, 11, false, 6993⟩, ⟨1, 24033, 1, false, 6959⟩, ⟨2, 6959, 0, false, 6959⟩, ⟨3, 38868, 2, true, 5200⟩, ⟨4, 6988, 7, true, 5200⟩, ⟨5, 8147, 9, false, 6959⟩, ⟨6, 23961, 13, false, 6993⟩, ⟨7, 38340, 13, false, 6948⟩, ⟨8, 11308, 11, false, 6948⟩, ⟨9, 8799, 5, false, 6993⟩, ⟨10, 22883, 8, false, 6959⟩, ⟨11, 13707, 5, false, 6948⟩, ⟨14, 22090, 14, true, 5200⟩, ⟨15, 40023, 3, false, 6993⟩, ⟨16, 38868, 2, true, 5200⟩, ⟨37, 6988, 7, true, 5200⟩, ⟨39, 5171, 0, false, 5171⟩, ⟨98, 25791, 11, false, 2747⟩, ⟨101, 16585, 13, true, 918⟩, ⟨107, 15997, 12, true, 1259⟩, ⟨114, 35820, 2, false, 747⟩, ⟨117, 560, 0, true, 182⟩, ⟨120, 19843, 5, true, 9747⟩]),
  (31, [⟨0, 11268, 15, true, 5200⟩, ⟨1, 24028, 1, false, 6948⟩, ⟨4, 6993, 0, false, 6993⟩, ⟨5, 8151, 3, false, 6959⟩, ⟨6, 23956, 10, true, 5200⟩, ⟨7, 38351, 13, false, 6959⟩, ⟨8, 11313, 11, false, 6959⟩, ⟨9, 8795, 8, false, 6993⟩, ⟨10, 22887, 5, false, 6959⟩, ⟨12, 37099, 9, false, 6948⟩, ⟨13, 13070, 6, true, 5200⟩, ⟨15, 40019, 9, false, 6993⟩, ⟨22, 8151, 3, false, 6959⟩, ⟨98, 25787, 2, false, 927⟩, ⟨101, 16601, 13, true, 905⟩, ⟨103, 4158, 0, true, 918⟩, ⟨112, 32550, 6, false, 1892⟩, ⟨114, 35831, 2, true, 1355⟩, ⟨115, 26394, 5, false, 1189⟩, ⟨117, 574, 0, true, 202⟩])
]

def depthFiveADPBQColumnBlock607 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock607 depthFiveADPBQColumnExceptions607

private theorem depthFiveADPBQColumnBlock607_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 607 depthFiveADMHQColumnBlock607 depthFiveADPBQColumnExceptions607 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock607_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 607 depthFiveADPBQColumnBlock607 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock607_checked depthFiveADPBQColumnBlock607_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
