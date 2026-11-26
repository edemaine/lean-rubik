module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart91
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions364 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock364 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock364 depthFiveADPBQColumnExceptions364

private theorem depthFiveADPBQColumnBlock364_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 364 depthFiveADMHQColumnBlock364 depthFiveADPBQColumnExceptions364 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock364_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 364 depthFiveADPBQColumnBlock364 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock364_checked depthFiveADPBQColumnBlock364_reuse

def depthFiveADPBQColumnExceptions365 : ADPBQColumnExceptions := [
  (3, [⟨0, 5401, 4, false, 3384⟩, ⟨1, 39543, 6, false, 6275⟩, ⟨2, 11929, 4, false, 1954⟩, ⟨4, 12093, 7, false, 6659⟩, ⟨5, 23185, 2, false, 5384⟩, ⟨7, 23249, 10, false, 6275⟩, ⟨8, 5541, 15, false, 1954⟩, ⟨9, 39117, 13, false, 6161⟩, ⟨10, 5590, 11, false, 5384⟩, ⟨12, 11956, 4, false, 1840⟩, ⟨13, 23287, 1, false, 2023⟩, ⟨14, 12071, 3, false, 6161⟩, ⟨15, 5477, 8, false, 2023⟩, ⟨16, 23363, 2, false, 7187⟩, ⟨18, 39769, 4, true, 3404⟩, ⟨24, 39543, 6, false, 6275⟩]),
  (28, [⟨1, 39513, 14, false, 6993⟩, ⟨2, 11887, 5, true, 5200⟩, ⟨4, 12016, 4, false, 6616⟩, ⟨5, 23209, 9, false, 5510⟩, ⟨7, 23273, 10, false, 6993⟩, ⟨8, 5608, 0, true, 5200⟩, ⟨9, 39093, 13, false, 6881⟩, ⟨10, 5554, 11, false, 5510⟩, ⟨11, 39597, 1, false, 6881⟩, ⟨12, 11991, 3, false, 6881⟩, ⟨13, 23305, 5, false, 5510⟩, ⟨15, 5510, 0, false, 5510⟩, ⟨19, 39513, 14, false, 6993⟩, ⟨21, 11887, 5, true, 5200⟩, ⟨23, 9108, 15, false, 5429⟩, ⟨39, 22475, 8, false, 7047⟩, ⟨41, 13465, 12, false, 5429⟩, ⟨56, 22475, 8, false, 7047⟩, ⟨81, 9203, 3, true, 6635⟩, ⟨82, 22057, 4, false, 5429⟩])
]

def depthFiveADPBQColumnBlock365 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock365 depthFiveADPBQColumnExceptions365

private theorem depthFiveADPBQColumnBlock365_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 365 depthFiveADMHQColumnBlock365 depthFiveADPBQColumnExceptions365 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock365_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 365 depthFiveADPBQColumnBlock365 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock365_checked depthFiveADPBQColumnBlock365_reuse

def depthFiveADPBQColumnExceptions366 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock366 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock366 depthFiveADPBQColumnExceptions366

private theorem depthFiveADPBQColumnBlock366_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 366 depthFiveADMHQColumnBlock366 depthFiveADPBQColumnExceptions366 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock366_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 366 depthFiveADPBQColumnBlock366 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock366_checked depthFiveADPBQColumnBlock366_reuse

def depthFiveADPBQColumnExceptions367 : ADPBQColumnExceptions := [
  (0, [⟨0, 5294, 6, true, 350⟩, ⟨3, 23488, 4, true, 6440⟩, ⟨4, 12226, 5, false, 957⟩, ⟨5, 23076, 13, false, 1308⟩, ⟨6, 38951, 7, false, 2589⟩, ⟨7, 23116, 7, false, 2283⟩, ⟨9, 38985, 13, false, 1113⟩, ⟨11, 39369, 1, false, 1127⟩, ⟨13, 23412, 15, false, 147⟩, ⟨14, 12190, 14, true, 2009⟩, ⟨57, 38951, 7, false, 2589⟩, ⟨61, 38985, 13, false, 1113⟩, ⟨120, 4433, 10, false, 1509⟩])
]

def depthFiveADPBQColumnBlock367 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock367 depthFiveADPBQColumnExceptions367

private theorem depthFiveADPBQColumnBlock367_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 367 depthFiveADMHQColumnBlock367 depthFiveADPBQColumnExceptions367 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock367_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 367 depthFiveADPBQColumnBlock367 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock367_checked depthFiveADPBQColumnBlock367_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
