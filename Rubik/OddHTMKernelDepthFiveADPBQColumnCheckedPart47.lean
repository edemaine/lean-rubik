module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart47
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions188 : ADPBQColumnExceptions := [
  (3, [⟨0, 39093, 13, false, 6881⟩, ⟨1, 11991, 3, false, 6881⟩, ⟨2, 39597, 1, false, 6881⟩, ⟨3, 12035, 8, false, 6881⟩, ⟨4, 23305, 5, false, 5510⟩, ⟨5, 39513, 14, false, 6993⟩, ⟨6, 5510, 0, false, 5510⟩, ⟨7, 5554, 11, false, 5510⟩, ⟨10, 11887, 5, true, 5200⟩, ⟨11, 23273, 10, false, 6993⟩, ⟨12, 5608, 0, true, 5200⟩, ⟨19, 11991, 3, false, 6881⟩, ⟨20, 21875, 13, true, 6635⟩, ⟨26, 9108, 15, false, 5429⟩, ⟨29, 39513, 14, false, 6993⟩, ⟨31, 22475, 8, false, 7047⟩, ⟨40, 23273, 10, false, 6993⟩, ⟨58, 14157, 12, false, 9059⟩, ⟨62, 21875, 13, true, 6635⟩, ⟨88, 40108, 7, false, 5429⟩, ⟨92, 13143, 1, true, 6635⟩])
]

def depthFiveADPBQColumnBlock188 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock188 depthFiveADPBQColumnExceptions188

private theorem depthFiveADPBQColumnBlock188_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 188 depthFiveADMHQColumnBlock188 depthFiveADPBQColumnExceptions188 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock188_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 188 depthFiveADPBQColumnBlock188 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock188_checked depthFiveADPBQColumnBlock188_reuse

def depthFiveADPBQColumnExceptions189 : ADPBQColumnExceptions := [
  (6, [⟨0, 39020, 1, false, 5444⟩, ⟨1, 11921, 4, false, 11681⟩, ⟨3, 12102, 3, false, 5344⟩, ⟨4, 23334, 5, false, 401⟩, ⟨5, 39558, 3, true, 5440⟩, ⟨6, 5440, 0, false, 5440⟩, ⟨7, 5623, 0, false, 5623⟩, ⟨9, 23345, 2, false, 6683⟩, ⟨10, 11910, 5, true, 401⟩, ⟨11, 23176, 1, true, 5344⟩, ⟨12, 5636, 0, true, 5444⟩, ⟨13, 39007, 3, false, 5335⟩, ⟨98, 39666, 14, true, 356⟩]),
  (17, [⟨0, 39007, 3, false, 5335⟩, ⟨1, 11910, 5, true, 401⟩, ⟨2, 39558, 3, true, 5440⟩, ⟨4, 23345, 2, false, 6683⟩, ⟨5, 39569, 1, false, 11925⟩, ⟨7, 5636, 0, true, 5444⟩, ⟨8, 23176, 1, true, 5344⟩, ⟨9, 23334, 5, false, 401⟩, ⟨10, 11921, 4, false, 11681⟩, ⟨13, 39020, 1, false, 5444⟩, ⟨14, 5440, 0, false, 5440⟩, ⟨15, 12102, 3, false, 5344⟩, ⟨18, 9054, 6, false, 3404⟩, ⟨101, 24252, 6, false, 47⟩])
]

def depthFiveADPBQColumnBlock189 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock189 depthFiveADPBQColumnExceptions189

private theorem depthFiveADPBQColumnBlock189_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 189 depthFiveADMHQColumnBlock189 depthFiveADPBQColumnExceptions189 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock189_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 189 depthFiveADPBQColumnBlock189 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock189_checked depthFiveADPBQColumnBlock189_reuse

def depthFiveADPBQColumnExceptions190 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock190 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock190 depthFiveADPBQColumnExceptions190

private theorem depthFiveADPBQColumnBlock190_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 190 depthFiveADMHQColumnBlock190 depthFiveADPBQColumnExceptions190 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock190_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 190 depthFiveADPBQColumnBlock190 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock190_checked depthFiveADPBQColumnBlock190_reuse

def depthFiveADPBQColumnExceptions191 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock191 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock191 depthFiveADPBQColumnExceptions191

private theorem depthFiveADPBQColumnBlock191_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 191 depthFiveADMHQColumnBlock191 depthFiveADPBQColumnExceptions191 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock191_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 191 depthFiveADPBQColumnBlock191 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock191_checked depthFiveADPBQColumnBlock191_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
