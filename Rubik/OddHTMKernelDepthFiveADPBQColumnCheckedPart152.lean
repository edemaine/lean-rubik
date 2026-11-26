module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart152
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions608 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock608 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock608 depthFiveADPBQColumnExceptions608

private theorem depthFiveADPBQColumnBlock608_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 608 depthFiveADMHQColumnBlock608 depthFiveADPBQColumnExceptions608 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock608_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 608 depthFiveADPBQColumnBlock608 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock608_checked depthFiveADPBQColumnBlock608_reuse

def depthFiveADPBQColumnExceptions609 : ADPBQColumnExceptions := [
  (54, [⟨1, 23273, 10, false, 6993⟩, ⟨2, 5608, 0, true, 5200⟩, ⟨5, 5554, 11, false, 5510⟩, ⟨7, 39513, 14, false, 6993⟩, ⟨8, 11887, 5, true, 5200⟩, ⟨9, 5510, 0, false, 5510⟩, ⟨10, 23209, 9, false, 5510⟩, ⟨11, 11991, 3, false, 6881⟩, ⟨12, 39597, 1, false, 6881⟩, ⟨13, 12035, 8, false, 6881⟩, ⟨14, 23305, 5, false, 5510⟩, ⟨19, 23273, 10, false, 6993⟩, ⟨21, 5608, 0, true, 5200⟩, ⟨23, 39831, 8, true, 6635⟩, ⟨32, 5608, 0, true, 5200⟩, ⟨41, 21875, 13, true, 6635⟩, ⟨47, 37431, 1, false, 6639⟩, ⟨72, 22475, 8, false, 7047⟩, ⟨83, 13143, 1, true, 6635⟩, ⟨89, 9203, 3, true, 6635⟩])
]

def depthFiveADPBQColumnBlock609 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock609 depthFiveADPBQColumnExceptions609

private theorem depthFiveADPBQColumnBlock609_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 609 depthFiveADMHQColumnBlock609 depthFiveADPBQColumnExceptions609 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock609_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 609 depthFiveADPBQColumnBlock609 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock609_checked depthFiveADPBQColumnBlock609_reuse

def depthFiveADPBQColumnExceptions610 : ADPBQColumnExceptions := [
  (53, [⟨0, 12035, 8, false, 6881⟩, ⟨1, 23209, 9, false, 5510⟩, ⟨2, 5554, 11, false, 5510⟩, ⟨4, 5510, 0, false, 5510⟩, ⟨5, 5608, 0, true, 5200⟩, ⟨6, 23305, 5, false, 5510⟩, ⟨7, 39597, 1, false, 6881⟩, ⟨8, 11991, 3, false, 6881⟩, ⟨9, 5455, 9, false, 5191⟩, ⟨10, 23273, 10, false, 6993⟩, ⟨11, 11887, 5, true, 5200⟩, ⟨12, 39513, 14, false, 6993⟩, ⟨13, 12016, 4, false, 6616⟩, ⟨18, 13465, 12, false, 5429⟩, ⟨29, 5608, 0, true, 5200⟩, ⟨30, 9108, 15, false, 5429⟩, ⟨31, 37431, 1, false, 6639⟩, ⟨40, 11887, 5, true, 5200⟩, ⟨70, 14157, 12, false, 9059⟩, ⟨94, 13143, 1, true, 6635⟩, ⟨104, 40108, 7, false, 5429⟩])
]

def depthFiveADPBQColumnBlock610 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock610 depthFiveADPBQColumnExceptions610

private theorem depthFiveADPBQColumnBlock610_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 610 depthFiveADMHQColumnBlock610 depthFiveADPBQColumnExceptions610 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock610_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 610 depthFiveADPBQColumnBlock610 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock610_checked depthFiveADPBQColumnBlock610_reuse

def depthFiveADPBQColumnExceptions611 : ADPBQColumnExceptions := [
  (46, [⟨0, 11757, 4, false, 6659⟩, ⟨1, 23753, 2, false, 6275⟩, ⟨2, 5157, 7, false, 1954⟩, ⟨4, 5065, 7, false, 3384⟩, ⟨5, 5384, 0, false, 5384⟩, ⟨6, 23703, 6, false, 7187⟩, ⟨7, 39203, 14, false, 6275⟩, ⟨8, 11665, 12, false, 1954⟩, ⟨9, 5677, 3, false, 2023⟩, ⟨10, 23449, 9, false, 5384⟩, ⟨11, 12156, 3, false, 1840⟩, ⟨12, 38968, 7, false, 1840⟩, ⟨14, 23095, 13, false, 2023⟩, ⟨16, 39150, 1, false, 9745⟩, ⟨20, 39631, 7, true, 3404⟩])
]

def depthFiveADPBQColumnBlock611 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock611 depthFiveADPBQColumnExceptions611

private theorem depthFiveADPBQColumnBlock611_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 611 depthFiveADMHQColumnBlock611 depthFiveADPBQColumnExceptions611 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock611_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 611 depthFiveADPBQColumnBlock611 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock611_checked depthFiveADPBQColumnBlock611_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
