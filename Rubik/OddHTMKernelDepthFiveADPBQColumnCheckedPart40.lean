module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart40
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions160 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock160 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock160 depthFiveADPBQColumnExceptions160

private theorem depthFiveADPBQColumnBlock160_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 160 depthFiveADMHQColumnBlock160 depthFiveADPBQColumnExceptions160 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock160_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 160 depthFiveADPBQColumnBlock160 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock160_checked depthFiveADPBQColumnBlock160_reuse

def depthFiveADPBQColumnExceptions161 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock161 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock161 depthFiveADPBQColumnExceptions161

private theorem depthFiveADPBQColumnBlock161_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 161 depthFiveADMHQColumnBlock161 depthFiveADPBQColumnExceptions161 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock161_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 161 depthFiveADPBQColumnBlock161 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock161_checked depthFiveADPBQColumnBlock161_reuse

def depthFiveADPBQColumnExceptions162 : ADPBQColumnExceptions := [
  (11, [⟨1, 10767, 2, true, 1893⟩, ⟨4, 24490, 14, true, 163⟩, ⟨6, 6454, 0, false, 6454⟩, ⟨7, 6053, 0, false, 6053⟩, ⟨8, 25114, 5, false, 3045⟩, ⟨10, 15118, 5, false, 1869⟩, ⟨11, 20843, 2, true, 3095⟩, ⟨12, 7205, 13, false, 214⟩, ⟨13, 35583, 2, true, 885⟩, ⟨14, 9382, 13, false, 173⟩, ⟨15, 12509, 9, false, 5805⟩, ⟨22, 36302, 2, true, 6387⟩])
]

def depthFiveADPBQColumnBlock162 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock162 depthFiveADPBQColumnExceptions162

private theorem depthFiveADPBQColumnBlock162_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 162 depthFiveADMHQColumnBlock162 depthFiveADPBQColumnExceptions162 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock162_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 162 depthFiveADPBQColumnBlock162 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock162_checked depthFiveADPBQColumnBlock162_reuse

def depthFiveADPBQColumnExceptions163 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock163 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock163 depthFiveADPBQColumnExceptions163

private theorem depthFiveADPBQColumnBlock163_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 163 depthFiveADMHQColumnBlock163 depthFiveADPBQColumnExceptions163 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock163_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 163 depthFiveADPBQColumnBlock163 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock163_checked depthFiveADPBQColumnBlock163_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
