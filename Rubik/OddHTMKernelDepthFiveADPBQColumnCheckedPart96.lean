module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart96
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions384 : ADPBQColumnExceptions := [
  (50, [⟨0, 6306, 0, false, 6306⟩, ⟨1, 37674, 12, true, 1186⟩, ⟨2, 10628, 2, true, 1387⟩, ⟨3, 24626, 10, false, 6306⟩, ⟨4, 10512, 4, false, 2064⟩, ⟨5, 20663, 2, false, 2241⟩, ⟨6, 38040, 1, false, 2064⟩, ⟨7, 24740, 15, true, 1387⟩, ⟨8, 6194, 6, true, 1186⟩, ⟨10, 7404, 3, true, 2241⟩, ⟨11, 36460, 4, false, 3647⟩, ⟨12, 14468, 7, false, 12332⟩, ⟨13, 21407, 7, false, 9537⟩, ⟨14, 12312, 3, false, 2236⟩, ⟨15, 9537, 0, false, 9537⟩, ⟨20, 14594, 8, true, 1387⟩, ⟨23, 9532, 5, false, 2241⟩, ⟨24, 37674, 12, true, 1186⟩, ⟨27, 10512, 4, false, 2064⟩, ⟨28, 7506, 5, true, 1387⟩, ⟨30, 20552, 9, true, 1186⟩, ⟨31, 10034, 8, true, 1382⟩, ⟨35, 6194, 6, true, 1186⟩, ⟨43, 7404, 3, true, 2241⟩, ⟨44, 10034, 8, true, 1382⟩, ⟨48, 24740, 15, true, 1387⟩, ⟨51, 24740, 15, true, 1387⟩, ⟨92, 7590, 5, false, 297⟩])
]

def depthFiveADPBQColumnBlock384 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock384 depthFiveADPBQColumnExceptions384

private theorem depthFiveADPBQColumnBlock384_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 384 depthFiveADMHQColumnBlock384 depthFiveADPBQColumnExceptions384 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock384_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 384 depthFiveADPBQColumnBlock384 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock384_checked depthFiveADPBQColumnBlock384_reuse

def depthFiveADPBQColumnExceptions385 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock385 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock385 depthFiveADPBQColumnExceptions385

private theorem depthFiveADPBQColumnBlock385_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 385 depthFiveADMHQColumnBlock385 depthFiveADPBQColumnExceptions385 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock385_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 385 depthFiveADPBQColumnBlock385 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock385_checked depthFiveADPBQColumnBlock385_reuse

def depthFiveADPBQColumnExceptions386 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock386 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock386 depthFiveADPBQColumnExceptions386

private theorem depthFiveADPBQColumnBlock386_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 386 depthFiveADMHQColumnBlock386 depthFiveADPBQColumnExceptions386 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock386_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 386 depthFiveADPBQColumnBlock386 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock386_checked depthFiveADPBQColumnBlock386_reuse

def depthFiveADPBQColumnExceptions387 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock387 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock387 depthFiveADPBQColumnExceptions387

private theorem depthFiveADPBQColumnBlock387_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 387 depthFiveADMHQColumnBlock387 depthFiveADPBQColumnExceptions387 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock387_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 387 depthFiveADPBQColumnBlock387 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock387_checked depthFiveADPBQColumnBlock387_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
