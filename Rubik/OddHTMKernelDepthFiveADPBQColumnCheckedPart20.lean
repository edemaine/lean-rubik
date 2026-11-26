module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart20
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions80 : ADPBQColumnExceptions := [
  (51, [⟨0, 23618, 10, false, 5191⟩, ⟨1, 5175, 11, false, 5171⟩, ⟨2, 23634, 2, false, 5191⟩, ⟨4, 39266, 12, false, 9025⟩, ⟨5, 12107, 14, true, 6635⟩, ⟨6, 11535, 3, false, 6616⟩, ⟨7, 11531, 8, false, 6616⟩, ⟨8, 39282, 4, false, 9025⟩, ⟨9, 11919, 12, false, 6881⟩, ⟨10, 39022, 13, false, 5429⟩, ⟨11, 5437, 11, false, 5429⟩, ⟨12, 23339, 12, true, 6635⟩, ⟨13, 5624, 6, false, 5510⟩, ⟨14, 39567, 14, false, 6881⟩, ⟨15, 23165, 4, false, 5510⟩, ⟨18, 22083, 4, true, 5200⟩, ⟨19, 5175, 11, false, 5171⟩, ⟨22, 12107, 14, true, 6635⟩, ⟨39, 37293, 2, true, 6635⟩, ⟨42, 5437, 11, false, 5429⟩, ⟨101, 26431, 4, false, 7772⟩, ⟨103, 15540, 11, false, 868⟩])
]

def depthFiveADPBQColumnBlock80 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock80 depthFiveADPBQColumnExceptions80

private theorem depthFiveADPBQColumnBlock80_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 80 depthFiveADMHQColumnBlock80 depthFiveADPBQColumnExceptions80 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock80_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 80 depthFiveADPBQColumnBlock80 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock80_checked depthFiveADPBQColumnBlock80_reuse

def depthFiveADPBQColumnExceptions81 : ADPBQColumnExceptions := [
  (7, [⟨1, 5272, 11, true, 5200⟩, ⟨2, 23609, 2, false, 6993⟩, ⟨3, 5191, 0, false, 5191⟩, ⟨5, 12035, 8, false, 6881⟩, ⟨7, 11551, 9, true, 5200⟩, ⟨8, 39335, 6, false, 6993⟩, ⟨9, 11991, 3, false, 6881⟩, ⟨10, 39093, 13, false, 6881⟩, ⟨11, 5510, 0, false, 5510⟩, ⟨13, 5554, 11, false, 5510⟩, ⟨14, 39597, 1, false, 6881⟩, ⟨15, 23209, 9, false, 5510⟩, ⟨19, 5272, 11, true, 5200⟩, ⟨21, 23609, 2, false, 6993⟩, ⟨23, 13143, 1, true, 6635⟩, ⟨39, 37245, 4, false, 9059⟩, ⟨47, 8343, 1, false, 7047⟩, ⟨53, 40108, 7, false, 5429⟩, ⟨80, 39831, 8, true, 6635⟩, ⟨89, 21875, 13, true, 6635⟩])
]

def depthFiveADPBQColumnBlock81 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock81 depthFiveADPBQColumnExceptions81

private theorem depthFiveADPBQColumnBlock81_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 81 depthFiveADMHQColumnBlock81 depthFiveADPBQColumnExceptions81 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock81_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 81 depthFiveADPBQColumnBlock81 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock81_checked depthFiveADPBQColumnBlock81_reuse

def depthFiveADPBQColumnExceptions82 : ADPBQColumnExceptions := [
  (15, [⟨0, 23593, 10, false, 5263⟩, ⟨1, 5200, 0, false, 5200⟩, ⟨2, 23577, 12, true, 6993⟩, ⟨3, 5263, 0, false, 5263⟩, ⟨5, 12007, 8, false, 5200⟩, ⟨7, 11623, 3, false, 5200⟩, ⟨8, 39309, 10, true, 6993⟩, ⟨9, 11896, 2, false, 11560⟩, ⟨10, 39045, 2, true, 6993⟩, ⟨11, 5464, 11, false, 5200⟩, ⟨12, 23399, 4, true, 6993⟩, ⟨15, 23257, 2, false, 5263⟩, ⟨26, 22156, 10, false, 5200⟩, ⟨28, 12997, 12, false, 5200⟩, ⟨30, 40079, 0, true, 6993⟩, ⟨31, 13784, 6, false, 5200⟩, ⟨33, 13188, 2, false, 5200⟩, ⟨35, 39309, 10, true, 6993⟩, ⟨36, 40079, 0, true, 6993⟩, ⟨38, 12997, 12, false, 5200⟩, ⟨39, 37222, 14, false, 5200⟩, ⟨41, 9153, 11, true, 6993⟩, ⟨47, 8388, 15, false, 5200⟩, ⟨53, 40167, 8, true, 6993⟩, ⟨62, 8867, 3, true, 6993⟩, ⟨91, 21847, 5, false, 5200⟩, ⟨97, 40001, 7, true, 6993⟩, ⟨101, 26411, 15, false, 995⟩, ⟨103, 15494, 11, false, 754⟩, ⟨106, 13559, 14, true, 6993⟩, ⟨114, 18950, 8, true, 6229⟩, ⟨117, 19335, 8, true, 6932⟩]),
  (24, [⟨0, 23609, 2, false, 6993⟩, ⟨1, 5191, 0, false, 5191⟩, ⟨2, 23572, 10, false, 5171⟩, ⟨3, 5272, 11, true, 5200⟩, ⟨4, 39335, 6, false, 6993⟩, ⟨5, 12016, 4, false, 6616⟩, ⟨6, 11551, 9, true, 5200⟩, ⟨7, 11632, 12, false, 6616⟩, ⟨8, 39294, 1, false, 9025⟩, ⟨9, 11887, 5, true, 5200⟩, ⟨11, 5455, 9, false, 5191⟩, ⟨12, 23388, 2, false, 5171⟩, ⟨13, 5608, 0, true, 5200⟩, ⟨14, 39513, 14, false, 6993⟩, ⟨15, 23273, 10, false, 6993⟩, ⟨16, 5272, 11, true, 5200⟩, ⟨17, 23609, 2, false, 6993⟩, ⟨24, 5191, 0, false, 5191⟩, ⟨33, 13199, 4, false, 6959⟩, ⟨44, 13798, 15, false, 6948⟩, ⟨47, 8399, 14, false, 6959⟩, ⟨66, 39513, 14, false, 6993⟩, ⟨98, 24053, 10, false, 5849⟩, ⟨103, 15499, 11, false, 747⟩, ⟨107, 28455, 1, false, 927⟩, ⟨114, 18955, 12, true, 905⟩, ⟨115, 34012, 4, false, 1189⟩, ⟨117, 19331, 3, true, 7124⟩, ⟨119, 3390, 6, true, 918⟩])
]

def depthFiveADPBQColumnBlock82 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock82 depthFiveADPBQColumnExceptions82

private theorem depthFiveADPBQColumnBlock82_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 82 depthFiveADMHQColumnBlock82 depthFiveADPBQColumnExceptions82 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock82_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 82 depthFiveADPBQColumnBlock82 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock82_checked depthFiveADPBQColumnBlock82_reuse

def depthFiveADPBQColumnExceptions83 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock83 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock83 depthFiveADPBQColumnExceptions83

private theorem depthFiveADPBQColumnBlock83_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 83 depthFiveADMHQColumnBlock83 depthFiveADPBQColumnExceptions83 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock83_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 83 depthFiveADPBQColumnBlock83 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock83_checked depthFiveADPBQColumnBlock83_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
