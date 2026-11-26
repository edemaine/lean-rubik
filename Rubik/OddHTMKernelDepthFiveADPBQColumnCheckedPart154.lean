module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart154
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions616 : ADPBQColumnExceptions := [
  (29, [⟨0, 11865, 8, false, 6161⟩, ⟨1, 23449, 9, false, 5384⟩, ⟨2, 5384, 0, false, 5384⟩, ⟨3, 39453, 1, false, 6161⟩, ⟨4, 5677, 3, false, 2023⟩, ⟨5, 5157, 7, false, 1954⟩, ⟨6, 23095, 13, false, 2023⟩, ⟨7, 38968, 7, false, 1840⟩, ⟨8, 12156, 3, false, 1840⟩, ⟨9, 5065, 7, false, 3384⟩, ⟨10, 23753, 2, false, 6275⟩, ⟨11, 11665, 12, false, 1954⟩, ⟨13, 11757, 4, false, 6659⟩, ⟨42, 11665, 12, false, 1954⟩, ⟨98, 26269, 15, false, 6094⟩])
]

def depthFiveADPBQColumnBlock616 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock616 depthFiveADPBQColumnExceptions616

private theorem depthFiveADPBQColumnBlock616_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 616 depthFiveADMHQColumnBlock616 depthFiveADPBQColumnExceptions616 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock616_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 616 depthFiveADPBQColumnBlock616 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock616_checked depthFiveADPBQColumnBlock616_reuse

def depthFiveADPBQColumnExceptions617 : ADPBQColumnExceptions := [
  (20, [⟨1, 23399, 4, true, 6993⟩, ⟨2, 5464, 11, false, 5200⟩, ⟨3, 39508, 6, false, 14068⟩, ⟨4, 5599, 8, false, 5263⟩, ⟨5, 5200, 0, false, 5200⟩, ⟨6, 23257, 2, false, 5263⟩, ⟨7, 39045, 2, true, 6993⟩, ⟨8, 12007, 8, false, 5200⟩, ⟨9, 5263, 0, false, 5263⟩, ⟨10, 23577, 12, true, 6993⟩, ⟨11, 11623, 3, false, 5200⟩, ⟨12, 39309, 10, true, 6993⟩, ⟨14, 23593, 10, false, 5263⟩, ⟨15, 39324, 1, false, 14068⟩, ⟨18, 13188, 2, false, 5200⟩, ⟨20, 40167, 8, true, 6993⟩, ⟨23, 40079, 0, true, 6993⟩, ⟨26, 13188, 2, false, 5200⟩, ⟨28, 21965, 4, false, 5200⟩, ⟨30, 9153, 11, true, 6993⟩, ⟨31, 37222, 14, false, 5200⟩, ⟨39, 8079, 9, true, 6993⟩, ⟨47, 37151, 13, true, 6993⟩, ⟨56, 8079, 9, true, 6993⟩, ⟨59, 8867, 3, true, 6993⟩, ⟨63, 8867, 3, true, 6993⟩, ⟨98, 26411, 15, false, 995⟩, ⟨101, 15230, 13, true, 1093⟩, ⟨103, 4955, 0, true, 1167⟩, ⟨107, 18950, 8, true, 6229⟩, ⟨114, 36523, 12, true, 1167⟩, ⟨117, 3405, 0, false, 3405⟩, ⟨119, 20580, 6, true, 1093⟩, ⟨120, 15494, 11, false, 754⟩]),
  (25, [⟨0, 11887, 5, true, 5200⟩, ⟨1, 23388, 2, false, 5171⟩, ⟨2, 5455, 9, false, 5191⟩, ⟨3, 39513, 14, false, 6993⟩, ⟨4, 5608, 0, true, 5200⟩, ⟨5, 5191, 0, false, 5191⟩, ⟨6, 23273, 10, false, 6993⟩, ⟨7, 39030, 8, false, 9025⟩, ⟨9, 5272, 11, true, 5200⟩, ⟨13, 11551, 9, true, 5200⟩, ⟨14, 23609, 2, false, 6993⟩, ⟨15, 39335, 6, false, 6993⟩, ⟨26, 13199, 4, false, 6959⟩, ⟨32, 5455, 9, false, 5191⟩, ⟨39, 8075, 2, false, 6959⟩, ⟨63, 8871, 15, false, 6959⟩, ⟨98, 26415, 1, true, 1355⟩, ⟨101, 15235, 12, true, 182⟩, ⟨103, 4959, 0, true, 1259⟩, ⟨107, 18955, 12, true, 905⟩, ⟨114, 36518, 14, true, 9747⟩, ⟨117, 3390, 6, true, 918⟩, ⟨120, 15499, 11, false, 747⟩])
]

def depthFiveADPBQColumnBlock617 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock617 depthFiveADPBQColumnExceptions617

private theorem depthFiveADPBQColumnBlock617_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 617 depthFiveADMHQColumnBlock617 depthFiveADPBQColumnExceptions617 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock617_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 617 depthFiveADPBQColumnBlock617 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock617_checked depthFiveADPBQColumnBlock617_reuse

def depthFiveADPBQColumnExceptions618 : ADPBQColumnExceptions := [
  (11, [⟨0, 11915, 4, false, 6881⟩, ⟨1, 23343, 4, true, 6635⟩, ⟨2, 5429, 0, false, 5429⟩, ⟨4, 5638, 14, false, 5510⟩, ⟨5, 5171, 0, false, 5171⟩, ⟨6, 23173, 12, false, 5510⟩, ⟨7, 39008, 1, false, 5429⟩, ⟨8, 12111, 6, true, 6635⟩, ⟨9, 5175, 11, false, 5171⟩, ⟨10, 23618, 10, false, 5191⟩, ⟨11, 11535, 3, false, 6616⟩, ⟨12, 39266, 12, false, 9025⟩, ⟨13, 11531, 8, false, 6616⟩, ⟨14, 23634, 2, false, 5191⟩, ⟨19, 23343, 4, true, 6635⟩, ⟨32, 5429, 0, false, 5429⟩, ⟨35, 12111, 6, true, 6635⟩, ⟨48, 39008, 1, false, 5429⟩]),
  (45, [⟨0, 11991, 3, false, 6881⟩, ⟨1, 23305, 5, false, 5510⟩, ⟨2, 5510, 0, false, 5510⟩, ⟨3, 39597, 1, false, 6881⟩, ⟨4, 5554, 11, false, 5510⟩, ⟨5, 5272, 11, true, 5200⟩, ⟨6, 23209, 9, false, 5510⟩, ⟨7, 39093, 13, false, 6881⟩, ⟨8, 12035, 8, false, 6881⟩, ⟨9, 5191, 0, false, 5191⟩, ⟨10, 23609, 2, false, 6993⟩, ⟨11, 11551, 9, true, 5200⟩, ⟨12, 39335, 6, false, 6993⟩, ⟨20, 40108, 7, false, 5429⟩, ⟨29, 5272, 11, true, 5200⟩, ⟨31, 37245, 4, false, 9059⟩, ⟨36, 9203, 3, true, 6635⟩, ⟨40, 11551, 9, true, 5200⟩, ⟨58, 8343, 1, false, 7047⟩, ⟨94, 13465, 12, false, 5429⟩, ⟨104, 39831, 8, true, 6635⟩])
]

def depthFiveADPBQColumnBlock618 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock618 depthFiveADPBQColumnExceptions618

private theorem depthFiveADPBQColumnBlock618_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 618 depthFiveADMHQColumnBlock618 depthFiveADPBQColumnExceptions618 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock618_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 618 depthFiveADPBQColumnBlock618 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock618_checked depthFiveADPBQColumnBlock618_reuse

def depthFiveADPBQColumnExceptions619 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock619 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock619 depthFiveADPBQColumnExceptions619

private theorem depthFiveADPBQColumnBlock619_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 619 depthFiveADMHQColumnBlock619 depthFiveADPBQColumnExceptions619 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock619_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 619 depthFiveADPBQColumnBlock619 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock619_checked depthFiveADPBQColumnBlock619_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
