module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart65
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions260 : ADPBQColumnExceptions := [
  (47, [⟨0, 33468, 6, false, 5169⟩, ⟨1, 16696, 1, false, 5896⟩, ⟨2, 33479, 2, false, 8807⟩, ⟨3, 16687, 3, false, 5169⟩, ⟨5, 31783, 7, true, 1190⟩, ⟨6, 1456, 0, false, 1456⟩, ⟨7, 1447, 0, false, 1447⟩, ⟨8, 29433, 4, false, 7401⟩, ⟨9, 26680, 7, true, 1840⟩, ⟨10, 19437, 13, true, 6357⟩, ⟨11, 28481, 0, true, 6357⟩, ⟨12, 3175, 10, true, 1190⟩, ⟨13, 34422, 8, true, 5384⟩, ⟨14, 4288, 0, true, 1840⟩, ⟨15, 18265, 2, true, 5384⟩, ⟨16, 16687, 3, false, 5169⟩, ⟨18, 31936, 4, false, 5896⟩, ⟨21, 33479, 2, false, 8807⟩, ⟨26, 31936, 4, false, 5896⟩, ⟨29, 31783, 7, true, 1190⟩, ⟨36, 28799, 1, false, 7401⟩, ⟨39, 32391, 4, false, 6203⟩, ⟨40, 28481, 0, true, 6357⟩, ⟨41, 4184, 0, true, 1190⟩, ⟨42, 28481, 0, true, 6357⟩, ⟨47, 3277, 0, true, 1195⟩, ⟨49, 34527, 7, true, 6357⟩, ⟨53, 34527, 7, true, 6357⟩, ⟨56, 32391, 4, false, 6203⟩, ⟨77, 18265, 2, true, 5384⟩, ⟨107, 5435, 0, true, 5367⟩, ⟨112, 27000, 5, false, 40⟩]),
  (60, [⟨0, 33460, 2, false, 5900⟩, ⟨1, 16680, 3, false, 9⟩, ⟨2, 33465, 2, false, 7415⟩, ⟨3, 16700, 1, false, 5900⟩, ⟨5, 31796, 7, true, 1382⟩, ⟨6, 1440, 4, false, 4⟩, ⟨7, 1460, 0, false, 1460⟩, ⟨8, 29447, 4, false, 17615⟩, ⟨9, 26664, 5, true, 436⟩, ⟨10, 19417, 3, false, 297⟩, ⟨11, 28470, 9, false, 297⟩, ⟨12, 3188, 10, true, 1382⟩, ⟨13, 34433, 0, true, 6069⟩, ⟨14, 4272, 4, true, 436⟩, ⟨15, 18285, 12, true, 6069⟩, ⟨18, 31920, 6, false, 1460⟩, ⟨29, 31796, 7, true, 1382⟩, ⟨30, 28785, 1, false, 7415⟩, ⟨31, 3647, 0, false, 3647⟩, ⟨35, 29447, 4, false, 17615⟩, ⟨39, 32394, 3, true, 1387⟩, ⟨57, 1440, 4, false, 4⟩, ⟨60, 3188, 10, true, 1382⟩, ⟨73, 34433, 0, true, 6069⟩])
]

def depthFiveADPBQColumnBlock260 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock260 depthFiveADPBQColumnExceptions260

private theorem depthFiveADPBQColumnBlock260_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 260 depthFiveADMHQColumnBlock260 depthFiveADPBQColumnExceptions260 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock260_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 260 depthFiveADPBQColumnBlock260 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock260_checked depthFiveADPBQColumnBlock260_reuse

def depthFiveADPBQColumnExceptions261 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock261 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock261 depthFiveADPBQColumnExceptions261

private theorem depthFiveADPBQColumnBlock261_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 261 depthFiveADMHQColumnBlock261 depthFiveADPBQColumnExceptions261 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock261_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 261 depthFiveADPBQColumnBlock261 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock261_checked depthFiveADPBQColumnBlock261_reuse

def depthFiveADPBQColumnExceptions262 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock262 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock262 depthFiveADPBQColumnExceptions262

private theorem depthFiveADPBQColumnBlock262_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 262 depthFiveADMHQColumnBlock262 depthFiveADPBQColumnExceptions262 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock262_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 262 depthFiveADPBQColumnBlock262 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock262_checked depthFiveADPBQColumnBlock262_reuse

def depthFiveADPBQColumnExceptions263 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock263 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock263 depthFiveADPBQColumnExceptions263

private theorem depthFiveADPBQColumnBlock263_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 263 depthFiveADMHQColumnBlock263 depthFiveADPBQColumnExceptions263 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock263_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 263 depthFiveADPBQColumnBlock263 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock263_checked depthFiveADPBQColumnBlock263_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
