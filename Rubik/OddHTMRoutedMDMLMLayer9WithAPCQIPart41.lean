module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_41 : List RawMixedReplayRow := [
  ⟨⟨12929, 0, []⟩,
    ⟨12929, rawLanesWithFallback 12929 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34018) ||| (Nat.shiftLeft 1 35951)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28937)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 7874, 0, false, 7874⟩, ⟨(some 9), 21506, 10, false, 9306⟩], 0x4000000000000010000000000000000000⟩,
    0⟩,
  ⟨⟨13708, 0, []⟩,
    ⟨13708, rawLanesWithFallback 13708 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17955)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28108)), 0, 0, ((Nat.shiftLeft 1 17955)), 0, 0, 0, 0], [⟨(some 2), 35079, 9, false, 13979⟩, ⟨(some 9), 22888, 1, false, 8152⟩], 0x8000000000800000000000001000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨13727, 0, []⟩,
    ⟨13727, rawLanesWithFallback 13727 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30860)), 0, 0, 0, ((Nat.shiftLeft 1 16874)), (decodePositions 4 0xea5a1ae041f8f02e4d), 0, 0, ((Nat.shiftLeft 1 1731) ||| (Nat.shiftLeft 1 31993)), ((Nat.shiftLeft 1 31922)), ((Nat.shiftLeft 1 9569) ||| (Nat.shiftLeft 1 19633) ||| (Nat.shiftLeft 1 26880)), ((Nat.shiftLeft 1 27636)), 0, 0, 0, 0, (decodePositions 5 0x752d0d7e81ae041f8f02e4d)], [⟨(some 0), 13060, 4, true, 1449⟩, ⟨(some 1), 8804, 1, true, 7412⟩, ⟨(some 8), 13716, 3, false, 2248⟩], 0x40c000000000000110320000400000202008000000000080000000000000000000⟩,
    0⟩,
  ⟨⟨13979, 0, []⟩,
    ⟨13979, rawLanesWithFallback 13979 0 #v[((Nat.shiftLeft 1 5372)), ((Nat.shiftLeft 1 29610) ||| (Nat.shiftLeft 1 30082)), 0, 0, ((Nat.shiftLeft 1 35064) ||| (Nat.shiftLeft 1 38722)), 0, ((Nat.shiftLeft 1 21747) ||| (Nat.shiftLeft 1 28419)), (decodePositions 4 0x128221c03c34078406c), 0, (decodePositions 5 0x88f80a9e60e4b01c2a037a2), (decodePositions 9 0x891c10da2203ec17c602cfa049ac074400b0c814fc), 0, ((Nat.shiftLeft 1 35064) ||| (Nat.shiftLeft 1 38722)), (decodePositions 6 0x17c60250b04484074400ca0814fc), 0, 0, (decodePositions 11 0x24aa83fa507df70bb80131ec21cc0430b05a660942c0b5a80a5c), ((Nat.shiftLeft 1 29610) ||| (Nat.shiftLeft 1 30082) ||| (Nat.shiftLeft 1 38722)), 0, (decodePositions 8 0x12d722247017c602cfa049ac06d980b0c814fc), ((Nat.shiftLeft 1 5372)), ((Nat.shiftLeft 1 28419) ||| (Nat.shiftLeft 1 34899)), (decodePositions 5 0x92aa064d40be300e88014fc), ((Nat.shiftLeft 1 14242) ||| (Nat.shiftLeft 1 21747) ||| (Nat.shiftLeft 1 29112))], [⟨(some 0), 13647, 12, true, 6405⟩, ⟨(some 1), 8945, 10, true, 6405⟩, ⟨(some 2), 34848, 2, false, 15860⟩, ⟨(some 4), 16148, 0, false, 16148⟩, ⟨(some 5), 14128, 0, false, 14128⟩, ⟨(some 7), 13708, 0, false, 13708⟩, ⟨(some 8), 13928, 6, false, 165⟩, ⟨(some 9), 22378, 7, false, 165⟩], 0xc1c08222006040001020e00000383060000c08300000440900004000000010200⟩,
    0⟩,
  ⟨⟨14012, 0, []⟩,
    ⟨14012, rawLanesWithFallback 14012 0 #v[0, ((Nat.shiftLeft 1 22041)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1499)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 13608, 14, true, 1467⟩], 0x4000000000000000000000000001000⟩,
    0⟩,
  ⟨⟨14128, 0, []⟩,
    ⟨14128, rawLanesWithFallback 14128 0 #v[0, 0, 0, ((Nat.shiftLeft 1 34607)), 0, ((Nat.shiftLeft 1 38582)), 0, 0, ((Nat.shiftLeft 1 22136)), 0, 0, 0, 0, ((Nat.shiftLeft 1 12919)), ((Nat.shiftLeft 1 19470) ||| (Nat.shiftLeft 1 34607)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12919) ||| (Nat.shiftLeft 1 35673)), 0], [⟨(some 1), 9064, 10, true, 6987⟩, ⟨(some 8), 13904, 1, true, 6987⟩, ⟨(some 9), 22709, 0, true, 6987⟩], 0x1800000000000000000000101200000000000002000000010000080000000000⟩,
    0⟩,
  ⟨⟨14206, 0, []⟩,
    ⟨14206, rawLanesWithFallback 14206 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19061) ||| (Nat.shiftLeft 1 30202)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29974)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30202)), 0], [⟨(some 2), 35188, 3, true, 13986⟩, ⟨(some 7), 14106, 7, true, 13986⟩], 0x400000000000000000000000004000000000000000100000000000000000000⟩,
    0⟩,
  ⟨⟨14309, 0, []⟩,
    ⟨14309, rawLanesWithFallback 14309 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 25376)), 0, 0, ((Nat.shiftLeft 1 29971)), 0, ((Nat.shiftLeft 1 25528)), 0, 0, 0, ((Nat.shiftLeft 1 29971)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 13318, 14, false, 1151⟩, ⟨(some 1), 9278, 4, false, 8254⟩, ⟨(some 3), 36761, 7, true, 2081⟩], 0x1000000000080000040000000400000000000⟩,
    0⟩,
  ⟨⟨15860, 0, []⟩,
    ⟨15860, rawLanesWithFallback 15860 0 #v[((Nat.shiftLeft 1 18005) ||| (Nat.shiftLeft 1 30280)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31906)), ((Nat.shiftLeft 1 39558)), 0, 0, ((Nat.shiftLeft 1 1671) ||| (Nat.shiftLeft 1 8727)), 0, 0, 0], [⟨(some 0), 15840, 3, false, 20⟩, ⟨(some 1), 20, 0, false, 20⟩, ⟨(some 2), 14249, 10, false, 13979⟩, ⟨(some 8), 26588, 1, false, 17612⟩, ⟨(some 9), 17612, 0, false, 17612⟩], 0x2040000000100800000000000000000000000000000000000000000402⟩,
    0⟩,
  ⟨⟨16148, 0, []⟩,
    ⟨16148, rawLanesWithFallback 16148 0 #v[0, ((Nat.shiftLeft 1 11640)), ((Nat.shiftLeft 1 18657) ||| (Nat.shiftLeft 1 18873)), 0, 0, 0, ((Nat.shiftLeft 1 11640)), (decodePositions 11 0x26c48486688e3f0c55015df023f80469107a740d8e00b4c80479), 0, ((Nat.shiftLeft 1 18) ||| (Nat.shiftLeft 1 5059)), 0, ((Nat.shiftLeft 1 18657)), 0, 0, 0, ((Nat.shiftLeft 1 18873)), (decodePositions 7 0x2433431540577c08fe011a44207900479), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18) ||| (Nat.shiftLeft 1 5059) ||| (Nat.shiftLeft 1 11640))], [⟨(some 0), 16512, 3, false, 308⟩, ⟨(some 1), 308, 0, false, 308⟩, ⟨(some 3), 34848, 2, false, 15860⟩, ⟨(some 6), 15860, 0, false, 15860⟩, ⟨(some 8), 26162, 6, false, 308⟩, ⟨(some 9), 17346, 7, false, 308⟩], 0x40000000000000000002144000000000040000100000d0c8000000000080100000⟩,
    0⟩,
  ⟨⟨16292, 0, []⟩,
    ⟨16292, rawLanesWithFallback 16292 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17136)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17889)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 14154, 6, true, 9028⟩, ⟨(some 8), 26125, 5, false, 6442⟩], 0x100000000000000000000000400000000000000⟩,
    0⟩,
  ⟨⟨16532, 0, []⟩,
    ⟨16532, rawLanesWithFallback 16532 0 #v[0, ((Nat.shiftLeft 1 8138)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8138)), ((Nat.shiftLeft 1 1998) ||| (Nat.shiftLeft 1 8175) ||| (Nat.shiftLeft 1 20242)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22527)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8138) ||| (Nat.shiftLeft 1 16100) ||| (Nat.shiftLeft 1 20924)), 0, 0, (decodePositions 5 0x4f1208e0c0ba940ecb815ba), ((Nat.shiftLeft 1 8138) ||| (Nat.shiftLeft 1 16100) ||| (Nat.shiftLeft 1 20924)), 0, 0], [⟨(some 0), 16128, 5, true, 308⟩, ⟨(some 1), 692, 0, true, 308⟩, ⟨(some 2), 13913, 1, true, 7169⟩, ⟨(some 3), 34580, 1, false, 308⟩, ⟨(some 6), 16512, 3, false, 308⟩, ⟨(some 8), 26010, 8, false, 17882⟩, ⟨(some 9), 17882, 0, false, 17882⟩], 0x4040a00000008000000000002000000000000080c2000000000000008000⟩,
    0⟩
]

private theorem apcqiReplayRows9_41_checked : apcqiReplayRows9_41.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_41_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_41 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_41_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
