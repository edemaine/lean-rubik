module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_43 : List RawMixedReplayRow := [
  ⟨⟨1240, 0, []⟩, ⟨1240, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21663)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2574)), 0, ((Nat.shiftLeft 1 2574)), ((Nat.shiftLeft 1 21663)), 0, 0, ((Nat.shiftLeft 1 251) ||| (Nat.shiftLeft 1 2574) ||| (Nat.shiftLeft 1 30980)), 0, 0], [⟨(some 2), 4239, 0, true, 2699⟩, ⟨(some 7), 6322, 3, true, 5865⟩, ⟨(some 8), 1244, 0, false, 1244⟩], 0x1800000008000400001000000000000000000000008000000000000000000⟩, 0⟩,
  ⟨⟨1242, 0, []⟩, ⟨1242, #v[((Nat.shiftLeft 1 10317) ||| (Nat.shiftLeft 1 26039)), (decodePositions 5 0x7dea0e90219fdc17750133a), (decodePositions 4 0xfbd40bba8099d00c98), ((Nat.shiftLeft 1 23752)), (decodePositions 4 0xfbd419fdc099d00c98), ((Nat.shiftLeft 1 10317)), ((Nat.shiftLeft 1 4922) ||| (Nat.shiftLeft 1 26615) ||| (Nat.shiftLeft 1 32234)), ((Nat.shiftLeft 1 11162) ||| (Nat.shiftLeft 1 27051)), ((Nat.shiftLeft 1 10317)), (decodePositions 5 0x8f740fbd41483c0e3a8133a), 0, ((Nat.shiftLeft 1 8106)), (decodePositions 6 0x3a40867f70b2da04ce8064c00037), ((Nat.shiftLeft 1 34880)), ((Nat.shiftLeft 1 10317)), (decodePositions 5 0x84680a41e0bba8099d00037), 0, ((Nat.shiftLeft 1 32234)), ((Nat.shiftLeft 1 55)), ((Nat.shiftLeft 1 11162)), 0, ((Nat.shiftLeft 1 32234)), ((Nat.shiftLeft 1 34880)), (decodePositions 4 0xfefe1483c0fd50133a)], [⟨(some 2), 4224, 0, false, 4224⟩, ⟨(some 4), 1476, 0, false, 1476⟩, ⟨(some 5), 21429, 6, false, 5951⟩, ⟨(some 7), 6335, 0, false, 6335⟩, ⟨(some 9), 32971, 3, false, 1239⟩], 0x2901008000001040080000200020201480400002404024012020068080480a4420⟩, 0⟩,
  ⟨⟨1244, 0, []⟩, ⟨1244, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1407)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5466)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17712))], [⟨(some 3), 4469, 10, false, 1270⟩, ⟨(some 8), 1240, 0, false, 1240⟩], 0x400000000000000000000000000000000020000000000008000000000000000000⟩, 0⟩,
  ⟨⟨1246, 0, []⟩, ⟨1246, #v[((Nat.shiftLeft 1 38593)), 0, ((Nat.shiftLeft 1 12497)), ((Nat.shiftLeft 1 38593)), ((Nat.shiftLeft 1 12497)), 0, ((Nat.shiftLeft 1 836) ||| (Nat.shiftLeft 1 26311)), 0, 0, ((Nat.shiftLeft 1 8446) ||| (Nat.shiftLeft 1 11775) ||| (Nat.shiftLeft 1 12497)), ((Nat.shiftLeft 1 38593)), ((Nat.shiftLeft 1 8446)), ((Nat.shiftLeft 1 14454)), 0, 0, 0, ((Nat.shiftLeft 1 38593)), 0, 0, 0, ((Nat.shiftLeft 1 38593)), 0, 0, ((Nat.shiftLeft 1 836))], [⟨(some 0), 1181, 10, true, 359⟩, ⟨(some 1), 15646, 11, false, 1184⟩, ⟨(some 8), 1237, 0, false, 1237⟩, ⟨(some 9), 32973, 1, false, 7145⟩], 0x800000002000000000020000000000004800802000000010080040040100000200⟩, 0⟩,
  ⟨⟨1247, 0, []⟩, ⟨1247, #v[0, ((Nat.shiftLeft 1 3633) ||| (Nat.shiftLeft 1 33052)), ((Nat.shiftLeft 1 21563)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3633) ||| (Nat.shiftLeft 1 33052) ||| (Nat.shiftLeft 1 36642)), 0, ((Nat.shiftLeft 1 36642)), ((Nat.shiftLeft 1 2044)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33052)), 0, 0, ((Nat.shiftLeft 1 33052)), 0, ((Nat.shiftLeft 1 17441) ||| (Nat.shiftLeft 1 20794))], [⟨(some 0), 1180, 4, false, 47⟩, ⟨(some 1), 15647, 11, false, 1185⟩, ⟨(some 3), 4466, 10, false, 1266⟩, ⟨(some 6), 26492, 7, false, 6421⟩, ⟨(some 8), 1236, 0, false, 1236⟩, ⟨(some 9), 32972, 1, false, 7148⟩], 0x900000020000000100000000000000010020001030000000000000000080003000⟩, 0⟩,
  ⟨⟨1254, 0, []⟩, ⟨1254, #v[0, ((Nat.shiftLeft 1 28761)), ((Nat.shiftLeft 1 12054)), ((Nat.shiftLeft 1 29533)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35062)), 0, 0, ((Nat.shiftLeft 1 28761) ||| (Nat.shiftLeft 1 35062)), 0, ((Nat.shiftLeft 1 35062)), ((Nat.shiftLeft 1 18029)), ((Nat.shiftLeft 1 29533)), 0, ((Nat.shiftLeft 1 18029) ||| (Nat.shiftLeft 1 35062)), ((Nat.shiftLeft 1 29533)), ((Nat.shiftLeft 1 35062))], [⟨(some 2), 4270, 10, false, 1349⟩, ⟨(some 7), 6266, 9, false, 1349⟩, ⟨(some 9), 32936, 6, false, 1169⟩], 0x11000840008004000400001000000008000000000000000000000080040080000⟩, 0⟩,
  ⟨⟨1258, 0, []⟩, ⟨1258, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6594)), 0, 0, 0, 0, 0], [⟨(some 7), 6269, 0, false, 6269⟩], 0x4000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1261, 0, []⟩, ⟨1261, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 29639)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7724)), 0, 0, 0, ((Nat.shiftLeft 1 7724)), 0, ((Nat.shiftLeft 1 10124)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1160, 0, false, 1160⟩, ⟨(some 9), 32929, 5, false, 7860⟩], 0x100080000000000800000000000000000000200000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_43_checked : mhnbReplayRows12_43.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_43_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_43 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_43_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
