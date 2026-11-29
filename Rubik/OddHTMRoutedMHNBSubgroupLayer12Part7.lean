module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_7 : List RawMixedReplayRow := [
  ⟨⟨161, 0, []⟩, ⟨161, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 3114)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33461)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3114)), 0, ((Nat.shiftLeft 1 4359)), 0, 0, 0], [⟨(some 5), 22504, 10, false, 6989⟩, ⟨(some 8), 4720, 10, false, 1894⟩, ⟨(some 9), 30377, 2, false, 1990⟩], 0x400010000000000000000000400000000000000000040000000000000⟩, 0⟩,
  ⟨⟨165, 0, []⟩, ⟨165, #v[((Nat.shiftLeft 1 4455)), 0, 0, ((Nat.shiftLeft 1 39019)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21050)), 0, 0, 0, ((Nat.shiftLeft 1 28067)), 0, 0, 0, 0, ((Nat.shiftLeft 1 39019)), 0, 0, 0, 0], [⟨(some 1), 16005, 6, false, 13979⟩], 0x80000000000001000000000010000000000000000000800000004⟩, 0⟩,
  ⟨⟨167, 0, []⟩, ⟨167, #v[0, ((Nat.shiftLeft 1 29468)), 0, 0, ((Nat.shiftLeft 1 4737)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29468)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 220, 4, true, 37⟩, ⟨(some 2), 26, 0, false, 26⟩, ⟨(some 7), 8107, 5, true, 5879⟩], 0x10000000000000000000200000080000⟩, 0⟩,
  ⟨⟨170, 0, []⟩, ⟨170, #v[((Nat.shiftLeft 1 18988)), 0, 0, ((Nat.shiftLeft 1 11090) ||| (Nat.shiftLeft 1 24610) ||| (Nat.shiftLeft 1 36146)), 0, 0, 0, ((Nat.shiftLeft 1 3053) ||| (Nat.shiftLeft 1 5623) ||| (Nat.shiftLeft 1 5624)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36146)), 0, 0, ((Nat.shiftLeft 1 18988)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18988) ||| (Nat.shiftLeft 1 22490)), 0], [⟨(some 1), 16010, 9, true, 981⟩, ⟨(some 8), 4682, 4, false, 146⟩, ⟨(some 9), 30416, 2, true, 1217⟩], 0x1800000000000000020000000200000000000000008000000000080800000200⟩, 0⟩,
  ⟨⟨171, 0, []⟩, ⟨171, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9354)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13043)), 0, 0, 0, 0], [⟨(some 4), 652, 4, true, 43⟩, ⟨(some 5), 22473, 8, false, 5967⟩], 0x400000000000000000000000000200000000000000000000000000⟩, 0⟩,
  ⟨⟨176, 0, []⟩, ⟨176, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9211)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4688, 15, true, 766⟩], 0x80000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨177, 0, []⟩, ⟨177, #v[((Nat.shiftLeft 1 156)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12253)), 0, 0, ((Nat.shiftLeft 1 32329)), 0, 0, 0, ((Nat.shiftLeft 1 12253)), ((Nat.shiftLeft 1 156)), 0, 0, 0, 0], [⟨(some 0), 204, 12, false, 91⟩, ⟨(some 1), 16017, 9, true, 6045⟩, ⟨(some 8), 4689, 10, false, 1126⟩], 0x4000080000000001000000004000000000000000000000000000200⟩, 0⟩,
  ⟨⟨185, 0, []⟩, ⟨185, #v[0, ((Nat.shiftLeft 1 34196)), ((Nat.shiftLeft 1 10114)), (decodePositions 6 0x3df3072fb084a60eb64076980893), 0, ((Nat.shiftLeft 1 2195) ||| (Nat.shiftLeft 1 15065) ||| (Nat.shiftLeft 1 32185)), ((Nat.shiftLeft 1 20915)), (decodePositions 4 0xe5f61094c1d6c8178a), ((Nat.shiftLeft 1 28818)), ((Nat.shiftLeft 1 11242) ||| (Nat.shiftLeft 1 23411)), (decodePositions 5 0x72fb091760eb641a5e00875), ((Nat.shiftLeft 1 12491)), 0, (decodePositions 7 0x221343df3072fb077a60eb641884814dd), 0, ((Nat.shiftLeft 1 23411) ||| (Nat.shiftLeft 1 31706) ||| (Nat.shiftLeft 1 35069)), ((Nat.shiftLeft 1 2195) ||| (Nat.shiftLeft 1 15065) ||| (Nat.shiftLeft 1 29435)), ((Nat.shiftLeft 1 3073)), ((Nat.shiftLeft 1 10114)), (decodePositions 5 0x884d0f0360eb640eef814dd), 0, ((Nat.shiftLeft 1 10114)), 0, 0], [⟨(some 0), 198, 0, false, 198⟩, ⟨(some 1), 16025, 3, false, 11685⟩, ⟨(some 8), 4697, 15, true, 874⟩, ⟨(some 9), 30424, 2, true, 1282⟩], 0x100000c08800012028040030300000581803002c0880301000c0480200000⟩, 0⟩
]

private theorem mhnbReplayRows12_7_checked : mhnbReplayRows12_7.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_7_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_7 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_7_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
