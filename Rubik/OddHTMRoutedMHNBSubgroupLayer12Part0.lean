module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_0 : List RawMixedReplayRow := [
  ⟨⟨1, 0, []⟩, ⟨1, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11857)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11857)), 0, 0, 0], [⟨(some 6), 27361, 1, false, 678⟩], 0x800000000000000020000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨3, 0, []⟩, ⟨3, #v[0, ((Nat.shiftLeft 1 1416)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25415)), 0, 0, ((Nat.shiftLeft 1 25415)), 0, ((Nat.shiftLeft 1 23015) ||| (Nat.shiftLeft 1 34994)), ((Nat.shiftLeft 1 25415)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25415)), ((Nat.shiftLeft 1 25415)), 0, ((Nat.shiftLeft 1 25415)), 0], [⟨(some 1), 15843, 8, false, 860⟩, ⟨(some 6), 27363, 13, true, 454⟩, ⟨(some 8), 4371, 10, false, 47⟩, ⟨(some 9), 30483, 15, false, 1532⟩], 0x1000004008000000000000000200084001000000008000000000000000100000⟩, 0⟩,
  ⟨⟨7, 0, []⟩, ⟨7, #v[(decodePositions 7 0x236e0395b056d70777c0e9301460805d0), 0, ((Nat.shiftLeft 1 2386) ||| (Nat.shiftLeft 1 8123) ||| (Nat.shiftLeft 1 36209)), ((Nat.shiftLeft 1 4852)), ((Nat.shiftLeft 1 7306) ||| (Nat.shiftLeft 1 8123) ||| (Nat.shiftLeft 1 36209)), 0, ((Nat.shiftLeft 1 10341)), 0, ((Nat.shiftLeft 1 10433) ||| (Nat.shiftLeft 1 22231) ||| (Nat.shiftLeft 1 29366)), 0, ((Nat.shiftLeft 1 10433) ||| (Nat.shiftLeft 1 22231) ||| (Nat.shiftLeft 1 29366)), 0, ((Nat.shiftLeft 1 2386) ||| (Nat.shiftLeft 1 8123)), ((Nat.shiftLeft 1 4852) ||| (Nat.shiftLeft 1 14897)), (decodePositions 5 0x72b60adae0e8c41460805d0), 0, ((Nat.shiftLeft 1 10433) ||| (Nat.shiftLeft 1 29366)), 0, ((Nat.shiftLeft 1 3168) ||| (Nat.shiftLeft 1 8123) ||| (Nat.shiftLeft 1 36347)), ((Nat.shiftLeft 1 14897)), (decodePositions 4 0xadae0a304097a005d0), 0, (decodePositions 5 0x72b60adae0e8c41460805d0), 0], [⟨(some 2), 558, 0, true, 198⟩, ⟨(some 4), 222, 11, true, 198⟩, ⟨(some 8), 4375, 7, true, 2996⟩, ⟨(some 9), 30487, 2, true, 2996⟩], 0x1820006084018000020000182300600001800006000010000060080180000628⟩, 0⟩,
  ⟨⟨16, 0, []⟩, ⟨16, #v[((Nat.shiftLeft 1 2361)), 0, ((Nat.shiftLeft 1 8823)), (decodePositions 4 0xc7be0318405bb80939), ((Nat.shiftLeft 1 8823) ||| (Nat.shiftLeft 1 10412) ||| (Nat.shiftLeft 1 22110)), ((Nat.shiftLeft 1 2935) ||| (Nat.shiftLeft 1 25567) ||| (Nat.shiftLeft 1 32775)), 0, (decodePositions 4 0x11cc62001c3d2707a30), ((Nat.shiftLeft 1 2361)), 0, ((Nat.shiftLeft 1 2361)), 0, ((Nat.shiftLeft 1 3663) ||| (Nat.shiftLeft 1 8823) ||| (Nat.shiftLeft 1 10412)), ((Nat.shiftLeft 1 25567) ||| (Nat.shiftLeft 1 36451)), ((Nat.shiftLeft 1 2984) ||| (Nat.shiftLeft 1 8215)), 0, ((Nat.shiftLeft 1 2361) ||| (Nat.shiftLeft 1 25567) ||| (Nat.shiftLeft 1 30711)), 0, ((Nat.shiftLeft 1 8823) ||| (Nat.shiftLeft 1 32129)), (decodePositions 5 0x8e631000e1e8c031ef82017), ((Nat.shiftLeft 1 2361) ||| (Nat.shiftLeft 1 2935) ||| (Nat.shiftLeft 1 25567)), 0, ((Nat.shiftLeft 1 2984) ||| (Nat.shiftLeft 1 8215)), 0], [⟨(some 0), 7, 0, false, 7⟩, ⟨(some 4), 237, 11, true, 185⟩, ⟨(some 5), 22337, 13, true, 185⟩, ⟨(some 8), 4384, 7, true, 1449⟩, ⟨(some 9), 30496, 2, true, 1449⟩], 0x8000022040180000620000801006020000800004040000100202c4080000020⟩, 0⟩,
  ⟨⟨17, 0, []⟩, ⟨17, #v[0, 0, ((Nat.shiftLeft 1 18815)), 0, ((Nat.shiftLeft 1 2484)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27803)), ((Nat.shiftLeft 1 11155) ||| (Nat.shiftLeft 1 33715)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24804)), 0], [⟨(some 2), 572, 0, true, 188⟩, ⟨(some 3), 689, 0, true, 405⟩, ⟨(some 4), 236, 11, true, 188⟩, ⟨(some 7), 7936, 1, true, 160⟩], 0x40000000000000000005040000000000000000000000000000800008000000⟩, 0⟩,
  ⟨⟨27, 0, []⟩, ⟨27, #v[0, ((Nat.shiftLeft 1 26599)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26599)), 0, 0, 0, 0, 0], [⟨(some 1), 15867, 9, true, 5804⟩], 0x100000000000000000000000000000000000000000000002000⟩, 0⟩,
  ⟨⟨30, 0, []⟩, ⟨30, #v[((Nat.shiftLeft 1 16567) ||| (Nat.shiftLeft 1 30390)), ((Nat.shiftLeft 1 30179)), 0, (decodePositions 4 0xed6c13c48262184569), 0, ((Nat.shiftLeft 1 25777) ||| (Nat.shiftLeft 1 30390)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30390) ||| (Nat.shiftLeft 1 38104)), 0, 0, 0, ((Nat.shiftLeft 1 21570) ||| (Nat.shiftLeft 1 33508)), ((Nat.shiftLeft 1 10104) ||| (Nat.shiftLeft 1 30390)), 0, 0, ((Nat.shiftLeft 1 22048) ||| (Nat.shiftLeft 1 30390)), 0], [⟨(some 0), 113, 0, true, 69⟩, ⟨(some 2), 513, 11, false, 479⟩, ⟨(some 3), 632, 11, false, 454⟩, ⟨(some 4), 155, 0, false, 155⟩, ⟨(some 7), 7968, 5, false, 51⟩, ⟨(some 8), 4344, 7, false, 26⟩], 0x8000000040800000000040800000000000000000000000400060400008002⟩, 0⟩,
  ⟨⟨31, 0, []⟩, ⟨31, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34186)), ((Nat.shiftLeft 1 35114)), 0, 0, 0, ((Nat.shiftLeft 1 21472)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34186)), 0, 0, 0, 0, 0], [⟨(some 0), 112, 0, true, 64⟩, ⟨(some 1), 15871, 9, true, 5204⟩, ⟨(some 8), 4345, 12, false, 1224⟩], 0x100000000000000000400000000000040100000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_0_checked : mhnbReplayRows12_0.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_0_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_0 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
