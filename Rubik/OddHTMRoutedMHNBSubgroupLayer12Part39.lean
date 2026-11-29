module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_39 : List RawMixedReplayRow := [
  ⟨⟨1185, 0, []⟩, ⟨1185, #v[0, 0, ((Nat.shiftLeft 1 8788)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8788) ||| (Nat.shiftLeft 1 20376) ||| (Nat.shiftLeft 1 37187)), ((Nat.shiftLeft 1 8788)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6054) ||| (Nat.shiftLeft 1 8788)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11368)), 0], [⟨(some 2), 3977, 15, true, 2074⟩, ⟨(some 5), 20979, 10, true, 5333⟩, ⟨(some 7), 6105, 0, false, 6105⟩, ⟨(some 9), 32859, 6, true, 7654⟩], 0x100000000000002400000000000008a10000000000000000000000040000000⟩, 0⟩,
  ⟨⟨1186, 0, []⟩, ⟨1186, #v[((Nat.shiftLeft 1 4630) ||| (Nat.shiftLeft 1 32100) ||| (Nat.shiftLeft 1 37420)), 0, 0, ((Nat.shiftLeft 1 460) ||| (Nat.shiftLeft 1 32100)), 0, (decodePositions 4 0x12a801f590090b001cc), 0, ((Nat.shiftLeft 1 460) ||| (Nat.shiftLeft 1 32100)), ((Nat.shiftLeft 1 32100)), 0, ((Nat.shiftLeft 1 32100)), 0, 0, ((Nat.shiftLeft 1 32100)), ((Nat.shiftLeft 1 4630) ||| (Nat.shiftLeft 1 21191) ||| (Nat.shiftLeft 1 32100)), 0, (decodePositions 5 0x922c0fac8194141f8b81216), 0, 0, (decodePositions 5 0x922c0fac80fc5c090b001cc), (decodePositions 4 0xa96014b1c1f8b81216), 0, (decodePositions 5 0x7d640b9e014b1c090b0072e), 0], [⟨(some 3), 4748, 0, true, 2372⟩, ⟨(some 6), 26380, 4, true, 1497⟩, ⟨(some 8), 858, 5, false, 730⟩], 0xa00000905200000021000084100000000800002004200010800042000000210⟩, 0⟩,
  ⟨⟨1187, 0, []⟩, ⟨1187, #v[0, 0, 0, ((Nat.shiftLeft 1 26794)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8214)), 0, 0, 0, 0, 0, 0], [⟨(some 8), 859, 0, false, 859⟩, ⟨(some 9), 32861, 6, true, 6214⟩], 0x10000000000000000000000000000000000000080000000000⟩, 0⟩,
  ⟨⟨1188, 0, []⟩, ⟨1188, #v[0, ((Nat.shiftLeft 1 12177) ||| (Nat.shiftLeft 1 15134) ||| (Nat.shiftLeft 1 15970)), ((Nat.shiftLeft 1 5575) ||| (Nat.shiftLeft 1 12177)), ((Nat.shiftLeft 1 39647)), 0, 0, ((Nat.shiftLeft 1 31826)), 0, 0, ((Nat.shiftLeft 1 1076) ||| (Nat.shiftLeft 1 12177) ||| (Nat.shiftLeft 1 27289)), ((Nat.shiftLeft 1 37675)), ((Nat.shiftLeft 1 15970)), 0, ((Nat.shiftLeft 1 9538)), 0, 0, 0, ((Nat.shiftLeft 1 15970) ||| (Nat.shiftLeft 1 27289)), ((Nat.shiftLeft 1 1076) ||| (Nat.shiftLeft 1 34068)), 0, ((Nat.shiftLeft 1 26599)), ((Nat.shiftLeft 1 14902)), ((Nat.shiftLeft 1 37675)), ((Nat.shiftLeft 1 917) ||| (Nat.shiftLeft 1 15970) ||| (Nat.shiftLeft 1 27289))], [⟨(some 1), 15588, 11, false, 1228⟩, ⟨(some 2), 3981, 10, true, 2074⟩, ⟨(some 3), 4739, 10, true, 2025⟩, ⟨(some 4), 1880, 10, false, 1142⟩, ⟨(some 5), 20990, 15, true, 5333⟩, ⟨(some 6), 26390, 15, false, 5391⟩, ⟨(some 7), 6108, 3, false, 1990⟩], 0x2880204002000020006000000000800000080200e000000200000000100500a000⟩, 0⟩,
  ⟨⟨1189, 0, []⟩, ⟨1189, #v[((Nat.shiftLeft 1 7887) ||| (Nat.shiftLeft 1 24607)), 0, 0, 0, ((Nat.shiftLeft 1 19654)), ((Nat.shiftLeft 1 17209) ||| (Nat.shiftLeft 1 24607)), 0, 0, 0, ((Nat.shiftLeft 1 27808)), 0, ((Nat.shiftLeft 1 23741)), ((Nat.shiftLeft 1 17235) ||| (Nat.shiftLeft 1 27808)), 0, 0, ((Nat.shiftLeft 1 7111) ||| (Nat.shiftLeft 1 27808)), 0, 0, ((Nat.shiftLeft 1 27808)), ((Nat.shiftLeft 1 17209) ||| (Nat.shiftLeft 1 24607)), ((Nat.shiftLeft 1 7887) ||| (Nat.shiftLeft 1 17209) ||| (Nat.shiftLeft 1 24607)), ((Nat.shiftLeft 1 7111) ||| (Nat.shiftLeft 1 17235)), 0, 0], [⟨(some 0), 1232, 0, false, 1232⟩, ⟨(some 2), 3980, 0, true, 3380⟩, ⟨(some 4), 1881, 10, false, 1191⟩, ⟨(some 5), 20991, 10, false, 6795⟩, ⟨(some 8), 857, 0, false, 857⟩], 0x1120a404100000000440000002008000010000000001010400000000000a⟩, 0⟩,
  ⟨⟨1190, 0, []⟩, ⟨1190, #v[0, 0, 0, ((Nat.shiftLeft 1 6960)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36702)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4735, 10, true, 3476⟩], 0x8000000000000000000000000002000000000⟩, 0⟩,
  ⟨⟨1191, 0, []⟩, ⟨1191, #v[((Nat.shiftLeft 1 897)), ((Nat.shiftLeft 1 4103)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4103)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6290)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10481)), 0], [⟨(some 8), 854, 0, false, 854⟩, ⟨(some 9), 32869, 4, false, 6389⟩], 0x800000000000020000000000000000000001000000000000000000000100400⟩, 0⟩,
  ⟨⟨1192, 0, []⟩, ⟨1192, #v[0, (decodePositions 4 0xe42c16b9422868171a), ((Nat.shiftLeft 1 29206) ||| (Nat.shiftLeft 1 29644)), 0, ((Nat.shiftLeft 1 23269)), 0, (decodePositions 4 0xf4ea1c8582b1e0171a), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27322)), 0, 0, ((Nat.shiftLeft 1 16337)), 0, ((Nat.shiftLeft 1 39849)), ((Nat.shiftLeft 1 23269)), 0, 0, 0, 0, ((Nat.shiftLeft 1 17677) ||| (Nat.shiftLeft 1 29206) ||| (Nat.shiftLeft 1 31349))], [⟨(some 0), 1231, 0, false, 1231⟩, ⟨(some 1), 15592, 11, false, 1240⟩, ⟨(some 8), 852, 0, false, 852⟩, ⟨(some 9), 32873, 4, false, 5927⟩], 0xc04000000000010010000000800000002000000000000018180040000001a03000⟩, 0⟩
]

private theorem mhnbReplayRows12_39_checked : mhnbReplayRows12_39.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_39_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_39 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_39_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
