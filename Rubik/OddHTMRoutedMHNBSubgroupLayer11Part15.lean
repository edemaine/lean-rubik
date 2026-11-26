module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_15 : List RawMixedReplayRow := [
  ⟨⟨1005, 0, []⟩, ⟨1005, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26566)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39366)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1695, 10, true, 1144⟩, ⟨(some 5), 21285, 4, true, 9657⟩], 0x8000000000000000000000002000000000000000⟩, 0⟩,
  ⟨⟨1010, 0, []⟩, ⟨1010, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34531)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34531)), 0], [⟨(some 2), 3904, 10, true, 867⟩, ⟨(some 7), 5792, 9, true, 867⟩], 0x400000000000000000000002000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1011, 0, []⟩, ⟨1011, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14211)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12081)), 0, 0, 0], [⟨(some 0), 1411, 0, false, 1411⟩, ⟨(some 3), 4627, 10, true, 956⟩], 0x100000000000000000000002000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1017, 0, []⟩, ⟨1017, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4929)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4929)), 0, 0, 0, ((Nat.shiftLeft 1 4929)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1750, 14, false, 981⟩, ⟨(some 5), 21297, 9, true, 6237⟩], 0x4000000000080000000000001000000000000000000⟩, 0⟩,
  ⟨⟨1033, 0, []⟩, ⟨1033, #v[0, 0, ((Nat.shiftLeft 1 515)), 0, 0, 0, ((Nat.shiftLeft 1 35226)), ((Nat.shiftLeft 1 38605)), 0, 0, ((Nat.shiftLeft 1 34358)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38605)), 0], [⟨(some 2), 3949, 10, true, 1363⟩, ⟨(some 4), 1704, 9, true, 62⟩, ⟨(some 5), 21313, 10, true, 5359⟩, ⟨(some 8), 1053, 10, true, 1049⟩], 0x100000000000000000000000000000000020000000401000000000080000000⟩, 0⟩,
  ⟨⟨1034, 0, []⟩, ⟨1034, #v[0, 0, ((Nat.shiftLeft 1 12600)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24545)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3950, 10, true, 1111⟩, ⟨(some 7), 5840, 6, true, 1312⟩], 0x4000000000000000000000000000040000000⟩, 0⟩,
  ⟨⟨1038, 0, []⟩, ⟨1038, #v[0, 0, ((Nat.shiftLeft 1 32179)), 0, 0, ((Nat.shiftLeft 1 33428)), ((Nat.shiftLeft 1 26103)), 0, ((Nat.shiftLeft 1 27151)), 0, ((Nat.shiftLeft 1 27151)), 0, ((Nat.shiftLeft 1 32179)), 0, ((Nat.shiftLeft 1 27151)), 0, 0, 0, 0, ((Nat.shiftLeft 1 27151) ||| (Nat.shiftLeft 1 39492)), ((Nat.shiftLeft 1 27151)), 0, 0, 0], [⟨(some 0), 1385, 0, false, 1385⟩, ⟨(some 4), 1711, 10, true, 1304⟩, ⟨(some 5), 21318, 6, true, 2595⟩, ⟨(some 7), 5832, 3, true, 82⟩, ⟨(some 9), 32478, 13, false, 1033⟩], 0x402400000000000010000400000080000200000080100000100000000⟩, 0⟩,
  ⟨⟨1043, 0, []⟩, ⟨1043, #v[(decodePositions 7 0x2632c3ca686e3d0db58195c420e101140), (decodePositions 5 0x9a5910182197f41f6d01ce1), (decodePositions 6 0x4d2c899480de921acd4051680418), ((Nat.shiftLeft 1 4629)), ((Nat.shiftLeft 1 17545) ||| (Nat.shiftLeft 1 27676)), ((Nat.shiftLeft 1 2166) ||| (Nat.shiftLeft 1 4629) ||| (Nat.shiftLeft 1 7337)), ((Nat.shiftLeft 1 27445) ||| (Nat.shiftLeft 1 27676) ||| (Nat.shiftLeft 1 39240)), ((Nat.shiftLeft 1 4629) ||| (Nat.shiftLeft 1 10334) ||| (Nat.shiftLeft 1 34614)), (decodePositions 6 0x439b03ed604f40095200bcd81215), ((Nat.shiftLeft 1 19389) ||| (Nat.shiftLeft 1 27676) ||| (Nat.shiftLeft 1 39240)), ((Nat.shiftLeft 1 4629)), (decodePositions 5 0x80cf0f4521b07035d100809), ((Nat.shiftLeft 1 7365) ||| (Nat.shiftLeft 1 28505) ||| (Nat.shiftLeft 1 39513)), (decodePositions 5 0x8866101361e534382006e3d), ((Nat.shiftLeft 1 4629)), (decodePositions 5 0x9a59132902541c3652862b9), (decodePositions 9 0x883d04f4009d5812a401ca902f36059b8090a80885), (decodePositions 4 0x132901b070359a82fe5), (decodePositions 5 0x89ff113182030437ac81ce1), ((Nat.shiftLeft 1 4629)), (decodePositions 4 0x111d822198275c0174a), ((Nat.shiftLeft 1 4856) ||| (Nat.shiftLeft 1 39513)), (decodePositions 7 0x223b043f886ca00cae213ae0193a8174a), ((Nat.shiftLeft 1 7393) ||| (Nat.shiftLeft 1 26109) ||| (Nat.shiftLeft 1 39183))], [⟨(some 0), 1383, 0, false, 1383⟩, ⟨(some 1), 15443, 11, false, 1383⟩, ⟨(some 4), 1712, 9, true, 902⟩, ⟨(some 5), 21323, 4, true, 6419⟩, ⟨(some 8), 1047, 10, true, 1043⟩, ⟨(some 9), 32483, 7, true, 1043⟩], 0x405819012060818190364640808301206c0c1010262684881b1000404081b01606⟩, 0⟩
]

private theorem mhnbReplayRows11_15_checked : mhnbReplayRows11_15.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_15_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_15 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_15_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
