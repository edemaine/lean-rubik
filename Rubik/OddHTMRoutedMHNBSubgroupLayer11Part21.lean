module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_21 : List RawMixedReplayRow := [
  ⟨⟨1269, 0, []⟩, ⟨1269, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17507)), ((Nat.shiftLeft 1 17507)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4256, 10, true, 2072⟩, ⟨(some 7), 6282, 3, false, 1270⟩], 0x100010000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1281, 0, []⟩, ⟨1281, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 40249))], [⟨(some 8), 1314, 0, false, 1314⟩], 0x400000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1282, 0, []⟩, ⟨1282, #v[((Nat.shiftLeft 1 38285)), 0, ((Nat.shiftLeft 1 9242) ||| (Nat.shiftLeft 1 39046)), ((Nat.shiftLeft 1 14961)), ((Nat.shiftLeft 1 3050) ||| (Nat.shiftLeft 1 39046)), ((Nat.shiftLeft 1 14961) ||| (Nat.shiftLeft 1 31845) ||| (Nat.shiftLeft 1 39425)), 0, ((Nat.shiftLeft 1 14961) ||| (Nat.shiftLeft 1 31845)), 0, 0, ((Nat.shiftLeft 1 14961) ||| (Nat.shiftLeft 1 29287) ||| (Nat.shiftLeft 1 31845)), (decodePositions 5 0x726f0d9561902825ca81bd3), 0, 0, 0, ((Nat.shiftLeft 1 19349) ||| (Nat.shiftLeft 1 29158)), 0, ((Nat.shiftLeft 1 23707) ||| (Nat.shiftLeft 1 29158)), 0, 0, ((Nat.shiftLeft 1 14961)), 0, 0, 0], [⟨(some 0), 1142, 0, false, 1142⟩, ⟨(some 1), 15682, 11, false, 950⟩, ⟨(some 4), 1449, 0, false, 1449⟩, ⟨(some 5), 21400, 7, false, 7408⟩, ⟨(some 9), 32915, 8, false, 7173⟩], 0x400000002200008400000000844180000000c00003042008008000020⟩, 0⟩,
  ⟨⟨1287, 0, []⟩, ⟨1287, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16029)), 0, 0], [⟨(some 2), 4294, 10, false, 1408⟩], 0x40000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1291, 0, []⟩, ⟨1291, #v[0, (decodePositions 24 0x10dc81f6183ccb06ddf0ce30190e42db60585d0a4b0116b422be8367705f300b938171e8272604b8009194105d81d4702b9204ab806ee80b58), (decodePositions 5 0x67d80a97e112541b3b82cc6), (decodePositions 6 0x3e0a84bdc06f960c4ec01b680241), (decodePositions 4 0xaefc0e1fc12e00015d), (decodePositions 4 0x1203823f00215c83f2f), (decodePositions 21 0x7cd00f32c190e429880525808bd4116b422be83a2206cee0be60172702e3d0580a0970011c681d4702be805724095700ddd), (decodePositions 19 0x20bd43e1506b360c61a13890261f8485f08d5610ae4200483fa707e5e0df2c19ce8313b0322e062340ab381507), ((Nat.shiftLeft 1 16175) ||| (Nat.shiftLeft 1 17081)), (decodePositions 12 0xad1e1529c22be8451b085ba0e1fc1b4e83677067320ab280ae480ba3), (decodePositions 10 0x47e00630d08d560fe9c1f978339d05e020a86c11c280241), (decodePositions 10 0x2a5f84e26096b810e381bf38367705c9c0b8f415fe81d47), (decodePositions 10 0x3e68074ad0b21c15df81c3f825c00495805b9005ac0015d), ((Nat.shiftLeft 1 12033) ||| (Nat.shiftLeft 1 13213)), (decodePositions 4 0xf82a11aac190b02c0d), (decodePositions 4 0x92820fcac0ea3810a9), ((Nat.shiftLeft 1 10779) ||| (Nat.shiftLeft 1 10948)), (decodePositions 21 0x9c580dd9019204321c8577e0ad50152fc292c045ad08afa1127821ef8367706b9e0c65817cc02b26052b408ac40ed980ddd), (decodePositions 7 0x24a442b47843df06cee0aff40d970156b), (decodePositions 8 0xc61a168a01f978339d05e020a86c0d9480241), (decodePositions 13 0x8c4e0dbe01b7403186842b907e5e0dac4150d81df90322e062340aa80036d), (decodePositions 21 0x8c6910f3421b903d42079960aefc152fc251a8449e087be10d18207d0367705f300b31815fe82b2604b80065200ae4812ae), (decodePositions 5 0x4c3f073c80ce7417808162d), (decodePositions 11 0x23ef032408568f0a94e115f4216e8387f06cee0ab280ab580ba3)], [⟨(some 0), 1131, 4, true, 299⟩, ⟨(some 1), 15691, 2, true, 299⟩, ⟨(some 3), 4555, 10, false, 1291⟩, ⟨(some 6), 26442, 6, false, 9294⟩, ⟨(some 8), 1312, 0, false, 1312⟩, ⟨(some 9), 32922, 3, false, 1312⟩], 0xd04a1b0321600da0301410c0401842616c0001b4301080d8180a61000d80303000⟩, 0⟩,
  ⟨⟨1292, 0, []⟩, ⟨1292, #v[0, 0, 0, ((Nat.shiftLeft 1 20412)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15163)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1128, 4, false, 46⟩, ⟨(some 1), 15692, 11, false, 956⟩], 0x400000000000000000000000000000000800000000⟩, 0⟩,
  ⟨⟨1303, 0, []⟩, ⟨1303, #v[0, ((Nat.shiftLeft 1 10359)), (decodePositions 4 0x94100efe4163600a3c), ((Nat.shiftLeft 1 4731) ||| (Nat.shiftLeft 1 29279)), (decodePositions 8 0xf154115901d3f02b6b052a008ab0051e009b3), ((Nat.shiftLeft 1 4731)), 0, ((Nat.shiftLeft 1 4731)), (decodePositions 4 0x94620c858124382359), 0, ((Nat.shiftLeft 1 4731)), ((Nat.shiftLeft 1 24190)), 0, ((Nat.shiftLeft 1 9351) ||| (Nat.shiftLeft 1 18993)), ((Nat.shiftLeft 1 1176) ||| (Nat.shiftLeft 1 14930) ||| (Nat.shiftLeft 1 29279)), 0, ((Nat.shiftLeft 1 34598)), 0, (decodePositions 6 0x4ba008cf30e732149800cfe80a43), 0, ((Nat.shiftLeft 1 4731)), 0, (decodePositions 6 0x4a1e0725f074a40dad011ac8127b), (decodePositions 4 0xfb581e2a82967838cd)], [⟨(some 0), 1120, 0, false, 1120⟩, ⟨(some 1), 15703, 11, false, 1303⟩, ⟨(some 2), 4207, 15, false, 1182⟩, ⟨(some 3), 4446, 10, false, 3378⟩, ⟨(some 4), 1519, 13, true, 1495⟩, ⟨(some 5), 21469, 12, true, 2361⟩, ⟨(some 6), 26505, 4, false, 7907⟩, ⟨(some 9), 32985, 15, false, 6401⟩], 0x1880d8000040002600040000001802000080010000440080000203e00c05040000⟩, 0⟩,
  ⟨⟨1309, 0, []⟩, ⟨1309, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30447)), 0, 0, 0, 0, 0], [⟨(some 8), 1292, 0, false, 1292⟩], 0x8000000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_21_checked : mhnbReplayRows11_21.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_21_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_21 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_21_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
