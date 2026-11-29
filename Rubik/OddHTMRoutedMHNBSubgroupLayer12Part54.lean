module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_54 : List RawMixedReplayRow := [
  ⟨⟨1451, 0, []⟩, ⟨1451, #v[((Nat.shiftLeft 1 38651)), 0, 0, ((Nat.shiftLeft 1 17797) ||| (Nat.shiftLeft 1 30399)), 0, 0, 0, ((Nat.shiftLeft 1 17797)), 0, 0, ((Nat.shiftLeft 1 38651)), 0, 0, ((Nat.shiftLeft 1 17797)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30399)), ((Nat.shiftLeft 1 17797) ||| (Nat.shiftLeft 1 23623)), 0, ((Nat.shiftLeft 1 38651)), 0], [⟨(some 3), 4283, 10, true, 1839⟩, ⟨(some 4), 4544, 10, true, 2101⟩, ⟨(some 6), 26675, 13, true, 1955⟩], 0x40000100400000000000000008000000200000000200000000014000000010⟩, 0⟩,
  ⟨⟨1452, 0, []⟩, ⟨1452, #v[((Nat.shiftLeft 1 30) ||| (Nat.shiftLeft 1 12101) ||| (Nat.shiftLeft 1 28229)), (decodePositions 12 0x111be1c7443692066b60c2ac108ec13b281f7003eda05a3c0ad101486), ((Nat.shiftLeft 1 5538) ||| (Nat.shiftLeft 1 24918) ||| (Nat.shiftLeft 1 29137)), (decodePositions 10 0x39a0072050e3c01859017a282519045e60864c0a408006f), (decodePositions 8 0xe3a21b490335b0615604eca07dc00a43010ed), ((Nat.shiftLeft 1 111) ||| (Nat.shiftLeft 1 3911) ||| (Nat.shiftLeft 1 8595)), (decodePositions 9 0x98150e3a21b490335b0615604eca088f40b47815a2), (decodePositions 14 0x3902871e00d7761a5c030b205757045e6089240a5c81481028ec051b4098080743), (decodePositions 5 0x5c5c05e8a094640a4080f47), (decodePositions 17 0x9cc2138c824fd84975088df0e3a21c0903716869750cd6c186d830ab0610f06a4a056880a3e80e1d), (decodePositions 11 0x1d52038e4069700c3ac094640a5c81481028ec05154098081166), (decodePositions 8 0x111be1c744384e86e2d0c2ac0e2a01a9280e1d), (decodePositions 8 0xe3a21b490335b061560541a09d94111e8168f), (decodePositions 14 0x4221875480e6761c81434b8061d604a32072a40a5c81481028ec0515409808006f), (decodePositions 5 0x71e00d776185902e2e02193), (decodePositions 5 0x71d10d2ea185580a3e80e1d), (decodePositions 13 0x72050e3c01c72035dd869700c2c8171701179814b902902051d80a3680db1), (decodePositions 12 0x1398424fd838e8866b60c36c18558308782ffe042d6066940ad100e1d), (decodePositions 14 0x49fb07da50e3a21b8b430db061560af640c64417ff02d3805736094780a3e81478), (decodePositions 11 0x1d5203902871c80dc521a5c030eb0251903952052e40a4081455), (decodePositions 15 0x1cd0038e406d2d0d6521a5c02ca984a8604326072a40a5c81481028da051540a1800f47), (decodePositions 14 0x4e6109c641321824fd838e886e2d0da4819ad830db0615604eda09d940ad100e1d), (decodePositions 13 0x84430ea901a5c030eb0614604a32072a40a5c81481028ec0515409eb01301), (decodePositions 17 0x9cc2138c82643049fb071d10e0481b490335b061d40c36c1855830878352504eca056880a4a80e1d)], [⟨(some 1), 16692, 3, false, 1449⟩, ⟨(some 2), 1291, 0, false, 1291⟩, ⟨(some 3), 4284, 0, true, 2076⟩, ⟨(some 4), 4555, 10, false, 1291⟩, ⟨(some 5), 21638, 9, false, 1291⟩, ⟨(some 6), 26676, 6, true, 2076⟩, ⟨(some 7), 6542, 6, false, 1291⟩, ⟨(some 8), 2992, 7, false, 1449⟩, ⟨(some 9), 31932, 6, false, 1449⟩], 0xaf1c22ac728cf05a1ac324251033d41288519633c700c985a118028c880a2a4248⟩, 0⟩,
  ⟨⟨1465, 0, []⟩, ⟨1465, #v[0, 0, ((Nat.shiftLeft 1 4429)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27712)), 0, 0, 0, 0, 0, 0], [⟨(some 4), 4482, 12, false, 1362⟩, ⟨(some 5), 21649, 13, true, 2022⟩], 0x1000000000000000000000000000000000000000010000000⟩, 0⟩,
  ⟨⟨1469, 0, []⟩, ⟨1469, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1339)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1339)), 0], [⟨(some 4), 4484, 10, false, 2707⟩, ⟨(some 5), 21653, 13, true, 1954⟩], 0x100000000000000000000000000000000000000000400000000000000000000⟩, 0⟩,
  ⟨⟨1471, 0, []⟩, ⟨1471, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35834)), 0], [⟨(some 3), 4233, 0, true, 3479⟩], 0x40000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1473, 0, []⟩, ⟨1473, #v[0, 0, ((Nat.shiftLeft 1 11074)), 0, ((Nat.shiftLeft 1 11074)), 0, ((Nat.shiftLeft 1 16626)), 0, 0, ((Nat.shiftLeft 1 30890)), 0, ((Nat.shiftLeft 1 11074) ||| (Nat.shiftLeft 1 15848)), 0, 0, 0, ((Nat.shiftLeft 1 6445) ||| (Nat.shiftLeft 1 11074)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4785)), 0, 0], [⟨(some 0), 1548, 12, true, 852⟩, ⟨(some 1), 16713, 9, true, 5927⟩, ⟨(some 8), 2906, 9, true, 1224⟩, ⟨(some 9), 31953, 13, true, 7151⟩], 0x10000000000000040400000000408002000000008000020000080000000⟩, 0⟩,
  ⟨⟨1476, 0, []⟩, ⟨1476, #v[((Nat.shiftLeft 1 18771) ||| (Nat.shiftLeft 1 21340)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5000) ||| (Nat.shiftLeft 1 18771)), 0, 0, ((Nat.shiftLeft 1 5649)), 0, 0, ((Nat.shiftLeft 1 18771)), 0, 0, ((Nat.shiftLeft 1 5649) ||| (Nat.shiftLeft 1 18771)), 0, 0, ((Nat.shiftLeft 1 5649)), 0, 0, ((Nat.shiftLeft 1 18771)), 0], [⟨(some 1), 16716, 9, true, 1487⟩, ⟨(some 8), 2919, 7, true, 1487⟩, ⟨(some 9), 31956, 6, true, 1487⟩], 0x1000000000080000040400000002000000010000004080000000000000000400⟩, 0⟩,
  ⟨⟨1480, 0, []⟩, ⟨1480, #v[((Nat.shiftLeft 1 11736)), 0, 0, (decodePositions 4 0x1300812fe00f6680bfa), 0, ((Nat.shiftLeft 1 22346) ||| (Nat.shiftLeft 1 38916) ||| (Nat.shiftLeft 1 39719)), 0, ((Nat.shiftLeft 1 38916)), ((Nat.shiftLeft 1 3066) ||| (Nat.shiftLeft 1 19448)), 0, ((Nat.shiftLeft 1 33127) ||| (Nat.shiftLeft 1 39719)), 0, 0, ((Nat.shiftLeft 1 3066) ||| (Nat.shiftLeft 1 38916) ||| (Nat.shiftLeft 1 39719)), ((Nat.shiftLeft 1 3066) ||| (Nat.shiftLeft 1 22346) ||| (Nat.shiftLeft 1 38916)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39719)), 0, ((Nat.shiftLeft 1 11736)), 0], [⟨(some 2), 1246, 0, false, 1246⟩, ⟨(some 3), 4228, 0, true, 3988⟩, ⟨(some 4), 4467, 10, false, 1246⟩, ⟨(some 5), 21664, 7, false, 861⟩, ⟨(some 6), 26656, 7, true, 1816⟩, ⟨(some 7), 6497, 13, false, 861⟩], 0x40000080000000000000003401800000004000030020000480001a000000008⟩, 0⟩
]

private theorem mhnbReplayRows12_54_checked : mhnbReplayRows12_54.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_54_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_54 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_54_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
