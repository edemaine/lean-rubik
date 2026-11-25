module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_36 : List RawMixedReplayRow := [
  ⟨⟨7633, 0, []⟩,
    ⟨7633, rawLanesWithFallback 7633 0 #v[((Nat.shiftLeft 1 23607) ||| (Nat.shiftLeft 1 37287)), ((Nat.shiftLeft 1 32811) ||| (Nat.shiftLeft 1 33824)), 0, ((Nat.shiftLeft 1 2813) ||| (Nat.shiftLeft 1 23553) ||| (Nat.shiftLeft 1 23607)), 0, ((Nat.shiftLeft 1 13538) ||| (Nat.shiftLeft 1 22913) ||| (Nat.shiftLeft 1 23363)), 0, 0, ((Nat.shiftLeft 1 23430) ||| (Nat.shiftLeft 1 30019)), 0, 0, 0, ((Nat.shiftLeft 1 20724) ||| (Nat.shiftLeft 1 33824)), 0, ((Nat.shiftLeft 1 22732) ||| (Nat.shiftLeft 1 22863)), 0, 0, ((Nat.shiftLeft 1 15569)), 0, 0, ((Nat.shiftLeft 1 4304) ||| (Nat.shiftLeft 1 39974)), 0, 0, ((Nat.shiftLeft 1 23746))], [⟨(some 0), 9909, 6, false, 6183⟩, ⟨(some 1), 12687, 12, false, 7649⟩, ⟨(some 2), 7659, 0, false, 7659⟩, ⟨(some 4), 7608, 9, false, 343⟩, ⟨(some 5), 3313, 10, false, 343⟩, ⟨(some 7), 28399, 6, false, 7659⟩, ⟨(some 8), 37653, 13, false, 7649⟩, ⟨(some 9), 6183, 0, false, 6183⟩], 0x80000006000000000400000101000100000000002400000030100004c00104024⟩,
    0⟩,
  ⟨⟨7647, 0, []⟩,
    ⟨7647, rawLanesWithFallback 7647 0 #v[(decodePositions 7 0x239d0434c085470f77a1c1fc383b82cc3), ((Nat.shiftLeft 1 36576)), ((Nat.shiftLeft 1 13065)), 0, 0, ((Nat.shiftLeft 1 10967)), ((Nat.shiftLeft 1 22790) ||| (Nat.shiftLeft 1 31639) ||| (Nat.shiftLeft 1 36576)), 0, 0, 0, 0, (decodePositions 6 0x4770086f80fcc01e3b43498008cc), 0, 0, 0, ((Nat.shiftLeft 1 36576)), ((Nat.shiftLeft 1 28778)), (decodePositions 4 0x10c001ebf03c7685328), ((Nat.shiftLeft 1 13065) ||| (Nat.shiftLeft 1 26208) ||| (Nat.shiftLeft 1 30957)), 0, (decodePositions 4 0x11cfe1e8c43b938302c), (decodePositions 4 0x1181a1ebf033300358a), 0, ((Nat.shiftLeft 1 13065) ||| (Nat.shiftLeft 1 13706))], [⟨(some 0), 9899, 7, false, 7007⟩, ⟨(some 1), 12681, 4, false, 7007⟩, ⟨(some 2), 7663, 6, true, 7659⟩, ⟨(some 3), 7574, 6, true, 471⟩, ⟨(some 4), 7630, 5, true, 1355⟩, ⟨(some 6), 20485, 2, true, 471⟩, ⟨(some 8), 37643, 8, false, 7647⟩, ⟨(some 9), 6177, 0, false, 6177⟩], 0x4200000e210000a090b4004000000000050c000000000018800400000080010016⟩,
    0⟩,
  ⟨⟨7649, 0, []⟩,
    ⟨7649, rawLanesWithFallback 7649 0 #v[((Nat.shiftLeft 1 22836)), 0, ((Nat.shiftLeft 1 32775)), 0, ((Nat.shiftLeft 1 30135) ||| (Nat.shiftLeft 1 40024)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30110)), 0, ((Nat.shiftLeft 1 30080)), (decodePositions 5 0x9a580c3e0167d41c0301807), 0, 0, 0, 0, ((Nat.shiftLeft 1 14342)), ((Nat.shiftLeft 1 23076) ||| (Nat.shiftLeft 1 40024)), 0, 0, ((Nat.shiftLeft 1 21406)), 0, ((Nat.shiftLeft 1 2585))], [⟨(some 0), 9894, 14, false, 5516⟩, ⟨(some 1), 12683, 4, false, 6879⟩, ⟨(some 2), 7666, 14, true, 1353⟩, ⟨(some 3), 7573, 15, true, 3389⟩, ⟨(some 5), 3329, 0, true, 1245⟩, ⟨(some 8), 37638, 12, false, 7633⟩, ⟨(some 9), 6179, 0, false, 6179⟩], 0x80000080000008220000000000000606800000010000000000060000080000400⟩,
    0⟩,
  ⟨⟨7652, 0, []⟩,
    ⟨7652, rawLanesWithFallback 7652 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36242)), 0, 0, ((Nat.shiftLeft 1 20417)), 0, 0, 0, ((Nat.shiftLeft 1 27843)), 0, 0, 0, ((Nat.shiftLeft 1 27915)), 0, 0, ((Nat.shiftLeft 1 22684) ||| (Nat.shiftLeft 1 28237)), 0], [⟨(some 0), 9888, 4, false, 3020⟩, ⟨(some 2), 7674, 5, true, 3509⟩, ⟨(some 3), 7569, 15, true, 3407⟩], 0x20000000200000000000400000000004000000080000000000000000000000⟩,
    0⟩,
  ⟨⟨7653, 0, []⟩,
    ⟨7653, rawLanesWithFallback 7653 0 #v[0, ((Nat.shiftLeft 1 22168)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21271)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9889, 4, true, 932⟩, ⟨(some 9), 6186, 5, true, 767⟩], 0x2000000000000000000000001000⟩,
    0⟩,
  ⟨⟨7654, 0, []⟩,
    ⟨7654, rawLanesWithFallback 7654 0 #v[0, 0, 0, ((Nat.shiftLeft 1 5176)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 3334, 0, true, 1402⟩], 0x8000000000⟩,
    0⟩,
  ⟨⟨7659, 0, []⟩,
    ⟨7659, rawLanesWithFallback 7659 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 20720)), 0, ((Nat.shiftLeft 1 25789) ||| (Nat.shiftLeft 1 30526)), ((Nat.shiftLeft 1 21592)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31197)), 0, ((Nat.shiftLeft 1 30526)), 0, 0, 0, 0, 0, 0], [⟨(some 4), 7633, 0, false, 7633⟩, ⟨(some 6), 20505, 11, true, 2121⟩, ⟨(some 8), 37604, 13, false, 6932⟩, ⟨(some 9), 6229, 0, false, 6229⟩], 0x1000008000000000000000000000040a000040000000000000⟩,
    0⟩,
  ⟨⟨7729, 0, []⟩,
    ⟨7729, rawLanesWithFallback 7729 0 #v[((Nat.shiftLeft 1 9633) ||| (Nat.shiftLeft 1 17185) ||| (Nat.shiftLeft 1 22953)), 0, 0, ((Nat.shiftLeft 1 17980) ||| (Nat.shiftLeft 1 22226) ||| (Nat.shiftLeft 1 22314)), ((Nat.shiftLeft 1 31656)), (decodePositions 4 0x11a82232f43006809ce), ((Nat.shiftLeft 1 34508)), 0, 0, 0, ((Nat.shiftLeft 1 20777) ||| (Nat.shiftLeft 1 22205) ||| (Nat.shiftLeft 1 22959)), 0, ((Nat.shiftLeft 1 31656)), ((Nat.shiftLeft 1 2510)), (decodePositions 13 0x9bb0124981a0102cfa059b20b35e166ac2cce059980a27a144a40b12809ce), 0, 0, 0, 0, (decodePositions 5 0x7d740d49214fc0231e00154), ((Nat.shiftLeft 1 31214) ||| (Nat.shiftLeft 1 34154) ||| (Nat.shiftLeft 1 35630)), ((Nat.shiftLeft 1 20441) ||| (Nat.shiftLeft 1 22232)), 0, ((Nat.shiftLeft 1 11512))], [⟨(some 0), 9813, 10, true, 7169⟩, ⟨(some 1), 12777, 14, true, 7169⟩, ⟨(some 3), 7370, 6, false, 1039⟩, ⟨(some 6), 20671, 2, false, 1039⟩, ⟨(some 7), 28591, 14, true, 7659⟩, ⟨(some 8), 37939, 1, true, 2638⟩, ⟨(some 9), 5821, 0, false, 5821⟩], 0x2000000100640c0000000000181802080000810000000000130301040400000404⟩,
    0⟩,
  ⟨⟨7737, 0, []⟩,
    ⟨7737, rawLanesWithFallback 7737 0 #v[((Nat.shiftLeft 1 20348)), 0, ((Nat.shiftLeft 1 29510)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22984)), 0, 0, 0, 0, 0], [⟨(some 1), 12783, 6, false, 5967⟩, ⟨(some 6), 20667, 11, true, 1117⟩, ⟨(some 9), 5815, 9, false, 5189⟩], 0x100000000000000000000000000000000000000000100000080⟩,
    0⟩,
  ⟨⟨7751, 0, []⟩,
    ⟨7751, rawLanesWithFallback 7751 0 #v[0, (decodePositions 4 0xb36015c6c28c984256), 0, ((Nat.shiftLeft 1 28641)), ((Nat.shiftLeft 1 22515)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10947)), 0, 0, ((Nat.shiftLeft 1 22299)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1959) ||| (Nat.shiftLeft 1 22960)), ((Nat.shiftLeft 1 22515) ||| (Nat.shiftLeft 1 22960)), 0, 0, ((Nat.shiftLeft 1 22515)), 0, ((Nat.shiftLeft 1 22299))], [⟨(some 0), 9796, 8, false, 2840⟩, ⟨(some 1), 12786, 7, false, 5828⟩, ⟨(some 5), 3431, 0, true, 2121⟩, ⟨(some 7), 28603, 11, false, 7659⟩, ⟨(some 9), 5828, 0, false, 5828⟩], 0x4002000000010100300000000000002000000800000000000040008000083000⟩,
    0⟩,
  ⟨⟨7756, 0, []⟩,
    ⟨7756, rawLanesWithFallback 7756 0 #v[0, 0, 0, ((Nat.shiftLeft 1 20392) ||| (Nat.shiftLeft 1 29733)), 0, ((Nat.shiftLeft 1 20848)), 0, ((Nat.shiftLeft 1 33871)), ((Nat.shiftLeft 1 33871)), 0, ((Nat.shiftLeft 1 20848)), 0, 0, 0, ((Nat.shiftLeft 1 22524)), 0, ((Nat.shiftLeft 1 33871)), 0, 0, ((Nat.shiftLeft 1 20848)), ((Nat.shiftLeft 1 21117)), 0, ((Nat.shiftLeft 1 22514)), 0], [⟨(some 0), 9791, 9, false, 7427⟩, ⟨(some 2), 7875, 10, true, 7397⟩, ⟨(some 3), 7420, 5, false, 1951⟩, ⟨(some 4), 7203, 13, false, 202⟩, ⟨(some 6), 20722, 2, false, 1951⟩, ⟨(some 9), 5800, 0, false, 5800⟩], 0x200000020100000000800002000000000080000100100000400080000000000⟩,
    0⟩,
  ⟨⟨7783, 0, []⟩,
    ⟨7783, rawLanesWithFallback 7783 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26392)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6617)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26392)), 0, 0, 0, 0], [⟨(some 2), 7807, 15, true, 2743⟩, ⟨(some 7), 28657, 8, true, 2743⟩], 0x2000000000000000000000000020000000000008000000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_36_checked : apcqiReplayRows9_36.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_36_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_36 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_36_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
