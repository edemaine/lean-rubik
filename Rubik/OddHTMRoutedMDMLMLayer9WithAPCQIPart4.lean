module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_4 : List RawMixedReplayRow := [
  ⟨⟨471, 0, []⟩,
    ⟨471, rawLanesWithFallback 471 0 #v[((Nat.shiftLeft 1 4995) ||| (Nat.shiftLeft 1 15604) ||| (Nat.shiftLeft 1 35764)), ((Nat.shiftLeft 1 12099) ||| (Nat.shiftLeft 1 31539)), 0, ((Nat.shiftLeft 1 12951)), 0, 0, 0, ((Nat.shiftLeft 1 585) ||| (Nat.shiftLeft 1 1299) ||| (Nat.shiftLeft 1 35764)), ((Nat.shiftLeft 1 21093)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 515, 11, false, 471⟩, ⟨(some 1), 16311, 15, false, 6117⟩, ⟨(some 3), 414, 9, false, 150⟩, ⟨(some 4), 439, 0, true, 343⟩, ⟨(some 6), 27831, 12, false, 7911⟩, ⟨(some 9), 30709, 11, true, 3507⟩], 0x201040000000080000003030⟩,
    0⟩,
  ⟨⟨476, 0, []⟩,
    ⟨476, rawLanesWithFallback 476 0 #v[0, ((Nat.shiftLeft 1 3697) ||| (Nat.shiftLeft 1 26016) ||| (Nat.shiftLeft 1 35813)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30699)), 0, 0, ((Nat.shiftLeft 1 3461)), ((Nat.shiftLeft 1 26501)), ((Nat.shiftLeft 1 23753)), 0, 0, 0, ((Nat.shiftLeft 1 12093) ||| (Nat.shiftLeft 1 23753)), 0, 0], [⟨(some 0), 504, 12, false, 25⟩, ⟨(some 3), 421, 11, false, 149⟩, ⟨(some 6), 27836, 15, false, 6422⟩, ⟨(some 7), 8277, 14, false, 6239⟩, ⟨(some 8), 4545, 0, true, 2015⟩], 0x1400000000000801020000000100000000000000000000000000000009000⟩,
    0⟩,
  ⟨⟨583, 0, []⟩,
    ⟨583, rawLanesWithFallback 583 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 629)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 629)), 0, 0, 0], [⟨(some 8), 4919, 0, true, 2073⟩], 0x2000000000000000000000000000000002000000000000000000000000⟩,
    0⟩,
  ⟨⟨672, 0, []⟩,
    ⟨672, rawLanesWithFallback 672 0 #v[((Nat.shiftLeft 1 20426)), 0, ((Nat.shiftLeft 1 25423)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25423)), ((Nat.shiftLeft 1 15)), 0, 0, ((Nat.shiftLeft 1 3871)), 0, 0, ((Nat.shiftLeft 1 3871) ||| (Nat.shiftLeft 1 27652)), 0, ((Nat.shiftLeft 1 2154) ||| (Nat.shiftLeft 1 3798)), 0, 0, 0], [⟨(some 0), 308, 0, false, 308⟩, ⟨(some 1), 16512, 3, false, 308⟩, ⟨(some 6), 28032, 0, false, 28032⟩, ⟨(some 8), 4994, 4, false, 308⟩, ⟨(some 9), 30930, 2, false, 308⟩], 0x840010080000080000000200800000000000000000000000100000400⟩,
    0⟩,
  ⟨⟨727, 0, []⟩,
    ⟨727, rawLanesWithFallback 727 0 #v[0, 0, ((Nat.shiftLeft 1 1313) ||| (Nat.shiftLeft 1 19518)), ((Nat.shiftLeft 1 1064) ||| (Nat.shiftLeft 1 29332) ||| (Nat.shiftLeft 1 33292)), ((Nat.shiftLeft 1 17143) ||| (Nat.shiftLeft 1 19518) ||| (Nat.shiftLeft 1 39481)), 0, ((Nat.shiftLeft 1 38144)), 0, ((Nat.shiftLeft 1 15469) ||| (Nat.shiftLeft 1 29212) ||| (Nat.shiftLeft 1 36487)), (decodePositions 14 0x48cc087d80fd0a1ed64310204c39086a00e88415008132600a9201484027200497), ((Nat.shiftLeft 1 15752)), (decodePositions 4 0x1233021f603102004e4), (decodePositions 6 0x4d1c895000e9ec130f8217b81aad), ((Nat.shiftLeft 1 37276)), ((Nat.shiftLeft 1 5384) ||| (Nat.shiftLeft 1 18832)), ((Nat.shiftLeft 1 1252) ||| (Nat.shiftLeft 1 25092) ||| (Nat.shiftLeft 1 37272)), 0, ((Nat.shiftLeft 1 1252) ||| (Nat.shiftLeft 1 33694)), ((Nat.shiftLeft 1 6829) ||| (Nat.shiftLeft 1 19513) ||| (Nat.shiftLeft 1 19518)), ((Nat.shiftLeft 1 1064)), 0, ((Nat.shiftLeft 1 37692)), ((Nat.shiftLeft 1 29212) ||| (Nat.shiftLeft 1 36487)), (decodePositions 11 0x2466043ec07b590987210d401d1082a010264c01484027200497)], [⟨(some 0), 736, 0, false, 736⟩, ⟨(some 1), 15127, 11, false, 727⟩, ⟨(some 2), 4158, 0, true, 918⟩, ⟨(some 3), 4999, 0, true, 1303⟩, ⟨(some 6), 26167, 1, true, 1303⟩, ⟨(some 8), 1375, 0, false, 1375⟩, ⟨(some 9), 32647, 1, false, 1375⟩], 0x5212020000080083300000c0801840296c088034861000080000090c0403000000⟩,
    0⟩,
  ⟨⟨731, 0, []⟩,
    ⟨731, rawLanesWithFallback 731 0 #v[0, ((Nat.shiftLeft 1 4971) ||| (Nat.shiftLeft 1 35170)), 0, 0, ((Nat.shiftLeft 1 4183) ||| (Nat.shiftLeft 1 15411)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16236) ||| (Nat.shiftLeft 1 17572) ||| (Nat.shiftLeft 1 35170)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17572) ||| (Nat.shiftLeft 1 26457) ||| (Nat.shiftLeft 1 30562)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16236))], [⟨(some 0), 735, 0, true, 731⟩, ⟨(some 1), 15131, 11, true, 731⟩, ⟨(some 8), 1379, 0, false, 1379⟩, ⟨(some 9), 32651, 1, false, 1379⟩], 0x800000000000000010200000000000000000003010000000000020400000001000⟩,
    0⟩,
  ⟨⟨736, 0, []⟩,
    ⟨736, rawLanesWithFallback 736 0 #v[0, ((Nat.shiftLeft 1 30122)), 0, 0, (decodePositions 4 0x1347c2305834fa007e1), ((Nat.shiftLeft 1 5002) ||| (Nat.shiftLeft 1 35856)), ((Nat.shiftLeft 1 28871)), 0, 0, (decodePositions 10 0x4ce88876110cee219c0416f872640d3e80f5440c6000846), 0, ((Nat.shiftLeft 1 29284) ||| (Nat.shiftLeft 1 32376) ||| (Nat.shiftLeft 1 33503)), (decodePositions 5 0x9a3e0360a06a480858807e1), ((Nat.shiftLeft 1 1028)), ((Nat.shiftLeft 1 9558)), ((Nat.shiftLeft 1 27621) ||| (Nat.shiftLeft 1 29284) ||| (Nat.shiftLeft 1 32376)), 0, ((Nat.shiftLeft 1 6802) ||| (Nat.shiftLeft 1 15783) ||| (Nat.shiftLeft 1 29284)), ((Nat.shiftLeft 1 35862)), 0, 0, ((Nat.shiftLeft 1 1178) ||| (Nat.shiftLeft 1 15575) ||| (Nat.shiftLeft 1 28871)), ((Nat.shiftLeft 1 30922)), (decodePositions 9 0x8e8910ec21d76c3a15872640d7ca0f5440c6000846)], [⟨(some 0), 727, 0, false, 727⟩, ⟨(some 1), 15136, 11, false, 736⟩, ⟨(some 2), 4173, 0, true, 905⟩, ⟨(some 3), 5008, 0, true, 1120⟩, ⟨(some 6), 26176, 1, true, 1120⟩, ⟨(some 8), 1384, 0, false, 1384⟩, ⟨(some 9), 32656, 1, false, 1384⟩], 0x528202010000000090300041880040492408001480000010000809200000001000⟩,
    0⟩,
  ⟨⟨737, 0, []⟩,
    ⟨737, rawLanesWithFallback 737 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21823)), 0, 0, 0, ((Nat.shiftLeft 1 21823)), 0, ((Nat.shiftLeft 1 15031)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 726, 9, false, 122⟩, ⟨(some 4), 1676, 0, true, 1004⟩], 0x200008000000000080000000000000000000000000000⟩,
    0⟩,
  ⟨⟨738, 0, []⟩,
    ⟨738, rawLanesWithFallback 738 0 #v[0, ((Nat.shiftLeft 1 3361) ||| (Nat.shiftLeft 1 13140) ||| (Nat.shiftLeft 1 36768)), 0, ((Nat.shiftLeft 1 2319)), 0, (decodePositions 11 0x215f83b7e074f00cd7a197ec2c1d857d30a43e0fb381e17806a3), ((Nat.shiftLeft 1 3361) ||| (Nat.shiftLeft 1 36768)), 0, (decodePositions 9 0x8f7a0a43e1197821bb03ece0785e0b1980e090136e), 0, ((Nat.shiftLeft 1 2319)), 0, 0, (decodePositions 6 0x4e88866bd0cbf6160ec09b7006a3), ((Nat.shiftLeft 1 17418)), ((Nat.shiftLeft 1 22563)), 0, 0, 0, ((Nat.shiftLeft 1 17418)), 0, 0, (decodePositions 4 0x11ef410dd8214b01c12), 0], [⟨(some 0), 722, 4, false, 288⟩, ⟨(some 1), 15138, 2, false, 288⟩, ⟨(some 2), 4165, 0, true, 883⟩, ⟨(some 3), 5010, 10, false, 1050⟩, ⟨(some 4), 1669, 0, true, 1291⟩, ⟨(some 5), 21142, 1, true, 1291⟩, ⟨(some 6), 26178, 14, false, 1050⟩, ⟨(some 7), 6142, 1, true, 883⟩, ⟨(some 8), 1386, 0, false, 1386⟩, ⟨(some 9), 32658, 1, false, 1386⟩], 0x7000000000800000000040010e10000000080003a0008001c00000400300000⟩,
    0⟩,
  ⟨⟨747, 0, []⟩,
    ⟨747, rawLanesWithFallback 747 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 1152) ||| (Nat.shiftLeft 1 34613)), ((Nat.shiftLeft 1 17599)), 0, 0, ((Nat.shiftLeft 1 1383)), ((Nat.shiftLeft 1 34608)), 0, 0, ((Nat.shiftLeft 1 30335)), 0, ((Nat.shiftLeft 1 17475) ||| (Nat.shiftLeft 1 17599)), 0, ((Nat.shiftLeft 1 36400)), ((Nat.shiftLeft 1 810) ||| (Nat.shiftLeft 1 15201) ||| (Nat.shiftLeft 1 30335)), ((Nat.shiftLeft 1 794) ||| (Nat.shiftLeft 1 30335)), 0, 0, ((Nat.shiftLeft 1 1162)), ((Nat.shiftLeft 1 1182)), 0], [⟨(some 0), 835, 0, true, 757⟩, ⟨(some 1), 15147, 11, false, 1099⟩, ⟨(some 2), 4120, 10, false, 1048⟩, ⟨(some 4), 1606, 0, true, 1138⟩, ⟨(some 5), 21177, 9, true, 6117⟩], 0x100100000001001500200003000008000000200400000002000800000000000⟩,
    0⟩,
  ⟨⟨754, 0, []⟩,
    ⟨754, rawLanesWithFallback 754 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26609)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34627))], [⟨(some 4), 1592, 9, true, 878⟩, ⟨(some 5), 21172, 5, true, 1987⟩], 0x80000000000000000000000000000000000000100000000000000000000000000⟩,
    0⟩,
  ⟨⟨757, 0, []⟩,
    ⟨757, rawLanesWithFallback 757 0 #v[0, ((Nat.shiftLeft 1 772)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20630)), 0, 0], [⟨(some 6), 26197, 6, false, 7136⟩, ⟨(some 8), 1359, 0, false, 1359⟩], 0x400000000000000000000000000000000000000000000000000000100000⟩,
    0⟩
]

private theorem apcqiReplayRows9_4_checked : apcqiReplayRows9_4.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_4_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_4 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_4_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
