module

public import Rubik.OddHTMRoutedMDMLMLayer3
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows4_0 : List RawMixedReplayRow := [
  ⟨⟨0, 0, []⟩,
    ⟨0, rawLanesWithFallback 0 0 #v[((Nat.shiftLeft 1 0)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 0, 0, false, 0⟩], 0x1⟩,
    0⟩,
  ⟨⟨28, 0, []⟩,
    ⟨28, rawLanesWithFallback 28 0 #v[0, ((Nat.shiftLeft 1 72)), 0, 0, ((Nat.shiftLeft 1 72)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 28, 0, false, 28⟩], 0x100000000800⟩,
    0⟩,
  ⟨⟨33, 0, []⟩,
    ⟨33, rawLanesWithFallback 33 0 #v[((Nat.shiftLeft 1 73) ||| (Nat.shiftLeft 1 31611)), 0, 0, 0, 0, ((Nat.shiftLeft 1 73)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 150, 0, false, 150⟩, ⟨(some 5), 22371, 7, false, 3094⟩], 0x2000000000000020⟩,
    0⟩,
  ⟨⟨165, 0, []⟩,
    ⟨165, rawLanesWithFallback 165 0 #v[0, ((Nat.shiftLeft 1 33123)), 0, 0, ((Nat.shiftLeft 1 435)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 16005, 6, false, 13979⟩, ⟨(some 2), 28, 0, false, 28⟩], 0x800000002000⟩,
    0⟩,
  ⟨⟨288, 0, []⟩,
    ⟨288, rawLanesWithFallback 288 0 #v[0, ((Nat.shiftLeft 1 2)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 288, 0, false, 288⟩], 0x40000000000000800⟩,
    0⟩,
  ⟨⟨299, 0, []⟩,
    ⟨299, rawLanesWithFallback 299 0 #v[((Nat.shiftLeft 1 650) ||| (Nat.shiftLeft 1 5499)), 0, 0, 0, ((Nat.shiftLeft 1 459)), 0, ((Nat.shiftLeft 1 459)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 288, 0, false, 288⟩, ⟨(some 5), 22709, 0, true, 6987⟩], 0x200004000000000008⟩,
    0⟩,
  ⟨⟨308, 0, []⟩,
    ⟨308, rawLanesWithFallback 308 0 #v[((Nat.shiftLeft 1 3) ||| (Nat.shiftLeft 1 5163)), ((Nat.shiftLeft 1 5043)), 0, 0, 0, 0, ((Nat.shiftLeft 1 123)), ((Nat.shiftLeft 1 3) ||| (Nat.shiftLeft 1 5163)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15970) ||| (Nat.shiftLeft 1 15974) ||| (Nat.shiftLeft 1 15979)), 0, 0, 0, 0, 0, 0], [⟨(some 1), 16148, 0, false, 16148⟩, ⟨(some 3), 288, 0, false, 288⟩, ⟨(some 6), 27668, 1, false, 16532⟩, ⟨(some 8), 4580, 10, true, 1386⟩], 0x10200000000000000000000000001000400000000000002010⟩,
    0⟩,
  ⟨⟨343, 0, []⟩,
    ⟨343, rawLanesWithFallback 343 0 #v[((Nat.shiftLeft 1 219) ||| (Nat.shiftLeft 1 33701)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33701)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 640, 11, false, 448⟩, ⟨(some 1), 16183, 8, false, 8204⟩], 0x1000000000000000000000000000000000000006⟩,
    0⟩,
  ⟨⟨448, 0, []⟩,
    ⟨448, rawLanesWithFallback 448 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 556)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 556)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 372, 11, false, 28⟩, ⟨(some 5), 22649, 0, true, 6405⟩], 0x10000000000000000000004000000000000⟩,
    0⟩,
  ⟨⟨471, 0, []⟩,
    ⟨471, rawLanesWithFallback 471 0 #v[((Nat.shiftLeft 1 580) ||| (Nat.shiftLeft 1 39003)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 414, 9, false, 150⟩], 0x10⟩,
    0⟩,
  ⟨⟨738, 0, []⟩,
    ⟨738, rawLanesWithFallback 738 0 #v[0, (decodePositions 4 0x5c600b74016a802d3), 0, ((Nat.shiftLeft 1 721)), 0, ((Nat.shiftLeft 1 721)), (decodePositions 4 0x764c0ec781d8d03b18), 0, ((Nat.shiftLeft 1 15126)), 0, ((Nat.shiftLeft 1 15126)), 0, 0, ((Nat.shiftLeft 1 721)), ((Nat.shiftLeft 1 15126)), 0, 0, 0, 0, ((Nat.shiftLeft 1 721)), 0, 0, ((Nat.shiftLeft 1 15126)), 0], [⟨(some 0), 722, 4, false, 288⟩, ⟨(some 1), 15138, 2, false, 288⟩, ⟨(some 3), 5010, 10, false, 1050⟩, ⟨(some 6), 26178, 14, false, 1050⟩, ⟨(some 8), 1386, 0, false, 1386⟩, ⟨(some 9), 32658, 1, false, 1386⟩], 0x200000000040000000000001040000000010000100018100800000400301000⟩,
    0⟩,
  ⟨⟨883, 0, []⟩,
    ⟨883, rawLanesWithFallback 883 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1155)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15466)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 939, 10, true, 299⟩, ⟨(some 1), 15283, 12, true, 299⟩], 0x1000000000000000000000000000000400000000⟩,
    0⟩,
  ⟨⟨946, 0, []⟩,
    ⟨946, rawLanesWithFallback 946 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1181)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32480)), 0], [⟨(some 3), 4882, 10, false, 3094⟩, ⟨(some 6), 26142, 14, false, 3094⟩], 0x200000000000000000000000000000000000000000000000800000000000000⟩,
    0⟩,
  ⟨⟨1034, 0, []⟩,
    ⟨1034, rawLanesWithFallback 1034 0 #v[0, 0, (decodePositions 4 0x546400d28016f002d3), 0, 0, ((Nat.shiftLeft 1 722)), 0, 0, ((Nat.shiftLeft 1 722)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6611)), 0, (decodePositions 4 0x77260676c0ce90195b), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6611)), 0], [⟨(some 0), 1386, 0, false, 1386⟩, ⟨(some 1), 15434, 9, false, 1386⟩, ⟨(some 3), 4580, 10, true, 1386⟩, ⟨(some 6), 25994, 4, true, 1386⟩, ⟨(some 8), 1050, 0, false, 1050⟩, ⟨(some 9), 32474, 9, false, 1050⟩], 0x2000000000000000000c0c00008000000000000800000000800000181800000⟩,
    0⟩,
  ⟨⟨1111, 0, []⟩,
    ⟨1111, rawLanesWithFallback 1111 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1397)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7067)), 0], [⟨(some 3), 4724, 10, false, 2587⟩, ⟨(some 6), 26329, 4, true, 1978⟩], 0x200000000000000000000000000000000000000000000000800000000000000⟩,
    0⟩,
  ⟨⟨1138, 0, []⟩,
    ⟨1138, rawLanesWithFallback 1138 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1373)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23792)), 0], [⟨(some 3), 4789, 10, false, 1891⟩, ⟨(some 6), 26308, 14, false, 1891⟩], 0x200000000000000000000000000000000000000000000000800000000000000⟩,
    0⟩,
  ⟨⟨1197, 0, []⟩,
    ⟨1197, rawLanesWithFallback 1197 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1276)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1891, 0, false, 1891⟩], 0x4000000000⟩,
    0⟩,
  ⟨⟨1291, 0, []⟩,
    ⟨1291, rawLanesWithFallback 1291 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1251)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15754)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1131, 4, true, 299⟩, ⟨(some 1), 15691, 2, true, 299⟩], 0x1000000000000000000000000000000400000000⟩,
    0⟩,
  ⟨⟨1312, 0, []⟩,
    ⟨1312, rawLanesWithFallback 1312 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1301)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7163)), 0], [⟨(some 3), 4461, 10, true, 1978⟩, ⟨(some 6), 26500, 4, false, 2587⟩], 0x200000000000000000000000000000000000000000000000800000000000000⟩,
    0⟩,
  ⟨⟨1386, 0, []⟩,
    ⟨1386, rawLanesWithFallback 1386 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6488)), 0], [⟨none, 1386, 0, false, 1386⟩], 0x4000000000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1528, 0, []⟩,
    ⟨1528, rawLanesWithFallback 1528 0 #v[0, 0, 0, ((Nat.shiftLeft 1 9444)), 0, ((Nat.shiftLeft 1 3436)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4461, 10, true, 1978⟩, ⟨(some 5), 21677, 13, true, 1978⟩], 0x1000008000000000⟩,
    0⟩,
  ⟨⟨1820, 0, []⟩,
    ⟨1820, rawLanesWithFallback 1820 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2881)), 0, ((Nat.shiftLeft 1 2881) ||| (Nat.shiftLeft 1 24147)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4789, 10, false, 1891⟩, ⟨(some 5), 21765, 10, false, 9639⟩], 0x800001000000000000000⟩,
    0⟩,
  ⟨⟨1828, 0, []⟩,
    ⟨1828, rawLanesWithFallback 1828 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2952)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2952)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4724, 10, false, 2587⟩, ⟨(some 5), 21772, 5, true, 1978⟩], 0x100000000000001000000000000000⟩,
    0⟩,
  ⟨⟨1886, 0, []⟩,
    ⟨1886, rawLanesWithFallback 1886 0 #v[0, 0, (decodePositions 4 0x6db403dec06a900d2e), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1978, 0, false, 1978⟩, ⟨(some 1), 16998, 9, true, 2587⟩, ⟨(some 8), 3094, 0, false, 3094⟩, ⟨(some 9), 32124, 9, false, 1891⟩], 0x181800000⟩,
    0⟩,
  ⟨⟨1891, 0, []⟩,
    ⟨1891, rawLanesWithFallback 1891 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18569)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17013, 11, false, 6405⟩], 0x1000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1978, 0, []⟩,
    ⟨1978, rawLanesWithFallback 1978 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3533)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9837)), 0], [⟨none, 1978, 0, false, 1978⟩, ⟨(some 2), 1386, 0, false, 1386⟩], 0x20000000000000000000000000000000000000000000000080000000000000⟩,
    0⟩,
  ⟨⟨2121, 0, []⟩,
    ⟨2121, rawLanesWithFallback 2121 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3005)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4882, 10, false, 3094⟩], 0x1000000000000000⟩,
    0⟩,
  ⟨⟨2252, 0, []⟩,
    ⟨2252, rawLanesWithFallback 2252 0 #v[0, 0, 0, (decodePositions 6 0x168382d0004ec201698000380000), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16697)), 0, 0, 0, ((Nat.shiftLeft 1 16697)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16697)), 0, 0, 0, 0], [⟨(some 1), 17612, 0, false, 17612⟩, ⟨(some 3), 2780, 10, false, 1386⟩, ⟨(some 8), 2232, 0, false, 2232⟩, ⟨(some 9), 31292, 1, false, 20108⟩], 0x2000000000000010000000000100000000000000000c0800000000⟩,
    0⟩,
  ⟨⟨2281, 0, []⟩,
    ⟨2281, rawLanesWithFallback 2281 0 #v[0, 0, (decodePositions 8 0xc8780a7b009560082c004f40084c00ef001cd), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4461, 10, true, 1978⟩, ⟨(some 1), 17425, 12, true, 1978⟩, ⟨(some 2), 2232, 0, false, 2232⟩, ⟨(some 8), 2587, 0, false, 2587⟩, ⟨(some 9), 31105, 3, false, 2587⟩], 0x183800000⟩,
    0⟩,
  ⟨⟨2587, 0, []⟩,
    ⟨2587, rawLanesWithFallback 2587 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1971)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16913)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 2587, 0, false, 2587⟩, ⟨(some 1), 17687, 5, true, 6405⟩], 0x10000000000000000000200000000⟩,
    0⟩,
  ⟨⟨2604, 0, []⟩,
    ⟨2604, rawLanesWithFallback 2604 0 #v[0, 0, 0, ((Nat.shiftLeft 1 3436)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28332)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 2587, 0, false, 2587⟩, ⟨(some 5), 23484, 6, false, 2587⟩], 0x400000000000004000000000⟩,
    0⟩,
  ⟨⟨2760, 0, []⟩,
    ⟨2760, rawLanesWithFallback 2760 0 #v[0, 0, (decodePositions 4 0x4fb80187000410007b), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 8 0x81780a8f00cae0168c0278604ef809de813b8), 0, 0, 0, 0, 0], [⟨(some 0), 4580, 10, true, 1386⟩, ⟨(some 1), 17898, 12, true, 1386⟩, ⟨(some 6), 25800, 1, false, 2232⟩, ⟨(some 8), 2466, 0, true, 1386⟩, ⟨(some 9), 31578, 1, true, 1386⟩], 0x1a180000000000000000000000000000000000000000181800000⟩,
    0⟩
]

theorem mdmlmPhaseRows4_0_checked : mdmlmPhaseRows4_0.all (fun row => row.check mdmlmPhaseLayer3) = true := by
  decide +kernel

theorem mdmlmPhaseRows4_0_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows4_0 c).Sound 4 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer3_sound mdmlmPhaseRows4_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
