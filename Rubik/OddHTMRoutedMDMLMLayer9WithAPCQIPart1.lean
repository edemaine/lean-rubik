module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_1 : List RawMixedReplayRow := [
  ⟨⟨70, 0, []⟩,
    ⟨70, rawLanesWithFallback 70 0 #v[0, ((Nat.shiftLeft 1 35331)), 0, 0, ((Nat.shiftLeft 1 4154) ||| (Nat.shiftLeft 1 35331)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19474)), 0, 0, ((Nat.shiftLeft 1 25731)), 0, ((Nat.shiftLeft 1 27051)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 77, 10, false, 53⟩, ⟨(some 2), 535, 11, false, 343⟩, ⟨(some 7), 7962, 14, false, 343⟩, ⟨(some 9), 30550, 2, true, 908⟩], 0x400080000000020000000000000050000000200000⟩,
    0⟩,
  ⟨⟨82, 0, []⟩,
    ⟨82, rawLanesWithFallback 82 0 #v[0, ((Nat.shiftLeft 1 4421)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 62, 0, false, 62⟩], 0x1000⟩,
    0⟩,
  ⟨⟨91, 0, []⟩,
    ⟨91, rawLanesWithFallback 91 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 172)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 595, 12, true, 157⟩], 0x80000000000000000000000⟩,
    0⟩,
  ⟨⟨102, 0, []⟩,
    ⟨102, rawLanesWithFallback 102 0 #v[0, 0, 0, ((Nat.shiftLeft 1 10098)), 0, ((Nat.shiftLeft 1 10098)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10098)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10098)), 0, 0, 0, 0], [⟨(some 4), 198, 0, false, 198⟩, ⟨(some 5), 22416, 7, false, 198⟩], 0x400000000000000010000000000000000000002000004000000000⟩,
    0⟩,
  ⟨⟨108, 0, []⟩,
    ⟨108, rawLanesWithFallback 108 0 #v[((Nat.shiftLeft 1 4371) ||| (Nat.shiftLeft 1 34612)), 0, 0, 0, 0, 0, (decodePositions 4 0x117fa0a8000f560122c), 0, 0, ((Nat.shiftLeft 1 360)), 0, 0, ((Nat.shiftLeft 1 7852)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5228) ||| (Nat.shiftLeft 1 6353) ||| (Nat.shiftLeft 1 30816)), 0, ((Nat.shiftLeft 1 34612)), 0, 0, (decodePositions 5 0x8bfd117e81e18015000122c)], [⟨(some 0), 33, 0, false, 33⟩, ⟨(some 1), 15948, 3, false, 1820⟩, ⟨(some 2), 499, 2, true, 53⟩, ⟨(some 3), 715, 0, true, 157⟩, ⟨(some 4), 204, 12, false, 91⟩, ⟨(some 6), 27468, 7, true, 2118⟩, ⟨(some 8), 4432, 7, false, 1457⟩, ⟨(some 9), 30588, 12, false, 129⟩], 0x40c000000800008500000000000000020000000040000018180000000000000012⟩,
    0⟩,
  ⟨⟨122, 0, []⟩,
    ⟨122, rawLanesWithFallback 122 0 #v[((Nat.shiftLeft 1 724)), 0, 0, ((Nat.shiftLeft 1 724)), 0, 0, 0, 0, ((Nat.shiftLeft 1 724)), 0, ((Nat.shiftLeft 1 724)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 724)), 0, 0, ((Nat.shiftLeft 1 29281)), ((Nat.shiftLeft 1 724)), 0, ((Nat.shiftLeft 1 724)), 0], [⟨(some 1), 15962, 9, false, 737⟩, ⟨(some 2), 77, 10, false, 53⟩, ⟨(some 4), 605, 11, true, 43⟩, ⟨(some 5), 22448, 9, true, 943⟩], 0x80000080080000004000000000000000020000400000000000001000000008⟩,
    0⟩,
  ⟨⟨126, 0, []⟩,
    ⟨126, rawLanesWithFallback 126 0 #v[0, 0, 0, ((Nat.shiftLeft 1 3960)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 583, 0, false, 583⟩], 0x2000000000⟩,
    0⟩,
  ⟨⟨129, 0, []⟩,
    ⟨129, rawLanesWithFallback 129 0 #v[0, ((Nat.shiftLeft 1 1408) ||| (Nat.shiftLeft 1 4726)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30912) ||| (Nat.shiftLeft 1 31401)), 0, ((Nat.shiftLeft 1 16988)), ((Nat.shiftLeft 1 31401)), 0, ((Nat.shiftLeft 1 297)), 0, 0, 0, ((Nat.shiftLeft 1 26471) ||| (Nat.shiftLeft 1 31401)), 0, ((Nat.shiftLeft 1 15415)), ((Nat.shiftLeft 1 603) ||| (Nat.shiftLeft 1 30912)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15415))], [⟨(some 3), 586, 11, true, 344⟩, ⟨(some 8), 4737, 0, true, 3767⟩, ⟨(some 9), 30393, 11, true, 2361⟩], 0x4000000000000104100000c0000000000400002004000010000000000000008000⟩,
    0⟩,
  ⟨⟨149, 0, []⟩,
    ⟨149, rawLanesWithFallback 149 0 #v[0, 0, ((Nat.shiftLeft 1 12286) ||| (Nat.shiftLeft 1 37501)), 0, ((Nat.shiftLeft 1 36094) ||| (Nat.shiftLeft 1 36892)), 0, ((Nat.shiftLeft 1 35578)), 0, 0, ((Nat.shiftLeft 1 9801)), 0, 0, 0, ((Nat.shiftLeft 1 14835)), 0, 0, 0, ((Nat.shiftLeft 1 9938)), ((Nat.shiftLeft 1 1181) ||| (Nat.shiftLeft 1 13021)), 0, 0, ((Nat.shiftLeft 1 9801) ||| (Nat.shiftLeft 1 36094)), 0, 0], [⟨(some 0), 238, 11, true, 182⟩, ⟨(some 1), 15989, 9, false, 5849⟩, ⟨(some 8), 4715, 10, false, 1175⟩, ⟨(some 9), 30365, 8, true, 985⟩], 0x20000000090000000000001000000000020000010000000400080800000⟩,
    0⟩,
  ⟨⟨150, 0, []⟩,
    ⟨150, rawLanesWithFallback 150 0 #v[(decodePositions 10 0x3ccd06461068a80cd84103b00d26014b8025d4035f00143), ((Nat.shiftLeft 1 9070)), 0, 0, 0, ((Nat.shiftLeft 1 3613) ||| (Nat.shiftLeft 1 14908)), 0, (decodePositions 4 0x134481c8ec216a83f94), 0, 0, 0, ((Nat.shiftLeft 1 8494)), 0, 0, (decodePositions 7 0x2120019b0823630414c04b3c052e007b3), 0, (decodePositions 7 0x206a03dfc071eb0c8500af8803d9801c2), 0, ((Nat.shiftLeft 1 9070)), (decodePositions 8 0xe3d61c6f0389e83b59066c208298038500050), ((Nat.shiftLeft 1 9069) ||| (Nat.shiftLeft 1 22551)), ((Nat.shiftLeft 1 16037)), ((Nat.shiftLeft 1 13320) ||| (Nat.shiftLeft 1 22551) ||| (Nat.shiftLeft 1 31752)), 0], [⟨(some 0), 233, 11, true, 165⟩, ⟨(some 1), 15990, 9, true, 165⟩, ⟨(some 3), 515, 11, false, 471⟩, ⟨(some 4), 631, 11, true, 343⟩, ⟨(some 5), 22488, 9, true, 343⟩, ⟨(some 8), 4704, 10, false, 3978⟩, ⟨(some 9), 30366, 2, false, 3378⟩], 0x100810210c0d000006060018080000040000000000c0c0002000000000200626⟩,
    0⟩,
  ⟨⟨157, 0, []⟩,
    ⟨157, rawLanesWithFallback 157 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 604)), 0, 0, 0, ((Nat.shiftLeft 1 21167) ||| (Nat.shiftLeft 1 22775)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36708)), 0, 0], [⟨(some 0), 224, 11, true, 202⟩, ⟨(some 1), 15997, 12, true, 1259⟩, ⟨(some 3), 504, 12, false, 25⟩, ⟨(some 8), 4719, 10, false, 1845⟩], 0x10000000000000000000000204000000000100000000000000000000000⟩,
    0⟩,
  ⟨⟨159, 0, []⟩,
    ⟨159, rawLanesWithFallback 159 0 #v[0, ((Nat.shiftLeft 1 677)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 508, 11, false, 468⟩], 0x8000⟩,
    0⟩
]

private theorem apcqiReplayRows9_1_checked : apcqiReplayRows9_1.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_1_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_1 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
