module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_83 : List RawMixedReplayRow := [
  ⟨⟨3988, 0, []⟩, ⟨3988, #v[0, (decodePositions 4 0xf8d41856c01bc0004b), ((Nat.shiftLeft 1 31850)), 0, (decodePositions 5 0x7c6a0f85415e30129c81d8f), ((Nat.shiftLeft 1 14526)), ((Nat.shiftLeft 1 23540) ||| (Nat.shiftLeft 1 31786)), 0, ((Nat.shiftLeft 1 14526)), ((Nat.shiftLeft 1 23565)), 0, (decodePositions 5 0x7c6a0eb9e16fd0228881d8f), (decodePositions 5 0x7c6a0b7e815e30248e8004b), 0, 0, (decodePositions 5 0x7c2a0b81a16fd02430813e2), 0, ((Nat.shiftLeft 1 25067)), ((Nat.shiftLeft 1 888) ||| (Nat.shiftLeft 1 30159)), 0, 0, ((Nat.shiftLeft 1 31850)), 0, ((Nat.shiftLeft 1 1363) ||| (Nat.shiftLeft 1 23565))], [⟨(some 1), 19109, 7, true, 8789⟩, ⟨(some 2), 4711, 10, false, 1124⟩, ⟨(some 3), 1836, 0, false, 1836⟩, ⟨(some 4), 1124, 0, false, 1124⟩, ⟨(some 5), 24299, 4, true, 6213⟩, ⟨(some 6), 29248, 1, false, 11968⟩, ⟨(some 7), 8969, 11, true, 6213⟩, ⟨(some 8), 3753, 10, false, 3479⟩, ⟨(some 9), 34258, 13, true, 8789⟩], 0x90000020000000410040003400000035005800040010000500082280000811c000⟩, 0⟩,
  ⟨⟨4006, 0, []⟩, ⟨4006, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 36730)), 0, 0, 0, ((Nat.shiftLeft 1 19710)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4705, 0, true, 3985⟩, ⟨(some 7), 8972, 11, true, 6092⟩], 0x1000000000000800000000000⟩, 0⟩,
  ⟨⟨4224, 0, []⟩, ⟨4224, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31814)), ((Nat.shiftLeft 1 17172)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10043)), 0, 0, 0, 0, ((Nat.shiftLeft 1 17172)), ((Nat.shiftLeft 1 5404)), 0, ((Nat.shiftLeft 1 17172)), ((Nat.shiftLeft 1 5404)), 0], [⟨(some 0), 3236, 10, true, 1375⟩, ⟨(some 1), 19345, 12, true, 1375⟩, ⟨(some 8), 4111, 0, true, 1375⟩], 0x800020004000100000000000001000000000000000000100100000000000000⟩, 0⟩,
  ⟨⟨5177, 0, []⟩, ⟨5177, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3547)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 5132, 13, false, 2300⟩], 0x2000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5180, 0, []⟩, ⟨5180, #v[((Nat.shiftLeft 1 9518) ||| (Nat.shiftLeft 1 38518)), 0, 0, ((Nat.shiftLeft 1 9518) ||| (Nat.shiftLeft 1 30817)), ((Nat.shiftLeft 1 23827)), 0, 0, ((Nat.shiftLeft 1 9518)), ((Nat.shiftLeft 1 9518) ||| (Nat.shiftLeft 1 18280)), ((Nat.shiftLeft 1 23916)), ((Nat.shiftLeft 1 9518)), ((Nat.shiftLeft 1 23916)), 0, 0, ((Nat.shiftLeft 1 9518)), ((Nat.shiftLeft 1 23916) ||| (Nat.shiftLeft 1 25682)), ((Nat.shiftLeft 1 9518)), 0, 0, 0, (decodePositions 4 0xf0c21d72012970194c), ((Nat.shiftLeft 1 23827)), 0, ((Nat.shiftLeft 1 23916))], [⟨(some 0), 5160, 3, false, 7⟩, ⟨(some 2), 5129, 13, false, 2301⟩, ⟨(some 5), 2301, 0, false, 2301⟩, ⟨(some 7), 25341, 11, false, 2301⟩, ⟨(some 8), 40028, 0, true, 7412⟩, ⟨(some 9), 8804, 1, true, 7412⟩], 0x4000206080000000000880402000000004020015002000000004081000000208⟩, 0⟩,
  ⟨⟨5187, 0, []⟩, ⟨5187, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36096)), 0, ((Nat.shiftLeft 1 316) ||| (Nat.shiftLeft 1 9384)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5593)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9384)), 0], [⟨(some 0), 5275, 3, true, 1999⟩, ⟨(some 1), 11547, 9, true, 5800⟩], 0x10000000000000000000800000000000018000020000000000000000000000⟩, 0⟩,
  ⟨⟨5193, 0, []⟩, ⟨5193, #v[0, ((Nat.shiftLeft 1 35409)), ((Nat.shiftLeft 1 29217)), 0, ((Nat.shiftLeft 1 29217)), 0, 0, ((Nat.shiftLeft 1 1599)), 0, ((Nat.shiftLeft 1 13398)), ((Nat.shiftLeft 1 6832)), 0, 0, 0, 0, ((Nat.shiftLeft 1 27161)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29217)), ((Nat.shiftLeft 1 6832)), 0], [⟨(some 2), 5075, 13, true, 2291⟩, ⟨(some 4), 5674, 5, true, 2575⟩, ⟨(some 5), 2331, 0, false, 2331⟩, ⟨(some 7), 25371, 8, false, 925⟩, ⟨(some 8), 39987, 11, false, 9043⟩], 0x101000000000000000020000000000000080200000100000020000080080000⟩, 0⟩,
  ⟨⟨5195, 0, []⟩, ⟨5195, #v[((Nat.shiftLeft 1 19651)), ((Nat.shiftLeft 1 18043)), 0, 0, ((Nat.shiftLeft 1 17609) ||| (Nat.shiftLeft 1 37398)), 0, 0, 0, ((Nat.shiftLeft 1 19651)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7552) ||| (Nat.shiftLeft 1 20071)), 0, 0, 0, ((Nat.shiftLeft 1 8744)), ((Nat.shiftLeft 1 15130) ||| (Nat.shiftLeft 1 18043)), 0, 0, ((Nat.shiftLeft 1 4179) ||| (Nat.shiftLeft 1 8744) ||| (Nat.shiftLeft 1 37398)), 0, ((Nat.shiftLeft 1 9247))], [⟨(some 0), 5271, 0, false, 5271⟩, ⟨(some 1), 11555, 8, false, 6904⟩, ⟨(some 2), 5070, 9, true, 145⟩, ⟨(some 7), 25373, 11, true, 955⟩], 0x4000070000004200100000000005000000000001000000000000800000004008⟩, 0⟩
]

private theorem mhnbReplayRows12_83_checked : mhnbReplayRows12_83.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_83_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_83 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_83_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
