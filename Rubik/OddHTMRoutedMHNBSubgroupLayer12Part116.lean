module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_116 : List RawMixedReplayRow := [
  ⟨⟨6909, 0, []⟩, ⟨6909, #v[((Nat.shiftLeft 1 19863)), 0, 0, (decodePositions 5 0x80550c8901812414e501929), 0, 0, 0, ((Nat.shiftLeft 1 479) ||| (Nat.shiftLeft 1 3531)), ((Nat.shiftLeft 1 3531) ||| (Nat.shiftLeft 1 8925) ||| (Nat.shiftLeft 1 29605)), ((Nat.shiftLeft 1 27322)), ((Nat.shiftLeft 1 660) ||| (Nat.shiftLeft 1 17699)), ((Nat.shiftLeft 1 27322)), 0, 0, ((Nat.shiftLeft 1 479) ||| (Nat.shiftLeft 1 25672)), 0, 0, 0, 0, ((Nat.shiftLeft 1 39963)), 0, 0, ((Nat.shiftLeft 1 6441)), ((Nat.shiftLeft 1 3785))], [⟨(some 0), 7033, 8, false, 155⟩, ⟨(some 1), 11229, 11, false, 6645⟩, ⟨(some 8), 38288, 13, true, 5491⟩, ⟨(some 9), 6887, 5, true, 6155⟩], 0x4008000000080000000000000008000008018020040200400000000c0c00000004⟩, 0⟩,
  ⟨⟨6919, 0, []⟩, ⟨6919, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 915)), 0, 0, 0, 0, ((Nat.shiftLeft 1 33191)), 0, ((Nat.shiftLeft 1 40265)), 0, 0, 0, 0, 0], [⟨(some 0), 7024, 14, true, 5801⟩, ⟨(some 9), 6841, 4, false, 3388⟩], 0x10000000200000000000004000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6922, 0, []⟩, ⟨6922, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 11484)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15629)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 11242, 11, false, 7118⟩], 0x8000000000000000000400000000000⟩, 0⟩,
  ⟨⟨6923, 0, []⟩, ⟨6923, #v[0, 0, 0, ((Nat.shiftLeft 1 26669)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13634)), 0], [⟨(some 1), 11243, 11, false, 7119⟩, ⟨(some 8), 38364, 12, false, 5491⟩], 0x800000000000000000000000000000000000000000000000000000800000000⟩, 0⟩,
  ⟨⟨6927, 0, []⟩, ⟨6927, #v[(decodePositions 4 0x115041c11c3291816b5), 0, ((Nat.shiftLeft 1 27409)), 0, ((Nat.shiftLeft 1 35200)), 0, ((Nat.shiftLeft 1 2251)), 0, ((Nat.shiftLeft 1 6900) ||| (Nat.shiftLeft 1 19472)), 0, ((Nat.shiftLeft 1 5482) ||| (Nat.shiftLeft 1 29666)), ((Nat.shiftLeft 1 27409)), ((Nat.shiftLeft 1 2251)), ((Nat.shiftLeft 1 18990)), ((Nat.shiftLeft 1 34603)), ((Nat.shiftLeft 1 2251)), ((Nat.shiftLeft 1 19472)), 0, ((Nat.shiftLeft 1 29545)), 0, ((Nat.shiftLeft 1 18990)), 0, 0, 0], [⟨(some 0), 7019, 0, false, 7019⟩, ⟨(some 3), 9014, 15, false, 479⟩, ⟨(some 4), 9790, 5, false, 3447⟩, ⟨(some 5), 1633, 8, false, 197⟩, ⟨(some 6), 21921, 12, false, 7167⟩, ⟨(some 8), 38375, 13, false, 7679⟩, ⟨(some 9), 6853, 5, false, 5787⟩], 0x2000000400040004000900020100208004800001000000200004000010⟩, 0⟩,
  ⟨⟨6928, 0, []⟩, ⟨6928, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4252) ||| (Nat.shiftLeft 1 8694)), 0, 0, 0, ((Nat.shiftLeft 1 1218)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14632)), 0, 0, 0], [⟨(some 6), 21922, 8, false, 6928⟩, ⟨(some 8), 38371, 12, true, 5511⟩, ⟨(some 9), 6857, 11, true, 5877⟩], 0x2000000000000000000000000000000400000000030000000000000000⟩, 0⟩,
  ⟨⟨6930, 0, []⟩, ⟨6930, #v[((Nat.shiftLeft 1 19721)), 0, 0, ((Nat.shiftLeft 1 23057)), 0, 0, 0, ((Nat.shiftLeft 1 19721)), ((Nat.shiftLeft 1 23057)), 0, ((Nat.shiftLeft 1 19721)), 0, 0, ((Nat.shiftLeft 1 19721) ||| (Nat.shiftLeft 1 22865)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19721)), ((Nat.shiftLeft 1 19721)), 0, ((Nat.shiftLeft 1 19721) ||| (Nat.shiftLeft 1 23057)), 0], [⟨(some 1), 11250, 11, false, 7106⟩, ⟨(some 2), 6236, 0, false, 6236⟩], 0x30000040080000000000000002000000010000080080000000001000000004⟩, 0⟩,
  ⟨⟨6931, 0, []⟩, ⟨6931, #v[0, ((Nat.shiftLeft 1 21097)), ((Nat.shiftLeft 1 21097)), ((Nat.shiftLeft 1 1758) ||| (Nat.shiftLeft 1 16582)), 0, ((Nat.shiftLeft 1 1758) ||| (Nat.shiftLeft 1 7604) ||| (Nat.shiftLeft 1 23512)), 0, ((Nat.shiftLeft 1 23512)), ((Nat.shiftLeft 1 0) ||| (Nat.shiftLeft 1 21491)), ((Nat.shiftLeft 1 39380)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6565)), ((Nat.shiftLeft 1 37505)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24473)), 0, ((Nat.shiftLeft 1 6565))], [⟨(some 0), 7011, 4, false, 3449⟩, ⟨(some 2), 6237, 0, false, 6237⟩, ⟨(some 4), 9780, 1, false, 8908⟩, ⟨(some 5), 1652, 0, true, 1148⟩, ⟨(some 6), 21934, 4, true, 7120⟩, ⟨(some 7), 26975, 11, false, 12897⟩, ⟨(some 8), 38360, 13, false, 7669⟩], 0x100000040000000000020010000000000000000040400800001100004440004000⟩, 0⟩
]

private theorem mhnbReplayRows12_116_checked : mhnbReplayRows12_116.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_116_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_116 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_116_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
