module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_50 : List RawMixedReplayRow := [
  ⟨⟨6101, 0, []⟩, ⟨6101, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30693)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36195)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 36283, 12, true, 1895⟩], 0x20000000000000000000000004000000000000000000000⟩, 0⟩,
  ⟨⟨6105, 0, []⟩, ⟨6105, #v[0, 0, ((Nat.shiftLeft 1 19691)), 0, 0, 0, ((Nat.shiftLeft 1 19691)), 0, ((Nat.shiftLeft 1 4159)), 0, ((Nat.shiftLeft 1 20277)), ((Nat.shiftLeft 1 20358) ||| (Nat.shiftLeft 1 26263)), ((Nat.shiftLeft 1 10751) ||| (Nat.shiftLeft 1 19691) ||| (Nat.shiftLeft 1 23595)), 0, ((Nat.shiftLeft 1 13893)), 0, 0, ((Nat.shiftLeft 1 19691)), 0, ((Nat.shiftLeft 1 32665)), ((Nat.shiftLeft 1 33473)), 0, ((Nat.shiftLeft 1 13893)), 0], [⟨(some 0), 6396, 3, false, 1894⟩, ⟨(some 1), 10424, 11, false, 1990⟩, ⟨(some 2), 8891, 15, true, 2025⟩, ⟨(some 6), 20979, 10, true, 5333⟩, ⟨(some 7), 26379, 8, false, 1389⟩, ⟨(some 8), 36266, 15, false, 13986⟩, ⟨(some 9), 7303, 7, false, 2743⟩], 0x400000800040008000000002000700404010000040000200000000040000000⟩, 0⟩,
  ⟨⟨6117, 0, []⟩, ⟨6117, #v[0, 0, 0, ((Nat.shiftLeft 1 12412) ||| (Nat.shiftLeft 1 24273)), ((Nat.shiftLeft 1 11827)), 0, 0, (decodePositions 5 0x8fb310e181264c179d02d40), 0, 0, 0, 0, ((Nat.shiftLeft 1 312) ||| (Nat.shiftLeft 1 11827) ||| (Nat.shiftLeft 1 29371)), 0, 0, ((Nat.shiftLeft 1 23254) ||| (Nat.shiftLeft 1 27842)), ((Nat.shiftLeft 1 12412) ||| (Nat.shiftLeft 1 39465)), ((Nat.shiftLeft 1 13921)), ((Nat.shiftLeft 1 26301)), ((Nat.shiftLeft 1 33333) ||| (Nat.shiftLeft 1 34572)), ((Nat.shiftLeft 1 36787)), 0, 0, ((Nat.shiftLeft 1 36242))], [⟨(some 2), 8884, 15, false, 1820⟩, ⟨(some 3), 9639, 0, false, 9639⟩, ⟨(some 4), 6814, 0, false, 6814⟩, ⟨(some 5), 1197, 0, false, 1197⟩, ⟨(some 6), 20996, 10, false, 8929⟩, ⟨(some 7), 26396, 6, true, 9286⟩, ⟨(some 8), 36273, 8, false, 6117⟩, ⟨(some 9), 7318, 14, false, 471⟩], 0x400000000102110010006080000000448000000000007800000004004000000000⟩, 0⟩,
  ⟨⟨6119, 0, []⟩, ⟨6119, #v[((Nat.shiftLeft 1 23654)), 0, 0, ((Nat.shiftLeft 1 23654) ||| (Nat.shiftLeft 1 35334)), 0, ((Nat.shiftLeft 1 35334)), 0, ((Nat.shiftLeft 1 21161) ||| (Nat.shiftLeft 1 21342)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21342)), ((Nat.shiftLeft 1 21342)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21342) ||| (Nat.shiftLeft 1 23654)), ((Nat.shiftLeft 1 21342) ||| (Nat.shiftLeft 1 23654) ||| (Nat.shiftLeft 1 28677)), 0, 0, 0], [⟨(some 0), 6388, 5, false, 1885⟩, ⟨(some 2), 8882, 6, true, 356⟩, ⟨(some 3), 9641, 15, true, 6305⟩, ⟨(some 7), 26395, 9, false, 6989⟩], 0x10a2100000000000040004000000000000000100000800003000000008⟩, 0⟩,
  ⟨⟨6147, 0, []⟩, ⟨6147, #v[0, ((Nat.shiftLeft 1 38971)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12583)), ((Nat.shiftLeft 1 38971)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9035, 0, false, 9035⟩, ⟨(some 4), 6882, 5, true, 1109⟩], 0x4002000000000000000000000000000000000010000⟩, 0⟩,
  ⟨⟨6149, 0, []⟩, ⟨6149, #v[0, 0, 0, ((Nat.shiftLeft 1 23623)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23623)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 21149, 9, false, 5801⟩], 0x200000000000000000010000000000⟩, 0⟩,
  ⟨⟨6153, 0, []⟩, ⟨6153, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39800)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 36165, 1, true, 6237⟩], 0x40000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6155, 0, []⟩, ⟨6155, #v[0, ((Nat.shiftLeft 1 35098)), 0, 0, 0, ((Nat.shiftLeft 1 37266)), 0, ((Nat.shiftLeft 1 32802) ||| (Nat.shiftLeft 1 37266)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11363)), 0], [⟨(some 0), 6351, 0, false, 6351⟩, ⟨(some 1), 10469, 11, false, 1837⟩, ⟨(some 3), 9762, 5, false, 3387⟩], 0x10000000000000000000000000000000000000000200000800000000001000⟩, 0⟩
]

private theorem mhnbReplayRows11_50_checked : mhnbReplayRows11_50.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_50_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_50 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_50_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
