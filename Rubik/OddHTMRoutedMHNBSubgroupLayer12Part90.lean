module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_90 : List RawMixedReplayRow := [
  ⟨⟨5445, 0, []⟩, ⟨5445, #v[(decodePositions 4 0x12bb420650286f84965), 0, 0, (decodePositions 4 0x124de15b98261604965), 0, ((Nat.shiftLeft 1 9137)), 0, ((Nat.shiftLeft 1 1287) ||| (Nat.shiftLeft 1 20189) ||| (Nat.shiftLeft 1 37487)), 0, 0, ((Nat.shiftLeft 1 6389) ||| (Nat.shiftLeft 1 18789) ||| (Nat.shiftLeft 1 37487)), 0, 0, ((Nat.shiftLeft 1 1287)), ((Nat.shiftLeft 1 6771) ||| (Nat.shiftLeft 1 7070) ||| (Nat.shiftLeft 1 29181)), 0, ((Nat.shiftLeft 1 18789) ||| (Nat.shiftLeft 1 20703)), 0, 0, (decodePositions 4 0xe3fa15b740dcf01a73), ((Nat.shiftLeft 1 1287) ||| (Nat.shiftLeft 1 36005) ||| (Nat.shiftLeft 1 37487)), 0, 0, 0], [⟨(some 0), 5617, 3, true, 583⟩, ⟨(some 1), 11924, 1, true, 11828⟩, ⟨(some 8), 39764, 0, true, 7916⟩, ⟨(some 9), 9068, 11, true, 7916⟩], 0x20400c000004000000100200000081000000c080000200040c00000604⟩, 0⟩,
  ⟨⟨5487, 0, []⟩, ⟨5487, #v[0, 0, ((Nat.shiftLeft 1 38591)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38591)), 0, 0, 0, 0, 0], [⟨(some 8), 39799, 8, false, 5487⟩], 0x8000000000000000000000000000000000000000000080000000⟩, 0⟩,
  ⟨⟨5489, 0, []⟩, ⟨5489, #v[0, ((Nat.shiftLeft 1 18186)), ((Nat.shiftLeft 1 13850) ||| (Nat.shiftLeft 1 17530) ||| (Nat.shiftLeft 1 28007)), 0, 0, 0, ((Nat.shiftLeft 1 18186) ||| (Nat.shiftLeft 1 39066)), 0, 0, ((Nat.shiftLeft 1 34740)), ((Nat.shiftLeft 1 7054) ||| (Nat.shiftLeft 1 13519)), 0, ((Nat.shiftLeft 1 34740)), ((Nat.shiftLeft 1 13519) ||| (Nat.shiftLeft 1 18623)), 0, ((Nat.shiftLeft 1 17768) ||| (Nat.shiftLeft 1 34740)), ((Nat.shiftLeft 1 7054) ||| (Nat.shiftLeft 1 21034)), ((Nat.shiftLeft 1 18186)), ((Nat.shiftLeft 1 17768)), 0, ((Nat.shiftLeft 1 37604)), ((Nat.shiftLeft 1 15162) ||| (Nat.shiftLeft 1 35273)), 0, 0], [⟨(some 0), 5574, 6, false, 1302⟩, ⟨(some 1), 11962, 4, false, 6880⟩, ⟨(some 2), 5506, 5, false, 1015⟩, ⟨(some 3), 5413, 15, true, 3388⟩, ⟨(some 4), 5468, 11, false, 5204⟩, ⟨(some 7), 25528, 2, false, 2069⟩, ⟨(some 8), 39802, 3, true, 6199⟩], 0x1800080004000410801400090002000400010000004000000000007080000⟩, 0⟩,
  ⟨⟨5491, 0, []⟩, ⟨5491, #v[0, ((Nat.shiftLeft 1 2923)), 0, ((Nat.shiftLeft 1 27060) ||| (Nat.shiftLeft 1 35446)), 0, ((Nat.shiftLeft 1 4142) ||| (Nat.shiftLeft 1 34154) ||| (Nat.shiftLeft 1 35446)), 0, ((Nat.shiftLeft 1 8896) ||| (Nat.shiftLeft 1 35446)), ((Nat.shiftLeft 1 35446) ||| (Nat.shiftLeft 1 39985)), 0, ((Nat.shiftLeft 1 35446)), 0, 0, ((Nat.shiftLeft 1 22673)), 0, ((Nat.shiftLeft 1 15570) ||| (Nat.shiftLeft 1 37344)), 0, ((Nat.shiftLeft 1 200)), 0, ((Nat.shiftLeft 1 35446)), ((Nat.shiftLeft 1 35446)), 0, 0, ((Nat.shiftLeft 1 1094))], [⟨(some 0), 5571, 4, true, 3043⟩, ⟨(some 1), 11973, 12, false, 6923⟩, ⟨(some 3), 5411, 15, true, 1966⟩, ⟨(some 6), 23375, 4, true, 7115⟩, ⟨(some 8), 39813, 13, false, 7625⟩, ⟨(some 9), 9095, 3, false, 6359⟩], 0x4000000801000020000080000002000000040000141080000b00042000008000⟩, 0⟩,
  ⟨⟨5494, 0, []⟩, ⟨5494, #v[0, ((Nat.shiftLeft 1 12430)), ((Nat.shiftLeft 1 7056)), 0, ((Nat.shiftLeft 1 4716) ||| (Nat.shiftLeft 1 27143)), 0, 0, ((Nat.shiftLeft 1 17439)), 0, ((Nat.shiftLeft 1 11876)), 0, ((Nat.shiftLeft 1 4716) ||| (Nat.shiftLeft 1 6939)), ((Nat.shiftLeft 1 40165)), 0, 0, ((Nat.shiftLeft 1 22512)), 0, ((Nat.shiftLeft 1 27143)), ((Nat.shiftLeft 1 4716)), 0, 0, ((Nat.shiftLeft 1 27143)), 0, ((Nat.shiftLeft 1 4716) ||| (Nat.shiftLeft 1 27143) ||| (Nat.shiftLeft 1 40165))], [⟨(some 0), 5573, 8, false, 2119⟩, ⟨(some 3), 5406, 5, true, 145⟩, ⟨(some 4), 5463, 11, false, 5195⟩, ⟨(some 6), 23370, 12, true, 5362⟩, ⟨(some 9), 9090, 11, true, 6386⟩], 0x9040020000000000a0000010000000010024002000000400000040200004008000⟩, 0⟩,
  ⟨⟨5495, 0, []⟩, ⟨5495, #v[0, 0, ((Nat.shiftLeft 1 8888)), ((Nat.shiftLeft 1 8635) ||| (Nat.shiftLeft 1 35637)), 0, 0, ((Nat.shiftLeft 1 34080)), 0, 0, 0, 0, ((Nat.shiftLeft 1 707) ||| (Nat.shiftLeft 1 31547)), 0, ((Nat.shiftLeft 1 35248)), ((Nat.shiftLeft 1 30088) ||| (Nat.shiftLeft 1 35637)), ((Nat.shiftLeft 1 707)), 0, ((Nat.shiftLeft 1 25125)), ((Nat.shiftLeft 1 4434)), 0, 0, ((Nat.shiftLeft 1 707)), 0, ((Nat.shiftLeft 1 707))], [⟨(some 0), 5572, 8, false, 2022⟩, ⟨(some 4), 5462, 9, true, 1855⟩, ⟨(some 5), 2491, 3, false, 1309⟩, ⟨(some 6), 23371, 2, true, 5223⟩, ⟨(some 8), 39814, 8, true, 7111⟩, ⟨(some 9), 9091, 11, true, 6269⟩], 0x80000100000000081000004180001000040000000000002000000040000800000⟩, 0⟩,
  ⟨⟨5508, 0, []⟩, ⟨5508, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9708)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 128)), 0, ((Nat.shiftLeft 1 9708))], [⟨(some 7), 25550, 2, true, 2301⟩, ⟨(some 9), 9110, 15, false, 5519⟩], 0x800000800000000000000000000000000800000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5510, 0, []⟩, ⟨5510, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 18138)), 0, ((Nat.shiftLeft 1 5539) ||| (Nat.shiftLeft 1 18138)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3007)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3007)), 0, 0], [⟨(some 8), 39831, 8, true, 6635⟩, ⟨(some 9), 9108, 15, false, 5429⟩], 0x2000000000000000000000000400000000000000018000040000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_90_checked : mhnbReplayRows12_90.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_90_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_90 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_90_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
