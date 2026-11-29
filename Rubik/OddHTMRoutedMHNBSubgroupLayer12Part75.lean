module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_75 : List RawMixedReplayRow := [
  ⟨⟨2541, 0, []⟩, ⟨2541, #v[((Nat.shiftLeft 1 24013)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23917)), ((Nat.shiftLeft 1 24013)), 0, 0, ((Nat.shiftLeft 1 24013)), ((Nat.shiftLeft 1 32789)), 0, ((Nat.shiftLeft 1 24013)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20916) ||| (Nat.shiftLeft 1 38258)), 0, 0, ((Nat.shiftLeft 1 23917)), 0, ((Nat.shiftLeft 1 1130) ||| (Nat.shiftLeft 1 8055))], [⟨(some 0), 4801, 10, false, 162⟩, ⟨(some 1), 17660, 14, false, 8946⟩, ⟨(some 3), 2600, 10, false, 1112⟩, ⟨(some 8), 2331, 0, false, 2331⟩], 0x408000080000008080000000000001000004008000000040400000000000000002⟩, 0⟩,
  ⟨⟨2575, 0, []⟩, ⟨2575, #v[0, ((Nat.shiftLeft 1 27925)), ((Nat.shiftLeft 1 6364)), 0, ((Nat.shiftLeft 1 37578)), 0, ((Nat.shiftLeft 1 23746)), 0, 0, ((Nat.shiftLeft 1 37578)), 0, ((Nat.shiftLeft 1 27925) ||| (Nat.shiftLeft 1 37578)), 0, 0, 0, ((Nat.shiftLeft 1 29944) ||| (Nat.shiftLeft 1 37578)), 0, ((Nat.shiftLeft 1 36188) ||| (Nat.shiftLeft 1 37578)), ((Nat.shiftLeft 1 37578)), 0, 0, ((Nat.shiftLeft 1 37578)), 0, 0], [⟨(some 1), 17665, 9, true, 5491⟩, ⟨(some 3), 2630, 10, false, 1855⟩, ⟨(some 6), 25615, 11, true, 1855⟩, ⟨(some 9), 31345, 5, false, 9114⟩], 0x80000000404800012000000000020000080000000400008000001200000⟩, 0⟩,
  ⟨⟨2579, 0, []⟩, ⟨2579, #v[0, ((Nat.shiftLeft 1 32516)), 0, ((Nat.shiftLeft 1 8324) ||| (Nat.shiftLeft 1 10710)), ((Nat.shiftLeft 1 5089)), 0, 0, 0, ((Nat.shiftLeft 1 25248)), 0, 0, 0, 0, ((Nat.shiftLeft 1 298) ||| (Nat.shiftLeft 1 36949)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10552)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3542))], [⟨(some 0), 4887, 10, true, 3449⟩, ⟨(some 2), 2600, 10, false, 1112⟩, ⟨(some 3), 2628, 10, false, 1825⟩, ⟨(some 5), 23459, 1, false, 6347⟩, ⟨(some 7), 5309, 0, true, 5187⟩], 0x20000000000000200000000000080000000000000020000000004021000080000⟩, 0⟩,
  ⟨⟨2587, 0, []⟩, ⟨2587, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 39138)), ((Nat.shiftLeft 1 33960)), 0, 0, ((Nat.shiftLeft 1 33960)), ((Nat.shiftLeft 1 39138)), 0, 0, ((Nat.shiftLeft 1 39138) ||| (Nat.shiftLeft 1 39538)), ((Nat.shiftLeft 1 33960)), ((Nat.shiftLeft 1 33960)), 0, ((Nat.shiftLeft 1 23980)), 0, 0, ((Nat.shiftLeft 1 33960)), 0, 0, ((Nat.shiftLeft 1 33960)), ((Nat.shiftLeft 1 3733))], [⟨(some 2), 2604, 0, false, 2604⟩, ⟨(some 4), 2536, 10, false, 1828⟩, ⟨(some 5), 23467, 1, false, 6346⟩, ⟨(some 7), 5327, 11, false, 5217⟩, ⟨(some 8), 2281, 0, false, 2281⟩], 0x10100000000800000020000080010008000000040400000001010000000000000⟩, 0⟩,
  ⟨⟨2588, 0, []⟩, ⟨2588, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 9653)), 0, ((Nat.shiftLeft 1 35460)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37554)), ((Nat.shiftLeft 1 26025)), 0, ((Nat.shiftLeft 1 8940)), 0, 0, ((Nat.shiftLeft 1 26025)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26025))], [⟨(some 1), 17685, 15, false, 12897⟩, ⟨(some 3), 2626, 10, false, 1089⟩, ⟨(some 5), 23468, 1, false, 6356⟩], 0x20000000000000000800000010000010080000000000000400000400000000000⟩, 0⟩,
  ⟨⟨2592, 0, []⟩, ⟨2592, #v[0, 0, ((Nat.shiftLeft 1 8892)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8892)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10516)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8892) ||| (Nat.shiftLeft 1 27656) ||| (Nat.shiftLeft 1 32030))], [⟨(some 0), 4868, 10, false, 2372⟩, ⟨(some 9), 31398, 9, false, 2372⟩], 0x804000000000000000100000000000400000000000000000000000000100000000⟩, 0⟩,
  ⟨⟨2596, 0, []⟩, ⟨2596, #v[0, ((Nat.shiftLeft 1 23262)), ((Nat.shiftLeft 1 3312)), 0, (decodePositions 4 0x130d813444186d0254a), 0, 0, ((Nat.shiftLeft 1 17965)), ((Nat.shiftLeft 1 2113) ||| (Nat.shiftLeft 1 17965)), ((Nat.shiftLeft 1 24967)), ((Nat.shiftLeft 1 17965)), 0, 0, ((Nat.shiftLeft 1 2113)), ((Nat.shiftLeft 1 17965)), ((Nat.shiftLeft 1 3312) ||| (Nat.shiftLeft 1 24967) ||| (Nat.shiftLeft 1 33630)), 0, ((Nat.shiftLeft 1 3017) ||| (Nat.shiftLeft 1 40311)), ((Nat.shiftLeft 1 23262)), 0, 0, (decodePositions 7 0x220c441af071df0db2a089cc0d39019b7), ((Nat.shiftLeft 1 17965)), ((Nat.shiftLeft 1 7462) ||| (Nat.shiftLeft 1 40311))], [⟨(some 1), 17722, 12, false, 12572⟩, ⟨(some 2), 2621, 10, true, 2381⟩, ⟨(some 3), 2520, 6, false, 432⟩, ⟨(some 4), 2571, 0, true, 2381⟩, ⟨(some 5), 23476, 10, false, 5362⟩, ⟨(some 6), 25636, 2, false, 2124⟩, ⟨(some 7), 5362, 0, false, 5362⟩, ⟨(some 8), 2375, 0, false, 2375⟩], 0x90200d00000002018000021804040000000200020900200000009800002008000⟩, 0⟩,
  ⟨⟨2605, 0, []⟩, ⟨2605, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26621)), 0, 0], [⟨(some 0), 4856, 10, true, 1868⟩], 0x10000000000000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_75_checked : mhnbReplayRows12_75.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_75_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_75 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_75_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
