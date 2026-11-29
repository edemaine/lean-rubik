module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_65 : List RawMixedReplayRow := [
  ⟨⟨2025, 0, []⟩, ⟨2025, #v[((Nat.shiftLeft 1 7273) ||| (Nat.shiftLeft 1 15558)), 0, ((Nat.shiftLeft 1 7763)), ((Nat.shiftLeft 1 15147) ||| (Nat.shiftLeft 1 23509) ||| (Nat.shiftLeft 1 32473)), ((Nat.shiftLeft 1 7763) ||| (Nat.shiftLeft 1 30962)), 0, 0, ((Nat.shiftLeft 1 15147) ||| (Nat.shiftLeft 1 31321)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7763) ||| (Nat.shiftLeft 1 19842)), 0, 0, ((Nat.shiftLeft 1 30962) ||| (Nat.shiftLeft 1 33546)), 0, 0, ((Nat.shiftLeft 1 30962)), ((Nat.shiftLeft 1 13150) ||| (Nat.shiftLeft 1 16781)), 0, 0, ((Nat.shiftLeft 1 16781)), ((Nat.shiftLeft 1 8105) ||| (Nat.shiftLeft 1 30962))], [⟨(some 1), 17146, 7, false, 5387⟩, ⟨(some 2), 1329, 1, true, 1089⟩, ⟨(some 3), 3730, 10, false, 3388⟩, ⟨(some 6), 27224, 15, false, 5795⟩, ⟨(some 7), 7058, 8, true, 1318⟩, ⟨(some 9), 32263, 8, true, 5391⟩], 0x1100200000001004000000300000001040000000000020800000014a0001000108⟩, 0⟩,
  ⟨⟨2026, 0, []⟩, ⟨2026, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 21236) ||| (Nat.shiftLeft 1 36413)), 0, ((Nat.shiftLeft 1 36413)), 0, ((Nat.shiftLeft 1 36425)), ((Nat.shiftLeft 1 21236)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21236)), ((Nat.shiftLeft 1 20209)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36413)), 0, ((Nat.shiftLeft 1 21236) ||| (Nat.shiftLeft 1 36413))], [⟨(some 1), 17145, 11, false, 6359⟩, ⟨(some 7), 7056, 3, false, 470⟩, ⟨(some 8), 3418, 0, true, 1966⟩], 0x408001000000000000010000800000000000000022000008000020400000000000⟩, 0⟩,
  ⟨⟨2027, 0, []⟩, ⟨2027, #v[0, 0, ((Nat.shiftLeft 1 15497)), 0, ((Nat.shiftLeft 1 5392)), 0, ((Nat.shiftLeft 1 15497)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1868)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15497)), 0, 0, 0, 0, 0], [⟨(some 2), 1331, 1, true, 1215⟩, ⟨(some 3), 3728, 10, true, 1950⟩, ⟨(some 7), 7057, 8, false, 323⟩], 0x200000000000000010000000000000000200000800040000000⟩, 0⟩,
  ⟨⟨2035, 0, []⟩, ⟨2035, #v[((Nat.shiftLeft 1 18488) ||| (Nat.shiftLeft 1 34524)), 0, ((Nat.shiftLeft 1 17818) ||| (Nat.shiftLeft 1 34168) ||| (Nat.shiftLeft 1 34192)), ((Nat.shiftLeft 1 3361) ||| (Nat.shiftLeft 1 18488)), 0, 0, ((Nat.shiftLeft 1 34192)), ((Nat.shiftLeft 1 18488)), ((Nat.shiftLeft 1 18488) ||| (Nat.shiftLeft 1 34524)), ((Nat.shiftLeft 1 17818) ||| (Nat.shiftLeft 1 34192)), ((Nat.shiftLeft 1 18488)), 0, (decodePositions 4 0x103da1c42402ef00171), ((Nat.shiftLeft 1 16448) ||| (Nat.shiftLeft 1 18488) ||| (Nat.shiftLeft 1 34524)), 0, 0, 0, ((Nat.shiftLeft 1 34192) ||| (Nat.shiftLeft 1 38813)), 0, ((Nat.shiftLeft 1 34524)), ((Nat.shiftLeft 1 13462) ||| (Nat.shiftLeft 1 18488)), 0, ((Nat.shiftLeft 1 18488)), 0], [⟨(some 0), 1827, 0, false, 1827⟩, ⟨(some 2), 1339, 0, false, 1339⟩, ⟨(some 3), 3732, 3, true, 1465⟩, ⟨(some 4), 4411, 12, false, 924⟩, ⟨(some 5), 22181, 10, false, 5223⟩, ⟨(some 6), 27217, 4, true, 2355⟩, ⟨(some 7), 7063, 8, false, 5363⟩], 0x200000880800001000000000028022000040300a00201000000022008000050⟩, 0⟩,
  ⟨⟨2036, 0, []⟩, ⟨2036, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14484)), 0, 0, ((Nat.shiftLeft 1 2391)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 27218, 4, true, 867⟩, ⟨(some 8), 3428, 0, true, 1892⟩], 0x40000000080000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2038, 0, []⟩, ⟨2038, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26023)), ((Nat.shiftLeft 1 26023) ||| (Nat.shiftLeft 1 34930)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29886)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1829, 0, false, 1829⟩, ⟨(some 1), 17151, 11, false, 6347⟩], 0x200000000000000000000000020040000000000000000000⟩, 0⟩,
  ⟨⟨2039, 0, []⟩, ⟨2039, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20598)), 0, 0, 0], [⟨(some 0), 1828, 0, false, 1828⟩], 0x20000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2048, 0, []⟩, ⟨2048, #v[0, ((Nat.shiftLeft 1 14163)), ((Nat.shiftLeft 1 23690)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 866)), 0, 0, 0, ((Nat.shiftLeft 1 866)), 0, 0, 0], [⟨(some 1), 17264, 8, false, 5831⟩, ⟨(some 8), 3357, 0, true, 1361⟩], 0x40000000000400000000000000000000000000000000000001100000⟩, 0⟩
]

private theorem mhnbReplayRows12_65_checked : mhnbReplayRows12_65.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_65_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_65 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_65_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
