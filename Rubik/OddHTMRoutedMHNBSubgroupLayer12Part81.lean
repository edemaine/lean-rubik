module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_81 : List RawMixedReplayRow := [
  ⟨⟨3405, 0, []⟩, ⟨3405, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 26819)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4057, 4, true, 387⟩], 0x200000000000⟩, 0⟩,
  ⟨⟨3406, 0, []⟩, ⟨3406, #v[0, 0, ((Nat.shiftLeft 1 3734)), 0, 0, 0, ((Nat.shiftLeft 1 23955)), 0, 0, ((Nat.shiftLeft 1 11620)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4061, 4, false, 167⟩, ⟨(some 9), 33693, 12, true, 6041⟩], 0x10000010000000000100000000⟩, 0⟩,
  ⟨⟨3446, 0, []⟩, ⟨3446, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6066)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 2903, 13, true, 33⟩], 0x8000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨3447, 0, []⟩, ⟨3447, #v[((Nat.shiftLeft 1 960) ||| (Nat.shiftLeft 1 1582)), 0, 0, ((Nat.shiftLeft 1 960)), 0, 0, 0, 0, ((Nat.shiftLeft 1 960) ||| (Nat.shiftLeft 1 4657) ||| (Nat.shiftLeft 1 29613)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4657) ||| (Nat.shiftLeft 1 32731)), 0, 0, 0, ((Nat.shiftLeft 1 16497)), ((Nat.shiftLeft 1 23751)), ((Nat.shiftLeft 1 9467)), 0, ((Nat.shiftLeft 1 23751)), ((Nat.shiftLeft 1 960) ||| (Nat.shiftLeft 1 4657)), ((Nat.shiftLeft 1 31876))], [⟨(some 2), 3574, 10, false, 1402⟩, ⟨(some 4), 2902, 7, false, 51⟩, ⟨(some 5), 20725, 12, false, 479⟩, ⟨(some 7), 7767, 5, false, 6927⟩, ⟨(some 8), 1998, 6, true, 1950⟩], 0x40080040000804000400000000110000000000000400000000000004000000020⟩, 0⟩,
  ⟨⟨3449, 0, []⟩, ⟨3449, #v[0, ((Nat.shiftLeft 1 2273) ||| (Nat.shiftLeft 1 23940)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23940)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24078)), 0, 0, 0, 0, 0], [⟨(some 3), 3113, 10, false, 1953⟩, ⟨(some 6), 28648, 7, false, 7107⟩], 0x2000000000000000010000000000000000000000000000008000⟩, 0⟩,
  ⟨⟨3452, 0, []⟩, ⟨3452, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2811) ||| (Nat.shiftLeft 1 4070)), 0, 0, ((Nat.shiftLeft 1 1021) ||| (Nat.shiftLeft 1 3695)), ((Nat.shiftLeft 1 21190) ||| (Nat.shiftLeft 1 37571)), ((Nat.shiftLeft 1 4070)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37571)), 0, ((Nat.shiftLeft 1 13279)), ((Nat.shiftLeft 1 12015)), ((Nat.shiftLeft 1 2975)), 0, 0, 0, ((Nat.shiftLeft 1 37571))], [⟨(some 0), 4008, 10, false, 386⟩, ⟨(some 2), 3569, 0, false, 3569⟩, ⟨(some 4), 2897, 13, true, 41⟩, ⟨(some 5), 20733, 2, false, 1281⟩, ⟨(some 7), 7772, 0, false, 7772⟩], 0x10000000000041000100001000000000000020140480000008400000000000000⟩, 0⟩,
  ⟨⟨3479, 0, []⟩, ⟨3479, #v[((Nat.shiftLeft 1 19426)), 0, 0, 0, ((Nat.shiftLeft 1 13959)), 0, ((Nat.shiftLeft 1 28274)), 0, 0, ((Nat.shiftLeft 1 20661)), 0, ((Nat.shiftLeft 1 13959)), ((Nat.shiftLeft 1 12873) ||| (Nat.shiftLeft 1 13959)), 0, 0, ((Nat.shiftLeft 1 2055) ||| (Nat.shiftLeft 1 11980)), ((Nat.shiftLeft 1 19426)), 0, ((Nat.shiftLeft 1 28274)), ((Nat.shiftLeft 1 19426)), 0, ((Nat.shiftLeft 1 11321)), 0, 0], [⟨(some 0), 3988, 0, false, 3988⟩, ⟨(some 1), 18598, 14, false, 5231⟩, ⟨(some 4), 2975, 7, true, 2267⟩, ⟨(some 5), 20755, 12, true, 153⟩, ⟨(some 8), 1927, 0, false, 1927⟩], 0x1000000800080002000c00000006008000020000000080000400000000020⟩, 0⟩,
  ⟨⟨3506, 0, []⟩, ⟨3506, #v[0, ((Nat.shiftLeft 1 18988)), 0, ((Nat.shiftLeft 1 2979) ||| (Nat.shiftLeft 1 28125)), 0, ((Nat.shiftLeft 1 2979)), 0, ((Nat.shiftLeft 1 2979) ||| (Nat.shiftLeft 1 32403)), 0, 0, ((Nat.shiftLeft 1 2979)), ((Nat.shiftLeft 1 19009)), 0, ((Nat.shiftLeft 1 1458) ||| (Nat.shiftLeft 1 2979)), ((Nat.shiftLeft 1 2979)), ((Nat.shiftLeft 1 33654)), ((Nat.shiftLeft 1 2979)), 0, 0, ((Nat.shiftLeft 1 1458) ||| (Nat.shiftLeft 1 2979)), ((Nat.shiftLeft 1 2979)), 0, 0, 0], [⟨(some 0), 3954, 10, true, 1345⟩, ⟨(some 1), 18627, 12, true, 6415⟩, ⟨(some 4), 3404, 0, false, 3404⟩, ⟨(some 5), 20816, 2, true, 1174⟩, ⟨(some 8), 1593, 0, true, 1439⟩, ⟨(some 9), 33836, 1, false, 7748⟩], 0x204400000002400008210000080080000000c0000100004400200000⟩, 0⟩
]

private theorem mhnbReplayRows12_81_checked : mhnbReplayRows12_81.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_81_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_81 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_81_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
