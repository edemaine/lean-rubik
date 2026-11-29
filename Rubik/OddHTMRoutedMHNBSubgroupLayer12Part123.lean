module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_123 : List RawMixedReplayRow := [
  ⟨⟨7418, 0, []⟩, ⟨7418, #v[0, ((Nat.shiftLeft 1 5450) ||| (Nat.shiftLeft 1 37011)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33528)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7477) ||| (Nat.shiftLeft 1 33528)), 0, ((Nat.shiftLeft 1 7477) ||| (Nat.shiftLeft 1 16760) ||| (Nat.shiftLeft 1 39943)), (decodePositions 5 0x95ad0e40a163a827d1809fb), 0, 0, ((Nat.shiftLeft 1 2555)), 0, ((Nat.shiftLeft 1 16760))], [⟨(some 0), 9522, 12, false, 1354⟩, ⟨(some 1), 12356, 15, false, 6420⟩, ⟨(some 9), 5993, 1, true, 5969⟩], 0x8000000200000101a0200080800000000000002000000000000000000000003000⟩, 0⟩,
  ⟨⟨7423, 0, []⟩, ⟨7423, #v[0, 0, 0, ((Nat.shiftLeft 1 2405) ||| (Nat.shiftLeft 1 21763) ||| (Nat.shiftLeft 1 38854)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38854)), ((Nat.shiftLeft 1 2405)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2405) ||| (Nat.shiftLeft 1 35662)), ((Nat.shiftLeft 1 31953)), ((Nat.shiftLeft 1 24656)), 0], [⟨(some 0), 9520, 7, true, 7107⟩, ⟨(some 1), 12347, 6, true, 6280⟩, ⟨(some 8), 37829, 9, false, 8560⟩, ⟨(some 9), 5984, 8, false, 5793⟩], 0xa006000000000000000080002000000000000000000000000040800000000⟩, 0⟩,
  ⟨⟨7427, 0, []⟩, ⟨7427, #v[((Nat.shiftLeft 1 8678)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5947)), ((Nat.shiftLeft 1 8678)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16987))], [⟨(some 0), 9519, 13, false, 8819⟩, ⟨(some 1), 12343, 9, false, 7756⟩], 0x8000000000000000000200800000000000000000000000000000000000000002⟩, 0⟩,
  ⟨⟨7433, 0, []⟩, ⟨7433, #v[0, (decodePositions 4 0x12aae24b24411d83cba), ((Nat.shiftLeft 1 21200)), 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x10850165d42968043d7), 0, 0, ((Nat.shiftLeft 1 23702)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 662) ||| (Nat.shiftLeft 1 856) ||| (Nat.shiftLeft 1 23702)), 0, (decodePositions 4 0x104761ed383d5e85c96)], [⟨(some 0), 9510, 14, false, 3476⟩, ⟨(some 1), 12350, 15, true, 5224⟩, ⟨(some 2), 7220, 1, true, 164⟩, ⟨(some 4), 7892, 0, false, 7892⟩, ⟨(some 5), 3113, 10, false, 1953⟩, ⟨(some 7), 28312, 15, false, 6280⟩], 0x5800083000000000000000100000006a000000000000000000000000000821000⟩, 0⟩,
  ⟨⟨7629, 0, []⟩, ⟨7629, #v[0, ((Nat.shiftLeft 1 16976)), ((Nat.shiftLeft 1 26510) ||| (Nat.shiftLeft 1 29005)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31400)), 0, 0, 0, ((Nat.shiftLeft 1 35915)), ((Nat.shiftLeft 1 21637)), (decodePositions 4 0xf55010940201500ccf), 0, 0, 0, 0, 0, 0], [⟨(some 0), 9913, 8, false, 347⟩, ⟨(some 1), 12645, 0, false, 12645⟩, ⟨(some 8), 37563, 13, true, 5374⟩, ⟨(some 9), 6162, 5, true, 1123⟩], 0x30300440000000000800000000000000000000000001900000⟩, 0⟩,
  ⟨⟨7635, 0, []⟩, ⟨7635, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14309)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 7657, 0, false, 7657⟩], 0x800000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7636, 0, []⟩, ⟨7636, #v[0, ((Nat.shiftLeft 1 20465)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 574) ||| (Nat.shiftLeft 1 23189)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24800)), ((Nat.shiftLeft 1 29041)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23189) ||| (Nat.shiftLeft 1 24800))], [⟨(some 0), 9911, 7, false, 7775⟩, ⟨(some 1), 12689, 12, false, 12569⟩, ⟨(some 9), 6185, 0, false, 6185⟩], 0x804000000000000120000000000000000000000030000000000000000000002000⟩, 0⟩,
  ⟨⟨7641, 0, []⟩, ⟨7641, #v[0, ((Nat.shiftLeft 1 33387)), ((Nat.shiftLeft 1 7608)), 0, ((Nat.shiftLeft 1 18878)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25914)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37535)), 0, 0, ((Nat.shiftLeft 1 25914)), 0, 0], [⟨(some 0), 9900, 14, true, 5804⟩, ⟨(some 7), 28395, 11, false, 7867⟩, ⟨(some 8), 37644, 3, true, 2605⟩, ⟨(some 9), 6169, 4, false, 3406⟩], 0x2000000004000000000000000000800000000000000000000200100100000⟩, 0⟩
]

private theorem mhnbReplayRows12_123_checked : mhnbReplayRows12_123.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_123_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_123 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_123_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
