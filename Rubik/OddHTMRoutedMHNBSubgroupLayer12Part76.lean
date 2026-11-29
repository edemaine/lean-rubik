module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_76 : List RawMixedReplayRow := [
  ⟨⟨2607, 0, []⟩, ⟨2607, #v[((Nat.shiftLeft 1 31253)), ((Nat.shiftLeft 1 27316)), ((Nat.shiftLeft 1 18626) ||| (Nat.shiftLeft 1 25718)), 0, 0, ((Nat.shiftLeft 1 31253)), 0, 0, 0, ((Nat.shiftLeft 1 17097) ||| (Nat.shiftLeft 1 19346) ||| (Nat.shiftLeft 1 20734)), 0, ((Nat.shiftLeft 1 6390)), ((Nat.shiftLeft 1 8450) ||| (Nat.shiftLeft 1 19346)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4859, 10, true, 2145⟩, ⟨(some 1), 17725, 9, true, 7651⟩, ⟨(some 8), 2363, 0, false, 2363⟩, ⟨(some 9), 31405, 5, false, 6236⟩], 0x2008002030000000010000000001801200⟩, 0⟩,
  ⟨⟨2608, 0, []⟩, ⟨2608, #v[0, ((Nat.shiftLeft 1 17204) ||| (Nat.shiftLeft 1 29981)), ((Nat.shiftLeft 1 38949)), 0, ((Nat.shiftLeft 1 10089)), 0, ((Nat.shiftLeft 1 26286)), 0, 0, (decodePositions 4 0x85500c5f81296817d7), 0, (decodePositions 5 0x7b4c08342103100beb81211), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22401) ||| (Nat.shiftLeft 1 38949)), ((Nat.shiftLeft 1 26286)), 0, 0, ((Nat.shiftLeft 1 17117)), 0, 0], [⟨(some 0), 4855, 10, true, 3596⟩, ⟨(some 1), 17729, 7, true, 7409⟩, ⟨(some 8), 2359, 0, false, 2359⟩, ⟨(some 9), 31409, 6, true, 14087⟩], 0x2000000000130000000000000000808003020000000100040000100101000⟩, 0⟩,
  ⟨⟨2610, 0, []⟩, ⟨2610, #v[((Nat.shiftLeft 1 23230)), ((Nat.shiftLeft 1 12093) ||| (Nat.shiftLeft 1 22516)), ((Nat.shiftLeft 1 20142)), ((Nat.shiftLeft 1 27855) ||| (Nat.shiftLeft 1 37806)), 0, ((Nat.shiftLeft 1 27855) ||| (Nat.shiftLeft 1 32166)), 0, ((Nat.shiftLeft 1 12188) ||| (Nat.shiftLeft 1 31918)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27855) ||| (Nat.shiftLeft 1 36704) ||| (Nat.shiftLeft 1 37806)), 0, 0, 0, ((Nat.shiftLeft 1 17467)), 0, ((Nat.shiftLeft 1 23230)), 0], [⟨(some 0), 4850, 4, true, 164⟩, ⟨(some 1), 17734, 12, false, 7892⟩, ⟨(some 4), 2581, 10, false, 1916⟩, ⟨(some 5), 23490, 2, false, 9270⟩, ⟨(some 8), 2354, 9, false, 1158⟩, ⟨(some 9), 31414, 3, false, 6092⟩], 0x100000020000000040400000000000000000000004000020100080900300020⟩, 0⟩,
  ⟨⟨2613, 0, []⟩, ⟨2613, #v[((Nat.shiftLeft 1 4094)), ((Nat.shiftLeft 1 40)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25053)), 0, 0, ((Nat.shiftLeft 1 25053)), ((Nat.shiftLeft 1 4094)), 0, 0, ((Nat.shiftLeft 1 11667)), 0, 0, 0, ((Nat.shiftLeft 1 11667)), 0, 0, 0], [⟨(some 2), 2635, 0, false, 2635⟩, ⟨(some 4), 2584, 10, false, 1829⟩, ⟨(some 7), 5372, 0, false, 5372⟩], 0x1000000000010000000080020000000100000000000000000000010008⟩, 0⟩,
  ⟨⟨2614, 0, []⟩, ⟨2614, #v[0, 0, 0, ((Nat.shiftLeft 1 33035)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 2357, 0, false, 2357⟩], 0x40000000000⟩, 0⟩,
  ⟨⟨2635, 0, []⟩, ⟨2635, #v[0, 0, 0, ((Nat.shiftLeft 1 24289)), ((Nat.shiftLeft 1 9688) ||| (Nat.shiftLeft 1 15854)), ((Nat.shiftLeft 1 39856)), 0, ((Nat.shiftLeft 1 11748) ||| (Nat.shiftLeft 1 24289)), 0, ((Nat.shiftLeft 1 9257)), 0, 0, 0, ((Nat.shiftLeft 1 24289)), ((Nat.shiftLeft 1 3919) ||| (Nat.shiftLeft 1 24289)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5988)), 0], [⟨(some 0), 4827, 10, false, 3766⟩, ⟨(some 1), 17759, 10, true, 7427⟩, ⟨(some 8), 2311, 0, true, 1855⟩, ⟨(some 9), 31439, 15, false, 8999⟩], 0x800000000000000000000101200000000001000008040000200680000000000⟩, 0⟩,
  ⟨⟨2637, 0, []⟩, ⟨2637, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17791)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17791)), 0], [⟨(some 4), 2611, 10, true, 2605⟩, ⟨(some 5), 23517, 4, true, 6081⟩], 0x100000000000000000000000000000000000000200000000000000000000000⟩, 0⟩,
  ⟨⟨2647, 0, []⟩, ⟨2647, #v[0, 0, ((Nat.shiftLeft 1 31035)), ((Nat.shiftLeft 1 24092)), 0, ((Nat.shiftLeft 1 3028) ||| (Nat.shiftLeft 1 10131)), ((Nat.shiftLeft 1 31035)), 0, ((Nat.shiftLeft 1 3270) ||| (Nat.shiftLeft 1 9168) ||| (Nat.shiftLeft 1 10131)), 0, ((Nat.shiftLeft 1 16731)), 0, 0, ((Nat.shiftLeft 1 24092)), 0, 0, 0, ((Nat.shiftLeft 1 28171)), ((Nat.shiftLeft 1 18836) ||| (Nat.shiftLeft 1 31035)), 0, ((Nat.shiftLeft 1 16731) ||| (Nat.shiftLeft 1 29291)), ((Nat.shiftLeft 1 28171)), ((Nat.shiftLeft 1 24092)), ((Nat.shiftLeft 1 29765))], [⟨(some 0), 4696, 15, true, 868⟩, ⟨(some 1), 17769, 3, true, 7436⟩, ⟨(some 8), 2699, 0, false, 2699⟩, ⟨(some 9), 31449, 1, true, 1281⟩], 0x400801006000000190000000000001000000800006040000130000000401000000⟩, 0⟩
]

private theorem mhnbReplayRows12_76_checked : mhnbReplayRows12_76.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_76_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_76 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_76_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
