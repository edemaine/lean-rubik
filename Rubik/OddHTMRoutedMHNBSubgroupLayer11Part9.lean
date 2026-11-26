module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_9 : List RawMixedReplayRow := [
  ⟨⟨479, 0, []⟩, ⟨479, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1972)), 0, 0, 0, 0, 0], [⟨(some 9), 30715, 2, false, 3766⟩], 0x10000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨583, 0, []⟩, ⟨583, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29757)), 0, 0, ((Nat.shiftLeft 1 29757)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 16423, 3, false, 5349⟩], 0x4000000020000000000000000000000000⟩, 0⟩,
  ⟨⟨672, 0, []⟩, ⟨672, #v[0, 0, 0, ((Nat.shiftLeft 1 25845)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 8598, 0, false, 8598⟩], 0x20000000000⟩, 0⟩,
  ⟨⟨678, 0, []⟩, ⟨678, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38393)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 8592, 8, false, 2838⟩], 0x400000000000000000000000000000⟩, 0⟩,
  ⟨⟨731, 0, []⟩, ⟨731, #v[0, ((Nat.shiftLeft 1 15557) ||| (Nat.shiftLeft 1 27440)), ((Nat.shiftLeft 1 2485) ||| (Nat.shiftLeft 1 5863)), ((Nat.shiftLeft 1 15750)), ((Nat.shiftLeft 1 12513) ||| (Nat.shiftLeft 1 26593) ||| (Nat.shiftLeft 1 27440)), 0, ((Nat.shiftLeft 1 2485) ||| (Nat.shiftLeft 1 27440)), 0, ((Nat.shiftLeft 1 31424) ||| (Nat.shiftLeft 1 36264)), 0, ((Nat.shiftLeft 1 31424)), ((Nat.shiftLeft 1 27440) ||| (Nat.shiftLeft 1 31362)), ((Nat.shiftLeft 1 27440)), ((Nat.shiftLeft 1 1050) ||| (Nat.shiftLeft 1 25542) ||| (Nat.shiftLeft 1 31424)), ((Nat.shiftLeft 1 1050) ||| (Nat.shiftLeft 1 3245)), 0, ((Nat.shiftLeft 1 32762)), 0, ((Nat.shiftLeft 1 8528)), ((Nat.shiftLeft 1 36264)), ((Nat.shiftLeft 1 31424)), ((Nat.shiftLeft 1 20273) ||| (Nat.shiftLeft 1 21231)), ((Nat.shiftLeft 1 15750) ||| (Nat.shiftLeft 1 19064)), ((Nat.shiftLeft 1 5863) ||| (Nat.shiftLeft 1 8528))], [⟨(some 1), 15131, 11, true, 731⟩, ⟨(some 8), 1379, 0, false, 1379⟩, ⟨(some 9), 32651, 1, false, 1379⟩], 0xc01801004004010000040000101302004809000006000010100020480180202000⟩, 0⟩,
  ⟨⟨736, 0, []⟩, ⟨736, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14397)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 26176, 1, true, 1120⟩], 0x40000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨738, 0, []⟩, ⟨738, #v[0, ((Nat.shiftLeft 1 38918)), 0, 0, 0, 0, ((Nat.shiftLeft 1 38918)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 1386, 0, false, 1386⟩], 0x8000000000000100000⟩, 0⟩,
  ⟨⟨752, 0, []⟩, ⟨752, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19202)), 0, 0, 0, 0], [⟨(some 7), 6170, 9, true, 1089⟩], 0x2000000000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_9_checked : mhnbReplayRows11_9.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_9_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_9 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_9_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
