module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_6 : List RawMixedReplayRow := [
  ⟨⟨148, 0, []⟩, ⟨148, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9893)), 0, 0, 0, 0, 0], [⟨(some 1), 15988, 5, true, 1821⟩], 0x100000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨151, 0, []⟩, ⟨151, #v[0, ((Nat.shiftLeft 1 21723)), 0, 0, ((Nat.shiftLeft 1 21723)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10920)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27151)), 0], [⟨(some 2), 32, 0, false, 32⟩, ⟨(some 7), 8089, 8, true, 3023⟩], 0x400000000000000000000000000000010000000000000000010000000004000⟩, 0⟩,
  ⟨⟨152, 0, []⟩, ⟨152, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 542)), 0], [⟨(some 7), 8090, 8, false, 1209⟩], 0x400000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨153, 0, []⟩, ⟨153, #v[0, 0, ((Nat.shiftLeft 1 6437)), 0, ((Nat.shiftLeft 1 6437)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21590)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6437)), 0, 0, 0, 0, 0], [⟨(some 1), 15993, 9, true, 5925⟩], 0x100000000000000004000000000000000000000400001000000⟩, 0⟩,
  ⟨⟨154, 0, []⟩, ⟨154, #v[((Nat.shiftLeft 1 302) ||| (Nat.shiftLeft 1 19853) ||| (Nat.shiftLeft 1 30301)), 0, 0, ((Nat.shiftLeft 1 2904)), 0, ((Nat.shiftLeft 1 2904) ||| (Nat.shiftLeft 1 19853)), 0, ((Nat.shiftLeft 1 302) ||| (Nat.shiftLeft 1 30301)), 0, 0, ((Nat.shiftLeft 1 302)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 302)), 0, 0, 0, ((Nat.shiftLeft 1 30301)), 0, 0, 0], [⟨(some 2), 31, 0, false, 31⟩, ⟨(some 7), 8092, 8, false, 1521⟩], 0x1000000000000800000000000000400000002000000400020000000008⟩, 0⟩,
  ⟨⟨155, 0, []⟩, ⟨155, #v[((Nat.shiftLeft 1 493) ||| (Nat.shiftLeft 1 15686) ||| (Nat.shiftLeft 1 33113)), 0, ((Nat.shiftLeft 1 18691)), 0, ((Nat.shiftLeft 1 18691) ||| (Nat.shiftLeft 1 28890)), ((Nat.shiftLeft 1 25837) ||| (Nat.shiftLeft 1 26267)), ((Nat.shiftLeft 1 28890)), 0, 0, ((Nat.shiftLeft 1 28890)), 0, 0, ((Nat.shiftLeft 1 28890)), ((Nat.shiftLeft 1 23682)), 0, ((Nat.shiftLeft 1 18691) ||| (Nat.shiftLeft 1 28890)), ((Nat.shiftLeft 1 28977) ||| (Nat.shiftLeft 1 36760)), 0, ((Nat.shiftLeft 1 18691)), 0, 0, 0, ((Nat.shiftLeft 1 23908)), 0], [⟨(some 0), 231, 0, false, 231⟩, ⟨(some 1), 15995, 8, false, 6909⟩, ⟨(some 3), 513, 11, false, 479⟩, ⟨(some 6), 27515, 13, false, 7167⟩, ⟨(some 8), 4709, 0, true, 3387⟩], 0x200000000000400020050000001200000001000000008000a21000004000210⟩, 0⟩,
  ⟨⟨159, 0, []⟩, ⟨159, #v[((Nat.shiftLeft 1 36156)), 0, 0, ((Nat.shiftLeft 1 27635)), 0, ((Nat.shiftLeft 1 12856)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29082)), ((Nat.shiftLeft 1 27524)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12856)), 0], [⟨(some 0), 227, 11, true, 155⟩, ⟨(some 1), 15999, 9, true, 6645⟩, ⟨(some 9), 30375, 2, true, 2026⟩], 0x1000000000000000000080000800000000000000000000020000000800000002⟩, 0⟩,
  ⟨⟨160, 0, []⟩, ⟨160, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 32308)), ((Nat.shiftLeft 1 4563)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10956)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37197)), 0, 0], [⟨(some 2), 46, 0, false, 46⟩, ⟨(some 3), 507, 0, true, 389⟩, ⟨(some 7), 8105, 13, false, 5997⟩], 0x40000000000000000000000008000000000000000008001000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_6_checked : mhnbReplayRows12_6.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_6_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_6 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_6_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
