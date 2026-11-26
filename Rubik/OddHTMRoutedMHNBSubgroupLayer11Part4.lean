module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_4 : List RawMixedReplayRow := [
  ⟨⟨167, 0, []⟩, ⟨167, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10279)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 220, 4, true, 37⟩], 0x100000000000000⟩, 0⟩,
  ⟨⟨170, 0, []⟩, ⟨170, #v[0, ((Nat.shiftLeft 1 16064)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 16010, 9, true, 981⟩], 0x2000⟩, 0⟩,
  ⟨⟨171, 0, []⟩, ⟨171, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25755))], [⟨(some 0), 211, 11, true, 197⟩], 0x4000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨184, 0, []⟩, ⟨184, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 29369) ||| (Nat.shiftLeft 1 35229)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3523)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 536, 11, false, 358⟩, ⟨(some 9), 30425, 2, true, 1281⟩], 0x800000000000000000041000000000000⟩, 0⟩,
  ⟨⟨185, 0, []⟩, ⟨185, #v[0, 0, ((Nat.shiftLeft 1 6594)), 0, ((Nat.shiftLeft 1 1333)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 198, 0, false, 198⟩, ⟨(some 9), 30424, 2, true, 1282⟩], 0x200100000000⟩, 0⟩,
  ⟨⟨198, 0, []⟩, ⟨198, #v[((Nat.shiftLeft 1 3096)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3096) ||| (Nat.shiftLeft 1 12488)), 0, ((Nat.shiftLeft 1 3096)), ((Nat.shiftLeft 1 29533)), ((Nat.shiftLeft 1 15485)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15485)), 0, ((Nat.shiftLeft 1 3096)), 0, ((Nat.shiftLeft 1 23408) ||| (Nat.shiftLeft 1 39506)), 0], [⟨(some 0), 185, 0, false, 185⟩, ⟨(some 2), 102, 0, false, 102⟩, ⟨(some 4), 703, 11, false, 199⟩, ⟨(some 7), 8112, 8, false, 2647⟩], 0x420000080000080000000000000002040400000280000000000000000000008⟩, 0⟩,
  ⟨⟨199, 0, []⟩, ⟨199, #v[0, 0, ((Nat.shiftLeft 1 13668) ||| (Nat.shiftLeft 1 28479)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28996)), 0, ((Nat.shiftLeft 1 9671))], [⟨(some 0), 184, 0, false, 184⟩, ⟨(some 9), 30441, 11, true, 873⟩], 0x4000010000000000000000000000000000000000000000000000000100800000⟩, 0⟩,
  ⟨⟨215, 0, []⟩, ⟨215, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6664)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4774, 10, false, 2614⟩], 0x200000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_4_checked : mhnbReplayRows11_4.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_4_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_4 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_4_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
