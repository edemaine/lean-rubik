module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_29 : List RawMixedReplayRow := [
  ⟨⟨1991, 0, []⟩, ⟨1991, #v[((Nat.shiftLeft 1 141)), 0, 0, ((Nat.shiftLeft 1 141)), 0, ((Nat.shiftLeft 1 141)), 0, ((Nat.shiftLeft 1 141)), 0, 0, ((Nat.shiftLeft 1 141)), 0, 0, ((Nat.shiftLeft 1 141)), ((Nat.shiftLeft 1 141)), 0, 0, 0, 0, ((Nat.shiftLeft 1 141)), 0, 0, 0, 0], [⟨(some 2), 1375, 0, false, 1375⟩, ⟨(some 4), 4383, 10, false, 1487⟩], 0x400000000000008010000000020000000100001000001000000008⟩, 0⟩,
  ⟨⟨1999, 0, []⟩, ⟨1999, #v[0, 0, ((Nat.shiftLeft 1 27236)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38635)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1864, 10, false, 1817⟩, ⟨(some 9), 32193, 8, false, 8819⟩], 0x2000000000000000000000000100000000⟩, 0⟩,
  ⟨⟨2002, 0, []⟩, ⟨2002, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19196)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17050, 7, false, 5392⟩], 0x800000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2003, 0, []⟩, ⟨2003, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15502)), 0, 0, 0], [⟨(some 7), 7036, 4, true, 952⟩], 0x1000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2007, 0, []⟩, ⟨2007, #v[0, ((Nat.shiftLeft 1 7841)), ((Nat.shiftLeft 1 23647)), 0, 0, 0, ((Nat.shiftLeft 1 7841)), 0, 0, ((Nat.shiftLeft 1 7841)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7599) ||| (Nat.shiftLeft 1 7841)), 0, 0], [⟨(some 5), 22153, 12, true, 1279⟩, ⟨(some 7), 7041, 5, false, 5967⟩, ⟨(some 8), 3455, 10, true, 3447⟩], 0x1800000000000000000000000000000000800000004000000000010080000⟩, 0⟩,
  ⟨⟨2008, 0, []⟩, ⟨2008, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38835)), 0, 0, ((Nat.shiftLeft 1 37242)), 0, 0, 0], [⟨(some 1), 17056, 11, false, 5872⟩, ⟨(some 8), 3451, 10, true, 1999⟩], 0x40000010000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2015, 0, []⟩, ⟨2015, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 28977)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12735)), 0, 0, 0, 0], [⟨(some 1), 17063, 11, false, 5865⟩], 0x80000000000000000000000000000000000000000400000000000⟩, 0⟩,
  ⟨⟨2025, 0, []⟩, ⟨2025, #v[0, 0, ((Nat.shiftLeft 1 7830)), 0, ((Nat.shiftLeft 1 10942)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4401, 13, false, 2217⟩, ⟨(some 5), 22197, 4, true, 5919⟩], 0x2000010000000⟩, 0⟩
]

private theorem mhnbReplayRows11_29_checked : mhnbReplayRows11_29.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_29_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_29 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_29_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
