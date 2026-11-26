module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_19 : List RawMixedReplayRow := [
  ⟨⟨1188, 0, []⟩, ⟨1188, #v[((Nat.shiftLeft 1 2868)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2868)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32870, 15, true, 5193⟩], 0x4000000000000000000000400⟩, 0⟩,
  ⟨⟨1191, 0, []⟩, ⟨1191, #v[0, 0, ((Nat.shiftLeft 1 2722)), 0, 0, 0, ((Nat.shiftLeft 1 1315) ||| (Nat.shiftLeft 1 19151)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19151)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1315))], [⟨(some 0), 1235, 0, false, 1235⟩, ⟨(some 1), 15591, 11, false, 1235⟩], 0x8000000000000000000000000000000004000000000000180000000000800000⟩, 0⟩,
  ⟨⟨1199, 0, []⟩, ⟨1199, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 787)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1894, 0, false, 1894⟩], 0x400000000000000000000⟩, 0⟩,
  ⟨⟨1217, 0, []⟩, ⟨1217, #v[0, 0, ((Nat.shiftLeft 1 3433)), 0, ((Nat.shiftLeft 1 26003)), 0, ((Nat.shiftLeft 1 3433)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26003)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1715) ||| (Nat.shiftLeft 1 10021) ||| (Nat.shiftLeft 1 14465)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1086, 5, true, 162⟩, ⟨(some 8), 1268, 0, false, 1268⟩, ⟨(some 9), 32885, 1, false, 2096⟩], 0x10100000000000000800000000000008000040000080000000⟩, 0⟩,
  ⟨⟨1220, 0, []⟩, ⟨1220, #v[0, ((Nat.shiftLeft 1 600)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32903, 1, false, 2097⟩], 0x200000⟩, 0⟩,
  ⟨⟨1235, 0, []⟩, ⟨1235, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 35135)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1191, 0, false, 1191⟩], 0x200000000000⟩, 0⟩,
  ⟨⟨1237, 0, []⟩, ⟨1237, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21247)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21247)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 1246, 0, false, 1246⟩], 0x80000000000000002000000000000000000000000⟩, 0⟩,
  ⟨⟨1246, 0, []⟩, ⟨1246, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25249)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15646, 11, false, 1184⟩], 0x10000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_19_checked : mhnbReplayRows11_19.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_19_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_19 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_19_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
