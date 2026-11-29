module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_125 : List RawMixedReplayRow := [
  ⟨⟨7671, 0, []⟩, ⟨7671, #v[0, 0, ((Nat.shiftLeft 1 2737)), 0, 0, 0, ((Nat.shiftLeft 1 39758)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21226) ||| (Nat.shiftLeft 1 39758)), 0, ((Nat.shiftLeft 1 27151)), 0, 0, 0, ((Nat.shiftLeft 1 5983)), 0, ((Nat.shiftLeft 1 21226))], [⟨(some 0), 9875, 14, true, 7655⟩, ⟨(some 1), 12713, 6, true, 6185⟩, ⟨(some 8), 37601, 13, false, 6933⟩], 0x8000010000000000200040800000000000000000000008000000000001000000⟩, 0⟩,
  ⟨⟨7675, 0, []⟩, ⟨7675, #v[((Nat.shiftLeft 1 29477) ||| (Nat.shiftLeft 1 39835)), ((Nat.shiftLeft 1 25771)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7101)), 0, 0, 0, 0, ((Nat.shiftLeft 1 39835)), 0, ((Nat.shiftLeft 1 9475)), 0, ((Nat.shiftLeft 1 9475)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9475))], [⟨(some 2), 7568, 6, false, 335⟩, ⟨(some 4), 7653, 0, false, 7653⟩, ⟨(some 5), 3355, 0, true, 1117⟩, ⟨(some 7), 28439, 11, false, 7737⟩], 0x80000000000000000400008000010000000000000400000000000000000080040⟩, 0⟩,
  ⟨⟨7676, 0, []⟩, ⟨7676, #v[0, ((Nat.shiftLeft 1 30812)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1741)), ((Nat.shiftLeft 1 31553)), 0, 0, 0, 0, 0], [⟨(some 2), 7570, 14, true, 1357⟩, ⟨(some 3), 7621, 9, true, 6919⟩, ⟨(some 6), 20517, 2, true, 1863⟩], 0x2000800000000000000000000000000000000000000000004000⟩, 0⟩,
  ⟨⟨7677, 0, []⟩, ⟨7677, #v[((Nat.shiftLeft 1 5090) ||| (Nat.shiftLeft 1 35467)), 0, 0, ((Nat.shiftLeft 1 29370) ||| (Nat.shiftLeft 1 34782)), 0, 0, 0, ((Nat.shiftLeft 1 4831) ||| (Nat.shiftLeft 1 27007)), ((Nat.shiftLeft 1 27089)), ((Nat.shiftLeft 1 18922)), ((Nat.shiftLeft 1 5301) ||| (Nat.shiftLeft 1 25154) ||| (Nat.shiftLeft 1 25997)), ((Nat.shiftLeft 1 14419) ||| (Nat.shiftLeft 1 18922) ||| (Nat.shiftLeft 1 29218)), ((Nat.shiftLeft 1 14419)), 0, ((Nat.shiftLeft 1 33798) ||| (Nat.shiftLeft 1 35467)), 0, ((Nat.shiftLeft 1 27089)), 0, ((Nat.shiftLeft 1 28865)), ((Nat.shiftLeft 1 25154)), 0, 0, ((Nat.shiftLeft 1 4831)), 0], [⟨(some 8), 37593, 8, false, 6087⟩, ⟨(some 9), 6234, 5, false, 1165⟩], 0x100000000800800004000018000040080180200400c0000000000c0000000400⟩, 0⟩,
  ⟨⟨7679, 0, []⟩, ⟨7679, #v[0, ((Nat.shiftLeft 1 28070)), 0, ((Nat.shiftLeft 1 8964) ||| (Nat.shiftLeft 1 29195)), 0, 0, 0, ((Nat.shiftLeft 1 31116)), ((Nat.shiftLeft 1 23900)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16000)), 0, ((Nat.shiftLeft 1 19344)), ((Nat.shiftLeft 1 7045)), ((Nat.shiftLeft 1 16359) ||| (Nat.shiftLeft 1 31116)), ((Nat.shiftLeft 1 29195)), 0, ((Nat.shiftLeft 1 2859) ||| (Nat.shiftLeft 1 31116)), ((Nat.shiftLeft 1 2598))], [⟨(some 0), 9868, 14, true, 5491⟩, ⟨(some 1), 12707, 6, true, 6155⟩, ⟨(some 8), 37595, 13, false, 6927⟩], 0x40180000400c0100200040000000000000000000040080000000000800002000⟩, 0⟩,
  ⟨⟨7729, 0, []⟩, ⟨7729, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 16560)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 3409, 4, true, 202⟩], 0x4000000000000⟩, 0⟩,
  ⟨⟨7737, 0, []⟩, ⟨7737, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6168)), 0, 0, 0, 0, 0], [⟨(some 0), 9804, 11, true, 9028⟩], 0x80000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7748, 0, []⟩, ⟨7748, #v[0, 0, ((Nat.shiftLeft 1 21098)), 0, ((Nat.shiftLeft 1 34974)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10584)), 0, ((Nat.shiftLeft 1 18617)), 0, 0, 0, 0], [⟨(some 1), 12790, 7, false, 5831⟩, ⟨(some 2), 7857, 14, false, 7677⟩, ⟨(some 7), 28605, 11, false, 7677⟩], 0x80008000000000000000000000000000000000000800002000000⟩, 0⟩
]

private theorem mhnbReplayRows12_125_checked : mhnbReplayRows12_125.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_125_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_125 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_125_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
