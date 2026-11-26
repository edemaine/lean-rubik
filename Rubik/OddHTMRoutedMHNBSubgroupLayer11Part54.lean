module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_54 : List RawMixedReplayRow := [
  ⟨⟨6401, 0, []⟩, ⟨6401, #v[((Nat.shiftLeft 1 4380) ||| (Nat.shiftLeft 1 23403)), ((Nat.shiftLeft 1 34272)), ((Nat.shiftLeft 1 36576)), 0, ((Nat.shiftLeft 1 1764)), (decodePositions 8 0x1315825e48449607f1c0ebf21d33834a984d81), ((Nat.shiftLeft 1 20963)), (decodePositions 5 0x78b00f09e1a54c08a5803fa), 0, 0, 0, ((Nat.shiftLeft 1 5700)), (decodePositions 9 0x8ee00b218162c0211383c5d0748a081000d18000c0), ((Nat.shiftLeft 1 20878) ||| (Nat.shiftLeft 1 23403) ||| (Nat.shiftLeft 1 32540)), ((Nat.shiftLeft 1 20878)), (decodePositions 8 0x12c9a23d603f56056830852c0a0840d180051f), ((Nat.shiftLeft 1 39084)), ((Nat.shiftLeft 1 32428)), (decodePositions 9 0x964d10190193bc214b04227079b807de80d4e01a6e), 0, (decodePositions 6 0x358f069530c5be14638206c00717), ((Nat.shiftLeft 1 20963)), ((Nat.shiftLeft 1 35121)), (decodePositions 8 0x11eb023b803596058b00844e081000d3701a30)], [⟨(some 0), 6102, 14, false, 1303⟩, ⟨(some 1), 10718, 2, false, 1120⟩, ⟨(some 8), 36040, 8, false, 12866⟩, ⟨(some 9), 7898, 10, true, 7729⟩], 0xc0c00a0040600181200004c0c010026060080000000080d0030300200000900004⟩, 0⟩,
  ⟨⟨6405, 0, []⟩, ⟨6405, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5220)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 7911, 0, false, 7911⟩], 0x2000000000000000000000000000⟩, 0⟩,
  ⟨⟨6421, 0, []⟩, ⟨6421, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32900)), 0, 0], [⟨(some 1), 10745, 2, true, 1413⟩], 0x20000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6425, 0, []⟩, ⟨6425, #v[0, 0, ((Nat.shiftLeft 1 17290)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29889)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17412)), 0, ((Nat.shiftLeft 1 17044))], [⟨(some 4), 7021, 5, false, 6075⟩, ⟨(some 5), 1431, 0, false, 1431⟩, ⟨(some 6), 21516, 12, true, 1400⟩], 0x40000200000000000000000000000000000000100000000000000000020000000⟩, 0⟩,
  ⟨⟨6427, 0, []⟩, ⟨6427, #v[0, ((Nat.shiftLeft 1 33131)), 0, 0, ((Nat.shiftLeft 1 33266)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30995)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16283) ||| (Nat.shiftLeft 1 40053)), 0, 0], [⟨(some 9), 7861, 7, true, 6932⟩], 0x2000000000000000000000200000000000000000000000040000000200000⟩, 0⟩,
  ⟨⟨6428, 0, []⟩, ⟨6428, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36043))], [⟨(some 0), 6072, 6, false, 2211⟩], 0x4000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6431, 0, []⟩, ⟨6431, #v[0, 0, 0, ((Nat.shiftLeft 1 23403)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 1417, 8, true, 197⟩], 0x8000000000⟩, 0⟩,
  ⟨⟨6441, 0, []⟩, ⟨6441, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10981)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10762, 11, false, 2126⟩], 0x100000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_54_checked : mhnbReplayRows11_54.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_54_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_54 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_54_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
