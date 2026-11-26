module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_32 : List RawMixedReplayRow := [
  ⟨⟨2126, 0, []⟩, ⟨2126, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7910)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4895, 10, false, 2351⟩], 0x100000000000000000000000000⟩, 0⟩,
  ⟨⟨2129, 0, []⟩, ⟨2129, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38757))], [⟨(some 7), 7163, 0, false, 7163⟩], 0x200000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2156, 0, []⟩, ⟨2156, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39195))], [⟨(some 9), 32306, 2, false, 12690⟩], 0x800000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2158, 0, []⟩, ⟨2158, #v[0, 0, ((Nat.shiftLeft 1 24326) ||| (Nat.shiftLeft 1 38386) ||| (Nat.shiftLeft 1 38578)), 0, ((Nat.shiftLeft 1 11569)), ((Nat.shiftLeft 1 16854)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36173)), 0, ((Nat.shiftLeft 1 16854) ||| (Nat.shiftLeft 1 38884)), 0, 0, ((Nat.shiftLeft 1 9442)), ((Nat.shiftLeft 1 24328)), ((Nat.shiftLeft 1 16891)), 0, (decodePositions 5 0x9b6d083ac081880b938116d), ((Nat.shiftLeft 1 24328)), 0, 0], [⟨(some 0), 1709, 10, true, 1312⟩, ⟨(some 1), 17182, 14, true, 1312⟩, ⟨(some 3), 3711, 7, false, 2243⟩, ⟨(some 4), 4822, 15, true, 1422⟩, ⟨(some 8), 3310, 0, true, 946⟩, ⟨(some 9), 32308, 12, true, 12866⟩], 0x2004260008020040000000018000008000000000000001000200180000000⟩, 0⟩,
  ⟨⟨2209, 0, []⟩, ⟨2209, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 38257)), 0, ((Nat.shiftLeft 1 11347)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11427)), 0, 0, ((Nat.shiftLeft 1 3144)), 0, 0, 0], [⟨(some 1), 17569, 5, false, 5372⟩, ⟨(some 8), 2179, 13, true, 32⟩, ⟨(some 9), 31249, 5, false, 9306⟩], 0x2000000020000000000000000000000000000000100020000000000000⟩, 0⟩,
  ⟨⟨2211, 0, []⟩, ⟨2211, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8317)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 2693, 10, false, 2357⟩], 0x20000000000000000000000000000⟩, 0⟩,
  ⟨⟨2228, 0, []⟩, ⟨2228, #v[0, 0, 0, ((Nat.shiftLeft 1 31572)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 2698, 10, true, 2301⟩], 0x1000000000⟩, 0⟩,
  ⟨⟨2239, 0, []⟩, ⟨2239, #v[((Nat.shiftLeft 1 28575)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25227)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4384, 7, true, 1449⟩, ⟨(some 1), 17599, 3, true, 7412⟩], 0x20000000000000000000004⟩, 0⟩
]

private theorem mhnbReplayRows11_32_checked : mhnbReplayRows11_32.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_32_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_32 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_32_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
