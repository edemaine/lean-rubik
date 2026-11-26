module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_30 : List RawMixedReplayRow := [
  ⟨⟨2026, 0, []⟩, ⟨2026, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22536)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1838, 0, false, 1838⟩], 0x10000000000000000000000000⟩, 0⟩,
  ⟨⟨2038, 0, []⟩, ⟨2038, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4234)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23752)), 0, 0, 0, 0, 0], [⟨(some 1), 17151, 11, false, 6347⟩, ⟨(some 8), 3430, 0, true, 2026⟩], 0x100000000000000000000000000004000000000000000000000⟩, 0⟩,
  ⟨⟨2046, 0, []⟩, ⟨2046, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35253)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35253)), 0, 0, 0], [⟨(some 0), 1697, 10, true, 1432⟩], 0x20000000000000000800000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2052, 0, []⟩, ⟨2052, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 427)), 0, (decodePositions 4 0x12da62213835da04c77)], [⟨(some 1), 17268, 12, true, 1384⟩, ⟨(some 8), 3352, 0, true, 1384⟩, ⟨(some 9), 32293, 3, true, 1384⟩], 0xc08002000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2067, 0, []⟩, ⟨2067, #v[((Nat.shiftLeft 1 9959)), ((Nat.shiftLeft 1 39315)), 0, 0, ((Nat.shiftLeft 1 1702)), ((Nat.shiftLeft 1 23139)), 0, ((Nat.shiftLeft 1 3849) ||| (Nat.shiftLeft 1 23139)), 0, 0, ((Nat.shiftLeft 1 33996)), 0, 0, ((Nat.shiftLeft 1 29575)), ((Nat.shiftLeft 1 8274) ||| (Nat.shiftLeft 1 23139) ||| (Nat.shiftLeft 1 28317)), 0, ((Nat.shiftLeft 1 23139) ||| (Nat.shiftLeft 1 28317) ||| (Nat.shiftLeft 1 33996)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1795, 10, true, 955⟩, ⟨(some 2), 868, 0, false, 868⟩, ⟨(some 4), 4845, 10, false, 2373⟩, ⟨(some 5), 22251, 10, true, 5229⟩, ⟨(some 8), 3284, 0, true, 1316⟩], 0x680008a010000000100000000800001000200000100008⟩, 0⟩,
  ⟨⟨2068, 0, []⟩, ⟨2068, #v[0, ((Nat.shiftLeft 1 522) ||| (Nat.shiftLeft 1 30518)), 0, 0, ((Nat.shiftLeft 1 7256) ||| (Nat.shiftLeft 1 10408) ||| (Nat.shiftLeft 1 16884)), 0, ((Nat.shiftLeft 1 522) ||| (Nat.shiftLeft 1 7256)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 522) ||| (Nat.shiftLeft 1 5547))], [⟨(some 3), 3640, 7, false, 2248⟩, ⟨(some 6), 27244, 4, false, 2248⟩, ⟨(some 8), 3282, 0, true, 1194⟩], 0x20000000000000000000000000000000000000000000002000001000000108000⟩, 0⟩,
  ⟨⟨2069, 0, []⟩, ⟨2069, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 36827)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32399, 8, true, 6087⟩], 0x40000000000000⟩, 0⟩,
  ⟨⟨2073, 0, []⟩, ⟨2073, #v[((Nat.shiftLeft 1 31536)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31536)), 0, 0, 0, ((Nat.shiftLeft 1 843) ||| (Nat.shiftLeft 1 850)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14357)), 0], [⟨(some 4), 4832, 10, false, 3092⟩, ⟨(some 5), 22257, 10, false, 7913⟩, ⟨(some 6), 27249, 4, false, 7408⟩], 0x80000000000000000000020000000000100000000000000000000000000020⟩, 0⟩
]

private theorem mhnbReplayRows11_30_checked : mhnbReplayRows11_30.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_30_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_30 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_30_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
