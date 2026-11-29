module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_119 : List RawMixedReplayRow := [
  ⟨⟨7048, 0, []⟩, ⟨7048, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18493)), 0, 0, ((Nat.shiftLeft 1 18493)), 0, 0, ((Nat.shiftLeft 1 26124)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8287)), 0, ((Nat.shiftLeft 1 18541)), 0, ((Nat.shiftLeft 1 8287)), 0, 0], [⟨(some 0), 6895, 5, true, 5195⟩, ⟨(some 1), 11368, 7, false, 6640⟩, ⟨(some 5), 1997, 10, false, 185⟩], 0x10000800000100000000000004000000020000000100000000000000000⟩, 0⟩,
  ⟨⟨7049, 0, []⟩, ⟨7049, #v[0, 0, 0, ((Nat.shiftLeft 1 37031)), 0, ((Nat.shiftLeft 1 32527)), 0, ((Nat.shiftLeft 1 335)), ((Nat.shiftLeft 1 29202)), 0, ((Nat.shiftLeft 1 38245)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6894, 5, true, 155⟩, ⟨(some 8), 38730, 12, false, 5383⟩, ⟨(some 9), 6641, 0, false, 6641⟩], 0x1000000028000020000040000000000⟩, 0⟩,
  ⟨⟨7064, 0, []⟩, ⟨7064, #v[0, ((Nat.shiftLeft 1 128)), ((Nat.shiftLeft 1 14653)), ((Nat.shiftLeft 1 23035)), ((Nat.shiftLeft 1 17705)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20214)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20448))], [⟨(some 2), 6368, 1, true, 867⟩, ⟨(some 4), 9440, 7, false, 2036⟩, ⟨(some 7), 27218, 4, true, 867⟩, ⟨(some 9), 6703, 3, false, 5271⟩], 0x10000000000000000000000000000000010000000000000000010004100004000⟩, 0⟩,
  ⟨⟨7106, 0, []⟩, ⟨7106, #v[0, 0, 0, ((Nat.shiftLeft 1 849)), ((Nat.shiftLeft 1 9208)), 0, 0, ((Nat.shiftLeft 1 30598)), 0, 0, 0, ((Nat.shiftLeft 1 21747)), 0, 0, 0, ((Nat.shiftLeft 1 10883)), ((Nat.shiftLeft 1 30598)), ((Nat.shiftLeft 1 22534)), ((Nat.shiftLeft 1 15275)), 0, 0, ((Nat.shiftLeft 1 21747)), 0, ((Nat.shiftLeft 1 21747))], [⟨(some 2), 5909, 9, false, 5879⟩, ⟨(some 7), 27296, 11, false, 12574⟩], 0x10000800000004000410001000000000200000000000100000000801000000000⟩, 0⟩,
  ⟨⟨7107, 0, []⟩, ⟨7107, #v[0, ((Nat.shiftLeft 1 21986)), 0, ((Nat.shiftLeft 1 33435)), 0, 0, ((Nat.shiftLeft 1 38224)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 673)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13256)), 0, 0, 0, ((Nat.shiftLeft 1 40134))], [⟨(some 0), 6835, 12, false, 2001⟩, ⟨(some 1), 11427, 11, false, 6931⟩, ⟨(some 4), 9885, 7, false, 7769⟩, ⟨(some 8), 38564, 4, false, 8815⟩], 0x400000000000400000000000000000002000000000000000100000004000002000⟩, 0⟩,
  ⟨⟨7111, 0, []⟩, ⟨7111, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 90)), 0], [⟨(some 9), 7184, 8, false, 5795⟩], 0x1000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7115, 0, []⟩, ⟨7115, #v[((Nat.shiftLeft 1 13394)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15875)), 0, 0, ((Nat.shiftLeft 1 15875)), 0, 0, 0, ((Nat.shiftLeft 1 10199) ||| (Nat.shiftLeft 1 19007)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6831, 15, false, 6645⟩, ⟨(some 3), 8674, 7, false, 1318⟩, ⟨(some 4), 9871, 7, false, 6356⟩], 0x3000000000002000000010000000000000000000000010⟩, 0⟩,
  ⟨⟨7118, 0, []⟩, ⟨7118, #v[0, 0, ((Nat.shiftLeft 1 19311)), 0, ((Nat.shiftLeft 1 18062)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7570)), 0, 0, ((Nat.shiftLeft 1 20027)), 0, 0, ((Nat.shiftLeft 1 25324)), 0, 0, 0, ((Nat.shiftLeft 1 8213) ||| (Nat.shiftLeft 1 19059)), ((Nat.shiftLeft 1 33143))], [⟨(some 4), 9881, 14, true, 6215⟩, ⟨(some 5), 2102, 10, false, 2078⟩], 0x80080000000000800000004000000020000000000000000000004000008000000⟩, 0⟩
]

private theorem mhnbReplayRows12_119_checked : mhnbReplayRows12_119.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_119_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_119 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_119_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
