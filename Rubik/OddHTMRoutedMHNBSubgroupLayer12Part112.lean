module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_112 : List RawMixedReplayRow := [
  ⟨⟨6659, 0, []⟩, ⟨6659, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9704)), 0, ((Nat.shiftLeft 1 38726) ||| (Nat.shiftLeft 1 39492)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9704)), 0, 0, 0, ((Nat.shiftLeft 1 23814)), 0, ((Nat.shiftLeft 1 15192) ||| (Nat.shiftLeft 1 38726))], [⟨(some 1), 10979, 5, true, 6663⟩, ⟨(some 8), 38779, 1, false, 1954⟩, ⟨(some 9), 7012, 8, false, 1954⟩], 0x400001000000000000200000000000000c00000020000000000000000000000000⟩, 0⟩,
  ⟨⟨6663, 0, []⟩, ⟨6663, #v[((Nat.shiftLeft 1 27327)), 0, ((Nat.shiftLeft 1 38324)), 0, ((Nat.shiftLeft 1 37720)), 0, 0, 0, ((Nat.shiftLeft 1 27327)), 0, 0, ((Nat.shiftLeft 1 3587)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36758)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37720)), ((Nat.shiftLeft 1 27327)), ((Nat.shiftLeft 1 23311))], [⟨(some 0), 6683, 0, false, 6683⟩, ⟨(some 2), 5831, 0, false, 5831⟩, ⟨(some 9), 7017, 5, false, 6279⟩], 0x800020010000000000000800000000000004000000080000000000200000800008⟩, 0⟩,
  ⟨⟨6664, 0, []⟩, ⟨6664, #v[0, ((Nat.shiftLeft 1 38665)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2480) ||| (Nat.shiftLeft 1 22354)), ((Nat.shiftLeft 1 25316)), 0, 0, 0, ((Nat.shiftLeft 1 20059) ||| (Nat.shiftLeft 1 21289)), 0, 0, 0, ((Nat.shiftLeft 1 2480)), 0, ((Nat.shiftLeft 1 37662)), ((Nat.shiftLeft 1 33121)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21289) ||| (Nat.shiftLeft 1 28079))], [⟨(some 0), 6679, 8, false, 5243⟩, ⟨(some 1), 10984, 11, false, 6760⟩, ⟨(some 5), 1697, 10, true, 1432⟩, ⟨(some 9), 7018, 7, true, 5225⟩], 0x808000000000010000100000800000000808000000000800180000000000002000⟩, 0⟩,
  ⟨⟨6665, 0, []⟩, ⟨6665, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25038)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6742)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22414)), ((Nat.shiftLeft 1 3208)), 0, 0, ((Nat.shiftLeft 1 12627))], [⟨(some 0), 6678, 6, true, 2038⟩, ⟨(some 1), 10985, 11, false, 6761⟩, ⟨(some 8), 38773, 1, false, 1966⟩, ⟨(some 9), 7019, 0, false, 7019⟩], 0x4000002000080000000000000000000001000000000000020000000000000000⟩, 0⟩,
  ⟨⟨6668, 0, []⟩, ⟨6668, #v[0, 0, ((Nat.shiftLeft 1 28317)), 0, 0, 0, ((Nat.shiftLeft 1 1117)), 0, 0, ((Nat.shiftLeft 1 38952)), 0, 0, ((Nat.shiftLeft 1 31677)), ((Nat.shiftLeft 1 21154)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12565)), ((Nat.shiftLeft 1 31677)), 0, 0], [⟨(some 1), 10988, 11, false, 6764⟩, ⟨(some 4), 10025, 11, true, 7125⟩, ⟨(some 9), 7027, 0, false, 7027⟩], 0x2000200000000000000000002400000000020000010000000000100000000⟩, 0⟩,
  ⟨⟨6683, 0, []⟩, ⟨6683, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31551)), 0, 0, 0], [⟨(some 2), 5867, 0, false, 5867⟩], 0x80000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6711, 0, []⟩, ⟨6711, #v[((Nat.shiftLeft 1 9215)), ((Nat.shiftLeft 1 6055) ||| (Nat.shiftLeft 1 8747) ||| (Nat.shiftLeft 1 36874)), ((Nat.shiftLeft 1 14822) ||| (Nat.shiftLeft 1 36874)), 0, ((Nat.shiftLeft 1 18122) ||| (Nat.shiftLeft 1 33207)), ((Nat.shiftLeft 1 9215)), ((Nat.shiftLeft 1 6055) ||| (Nat.shiftLeft 1 36874)), ((Nat.shiftLeft 1 9215)), 0, ((Nat.shiftLeft 1 24515)), ((Nat.shiftLeft 1 9215)), ((Nat.shiftLeft 1 36874)), 0, 0, ((Nat.shiftLeft 1 9215)), ((Nat.shiftLeft 1 24515)), 0, 0, ((Nat.shiftLeft 1 18541)), ((Nat.shiftLeft 1 9215)), ((Nat.shiftLeft 1 9215)), ((Nat.shiftLeft 1 36869)), 0, ((Nat.shiftLeft 1 18541) ||| (Nat.shiftLeft 1 24515))], [⟨(some 2), 5782, 1, true, 859⟩, ⟨(some 4), 10054, 8, true, 7142⟩, ⟨(some 5), 1788, 10, true, 859⟩, ⟨(some 7), 26869, 6, true, 7142⟩], 0x10000100402000200000001010000000040100040000101201006000012034008⟩, 0⟩,
  ⟨⟨6755, 0, []⟩, ⟨6755, #v[0, 0, 0, ((Nat.shiftLeft 1 15996)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 6514, 7, true, 401⟩], 0x80000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_112_checked : mhnbReplayRows12_112.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_112_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_112 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_112_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
