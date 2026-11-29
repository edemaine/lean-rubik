module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_87 : List RawMixedReplayRow := [
  ⟨⟨5345, 0, []⟩, ⟨5345, #v[0, ((Nat.shiftLeft 1 22302)), ((Nat.shiftLeft 1 9940) ||| (Nat.shiftLeft 1 20225) ||| (Nat.shiftLeft 1 33132)), 0, ((Nat.shiftLeft 1 33132)), 0, ((Nat.shiftLeft 1 22302)), 0, 0, ((Nat.shiftLeft 1 39100)), 0, ((Nat.shiftLeft 1 21057) ||| (Nat.shiftLeft 1 26739) ||| (Nat.shiftLeft 1 30172)), ((Nat.shiftLeft 1 33554)), 0, 0, ((Nat.shiftLeft 1 9940) ||| (Nat.shiftLeft 1 13563) ||| (Nat.shiftLeft 1 20225)), 0, ((Nat.shiftLeft 1 22302)), ((Nat.shiftLeft 1 30172)), 0, 0, ((Nat.shiftLeft 1 22302)), 0, 0], [⟨(some 3), 5334, 5, true, 295⟩, ⟨(some 6), 23440, 2, false, 6802⟩], 0x400000000400800002000000010020000400000000400001000004040000⟩, 0⟩,
  ⟨⟨5348, 0, []⟩, ⟨5348, #v[0, 0, ((Nat.shiftLeft 1 15068)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6925) ||| (Nat.shiftLeft 1 33544)), 0, 0, ((Nat.shiftLeft 1 15163)), 0, ((Nat.shiftLeft 1 37591)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35323))], [⟨(some 0), 5712, 3, false, 678⟩, ⟨(some 2), 5339, 0, false, 5339⟩, ⟨(some 7), 25605, 11, true, 2129⟩], 0x200000000000000008000001000000002000000000000000000000000002000000⟩, 0⟩,
  ⟨⟨5349, 0, []⟩, ⟨5349, #v[((Nat.shiftLeft 1 3457)), ((Nat.shiftLeft 1 15852) ||| (Nat.shiftLeft 1 20085) ||| (Nat.shiftLeft 1 21095)), ((Nat.shiftLeft 1 21095)), ((Nat.shiftLeft 1 30374)), ((Nat.shiftLeft 1 15852)), 0, ((Nat.shiftLeft 1 15852)), ((Nat.shiftLeft 1 559)), 0, ((Nat.shiftLeft 1 31207)), 0, ((Nat.shiftLeft 1 15852)), ((Nat.shiftLeft 1 15852)), ((Nat.shiftLeft 1 894) ||| (Nat.shiftLeft 1 15279) ||| (Nat.shiftLeft 1 30374)), ((Nat.shiftLeft 1 894) ||| (Nat.shiftLeft 1 30374)), (decodePositions 4 0xf3ce1d37035cf83dec), ((Nat.shiftLeft 1 559)), (decodePositions 4 0xf3ce1499c273a83dec), ((Nat.shiftLeft 1 21095)), ((Nat.shiftLeft 1 2487) ||| (Nat.shiftLeft 1 14554)), ((Nat.shiftLeft 1 3457) ||| (Nat.shiftLeft 1 35665)), ((Nat.shiftLeft 1 15852)), 0, ((Nat.shiftLeft 1 21095) ||| (Nat.shiftLeft 1 31207))], [⟨(some 0), 5713, 3, false, 583⟩, ⟨(some 1), 11828, 0, false, 11828⟩, ⟨(some 8), 39861, 15, false, 1991⟩, ⟨(some 9), 8709, 7, false, 1991⟩], 0x8080010060080401302400c0001102200400002000008008000020000801102400⟩, 0⟩,
  ⟨⟨5357, 0, []⟩, ⟨5357, #v[((Nat.shiftLeft 1 29733)), 0, 0, ((Nat.shiftLeft 1 29733)), 0, ((Nat.shiftLeft 1 32249)), 0, ((Nat.shiftLeft 1 29733)), 0, 0, ((Nat.shiftLeft 1 29733)), 0, 0, ((Nat.shiftLeft 1 10541)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29733)), 0, 0, ((Nat.shiftLeft 1 29733)), 0], [⟨(some 3), 5303, 15, false, 3406⟩, ⟨(some 4), 5306, 9, false, 751⟩, ⟨(some 6), 23483, 10, false, 6035⟩], 0x40000001000000000000000008000000040000001000001000002000000010⟩, 0⟩,
  ⟨⟨5362, 0, []⟩, ⟨5362, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4212)), 0, ((Nat.shiftLeft 1 15867) ||| (Nat.shiftLeft 1 34339)), ((Nat.shiftLeft 1 14284) ||| (Nat.shiftLeft 1 37426)), 0, ((Nat.shiftLeft 1 24528)), 0, 0, ((Nat.shiftLeft 1 24528)), 0, ((Nat.shiftLeft 1 3862) ||| (Nat.shiftLeft 1 37426)), 0, ((Nat.shiftLeft 1 4212)), ((Nat.shiftLeft 1 12612) ||| (Nat.shiftLeft 1 37426)), 0, 0], [⟨(some 0), 5702, 11, false, 5362⟩, ⟨(some 1), 11843, 8, false, 6785⟩, ⟨(some 2), 5387, 0, false, 5387⟩, ⟨(some 3), 5286, 5, false, 145⟩, ⟨(some 8), 39929, 0, true, 8565⟩, ⟨(some 9), 8722, 13, false, 867⟩], 0x64000000500020000000100000808808004000000000000000000000000⟩, 0⟩,
  ⟨⟨5363, 0, []⟩, ⟨5363, #v[0, ((Nat.shiftLeft 1 10264) ||| (Nat.shiftLeft 1 24820)), ((Nat.shiftLeft 1 37522)), 0, 0, 0, ((Nat.shiftLeft 1 7803) ||| (Nat.shiftLeft 1 12111)), 0, 0, ((Nat.shiftLeft 1 38968)), 0, ((Nat.shiftLeft 1 37972)), ((Nat.shiftLeft 1 4114)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8528) ||| (Nat.shiftLeft 1 37936)), ((Nat.shiftLeft 1 8528) ||| (Nat.shiftLeft 1 17665)), 0, 0, ((Nat.shiftLeft 1 10264) ||| (Nat.shiftLeft 1 18103) ||| (Nat.shiftLeft 1 28254)), 0, 0], [⟨(some 0), 5703, 11, false, 5363⟩, ⟨(some 3), 5287, 15, false, 3402⟩, ⟨(some 6), 23477, 4, false, 5223⟩, ⟨(some 8), 39928, 14, false, 6157⟩, ⟨(some 9), 8723, 13, false, 879⟩], 0x209000001201080000000000020040000100000000a000000000100040000⟩, 0⟩,
  ⟨⟨5367, 0, []⟩, ⟨5367, #v[0, 0, ((Nat.shiftLeft 1 11137)), 0, 0, ((Nat.shiftLeft 1 17612)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35660)), ((Nat.shiftLeft 1 8857))], [⟨(some 3), 5296, 15, true, 1930⟩, ⟨(some 6), 23485, 9, true, 7796⟩, ⟨(some 8), 39919, 6, false, 7676⟩], 0x400200000000000000000000000000000000000000000000000800000080000000⟩, 0⟩,
  ⟨⟨5369, 0, []⟩, ⟨5369, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32560)), 0, 0, ((Nat.shiftLeft 1 18844)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 5381, 0, true, 5331⟩], 0x80000000400000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_87_checked : mhnbReplayRows12_87.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_87_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_87 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_87_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
