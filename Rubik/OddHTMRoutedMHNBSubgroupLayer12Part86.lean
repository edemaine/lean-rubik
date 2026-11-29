module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_86 : List RawMixedReplayRow := [
  ⟨⟨5265, 0, []⟩, ⟨5265, #v[((Nat.shiftLeft 1 2525) ||| (Nat.shiftLeft 1 6077)), 0, 0, ((Nat.shiftLeft 1 6371)), 0, ((Nat.shiftLeft 1 21176)), 0, ((Nat.shiftLeft 1 30152) ||| (Nat.shiftLeft 1 33397)), ((Nat.shiftLeft 1 33397)), 0, ((Nat.shiftLeft 1 2259)), 0, 0, ((Nat.shiftLeft 1 6371)), 0, 0, ((Nat.shiftLeft 1 2525) ||| (Nat.shiftLeft 1 6261)), 0, 0, ((Nat.shiftLeft 1 2259) ||| (Nat.shiftLeft 1 6371)), ((Nat.shiftLeft 1 2259) ||| (Nat.shiftLeft 1 6371) ||| (Nat.shiftLeft 1 21176)), 0, ((Nat.shiftLeft 1 2259)), 0], [⟨(some 0), 5196, 9, true, 1471⟩, ⟨(some 2), 5050, 13, false, 123⟩, ⟨(some 3), 5601, 0, true, 5231⟩, ⟨(some 5), 2379, 10, true, 2333⟩, ⟨(some 7), 25419, 8, false, 1237⟩], 0x40000182200000004200000080000000040000080300000400001000000012⟩, 0⟩,
  ⟨⟨5271, 0, []⟩, ⟨5271, #v[((Nat.shiftLeft 1 34063)), 0, ((Nat.shiftLeft 1 22505)), 0, 0, ((Nat.shiftLeft 1 2211)), 0, 0, 0, 0, ((Nat.shiftLeft 1 12617) ||| (Nat.shiftLeft 1 31834) ||| (Nat.shiftLeft 1 37086)), ((Nat.shiftLeft 1 21686)), ((Nat.shiftLeft 1 2526)), ((Nat.shiftLeft 1 20353)), ((Nat.shiftLeft 1 20353) ||| (Nat.shiftLeft 1 25431) ||| (Nat.shiftLeft 1 31737)), 0, ((Nat.shiftLeft 1 2211) ||| (Nat.shiftLeft 1 31737)), ((Nat.shiftLeft 1 22505)), 0, 0, ((Nat.shiftLeft 1 20353) ||| (Nat.shiftLeft 1 26390)), 0, ((Nat.shiftLeft 1 20353)), 0], [⟨(some 0), 5195, 0, false, 5195⟩, ⟨(some 1), 11631, 3, false, 6640⟩, ⟨(some 4), 5734, 0, true, 5362⟩, ⟨(some 5), 2389, 12, true, 955⟩, ⟨(some 6), 23269, 2, false, 5195⟩], 0x80000200000001002400018020040040280000000000000200000008000002⟩, 0⟩,
  ⟨⟨5329, 0, []⟩, ⟨5329, #v[0, 0, ((Nat.shiftLeft 1 11463)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12271)), 0, 0, ((Nat.shiftLeft 1 12271)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11463)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12271))], [⟨(some 1), 11815, 5, true, 5345⟩, ⟨(some 3), 5349, 0, false, 5349⟩, ⟨(some 6), 23431, 5, false, 5349⟩], 0x20000000000000000200000000000080000000400000000000000000001000000⟩, 0⟩,
  ⟨⟨5331, 0, []⟩, ⟨5331, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18944)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32183)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 2553, 10, false, 1187⟩], 0x8000000000000000000000001000000000000000000⟩, 0⟩,
  ⟨⟨5333, 0, []⟩, ⟨5333, #v[0, 0, ((Nat.shiftLeft 1 7637)), 0, 0, ((Nat.shiftLeft 1 28297)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5275)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1771)), 0, ((Nat.shiftLeft 1 15467)), 0, 0], [⟨(some 0), 5734, 0, true, 5362⟩, ⟨(some 2), 5340, 6, false, 824⟩, ⟨(some 4), 5337, 0, false, 5337⟩, ⟨(some 5), 2555, 10, false, 1163⟩], 0x100000400000000000000001000000000000000000000400000010000000⟩, 0⟩,
  ⟨⟨5335, 0, []⟩, ⟨5335, #v[((Nat.shiftLeft 1 2289)), ((Nat.shiftLeft 1 22843)), ((Nat.shiftLeft 1 24926)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21428)), ((Nat.shiftLeft 1 24926) ||| (Nat.shiftLeft 1 36315)), 0, ((Nat.shiftLeft 1 2289)), ((Nat.shiftLeft 1 29942)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5728, 0, true, 5440⟩, ⟨(some 1), 11809, 5, true, 5344⟩, ⟨(some 2), 5330, 9, true, 1009⟩, ⟨(some 4), 5346, 5, true, 1009⟩, ⟨(some 8), 39847, 15, false, 3404⟩], 0x4000800006010000000000000000000000000900002⟩, 0⟩,
  ⟨⟨5339, 0, []⟩, ⟨5339, #v[0, 0, ((Nat.shiftLeft 1 719)), ((Nat.shiftLeft 1 38827)), 0, 0, ((Nat.shiftLeft 1 23353)), 0, 0, ((Nat.shiftLeft 1 9777)), ((Nat.shiftLeft 1 12624) ||| (Nat.shiftLeft 1 38827)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14759)), 0, ((Nat.shiftLeft 1 4860)), 0, ((Nat.shiftLeft 1 9777)), 0, 0], [⟨(some 0), 5727, 11, true, 5511⟩, ⟨(some 1), 11813, 10, true, 5877⟩], 0x10000080000200000000000000000010010000000100000000801000000⟩, 0⟩,
  ⟨⟨5344, 0, []⟩, ⟨5344, #v[0, ((Nat.shiftLeft 1 29794) ||| (Nat.shiftLeft 1 33768)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17037)), ((Nat.shiftLeft 1 17037)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19900)), 0], [⟨(some 0), 5719, 3, false, 5623⟩, ⟨(some 2), 5346, 5, true, 1009⟩, ⟨(some 5), 2561, 10, false, 1859⟩, ⟨(some 7), 25601, 2, false, 1859⟩], 0x400000000000000000000000801000000000000000000000000000000024000⟩, 0⟩
]

private theorem mhnbReplayRows12_86_checked : mhnbReplayRows12_86.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_86_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_86 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_86_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
