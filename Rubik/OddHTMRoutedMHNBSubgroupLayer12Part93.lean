module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_93 : List RawMixedReplayRow := [
  ⟨⟨5828, 0, []⟩, ⟨5828, #v[0, ((Nat.shiftLeft 1 22046)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6675)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 36620, 1, true, 1436⟩, ⟨(some 9), 7751, 0, false, 7751⟩], 0x40000000000000000000000000000000000000200000⟩, 0⟩,
  ⟨⟨5831, 0, []⟩, ⟨5831, #v[0, 0, 0, ((Nat.shiftLeft 1 3357) ||| (Nat.shiftLeft 1 18060)), 0, ((Nat.shiftLeft 1 3357)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3357) ||| (Nat.shiftLeft 1 18946)), ((Nat.shiftLeft 1 27534)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34161)), 0, 0, ((Nat.shiftLeft 1 14306)), 0, 0], [⟨(some 3), 10030, 14, true, 1295⟩, ⟨(some 4), 6663, 0, false, 6663⟩, ⟨(some 8), 36623, 1, true, 1439⟩, ⟨(some 9), 7748, 0, false, 7748⟩], 0x20000000080000000000000000004000c0000000000000800006000000000⟩, 0⟩,
  ⟨⟨5841, 0, []⟩, ⟨5841, #v[((Nat.shiftLeft 1 28637)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27745)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33833)), 0, 0], [⟨(some 2), 9225, 3, true, 6275⟩, ⟨(some 8), 36685, 3, true, 1169⟩, ⟨(some 9), 7711, 11, true, 6079⟩], 0x2000000000000000000000000000400000000000000000000000000000008⟩, 0⟩,
  ⟨⟨5842, 0, []⟩, ⟨5842, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12595))], [⟨(some 1), 10282, 2, false, 2101⟩], 0x8000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5843, 0, []⟩, ⟨5843, #v[0, ((Nat.shiftLeft 1 21591)), ((Nat.shiftLeft 1 14868) ||| (Nat.shiftLeft 1 26744)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14868)), 0, ((Nat.shiftLeft 1 33753)), 0, 0, 0, ((Nat.shiftLeft 1 10639)), 0, ((Nat.shiftLeft 1 4943) ||| (Nat.shiftLeft 1 13233)), 0, 0, 0, ((Nat.shiftLeft 1 14868)), 0, ((Nat.shiftLeft 1 13233) ||| (Nat.shiftLeft 1 13415))], [⟨(some 8), 36688, 2, true, 6880⟩, ⟨(some 9), 7714, 7, true, 5363⟩], 0x800001000000000020000080000000000400001000000000000000000180200000⟩, 0⟩,
  ⟨⟨5847, 0, []⟩, ⟨5847, #v[0, ((Nat.shiftLeft 1 20743)), ((Nat.shiftLeft 1 10622)), 0, ((Nat.shiftLeft 1 16466) ||| (Nat.shiftLeft 1 20578)), 0, 0, ((Nat.shiftLeft 1 21326)), 0, ((Nat.shiftLeft 1 10622)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7623)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10589) ||| (Nat.shiftLeft 1 10622)), 0, 0], [⟨(some 0), 5819, 0, false, 5819⟩, ⟨(some 1), 10287, 2, true, 2027⟩, ⟨(some 3), 9975, 15, true, 1283⟩, ⟨(some 8), 36679, 3, true, 5489⟩, ⟨(some 9), 7707, 11, true, 6157⟩], 0x1010000000000000080000000000000001000000200000020400080001000⟩, 0⟩,
  ⟨⟨5854, 0, []⟩, ⟨5854, #v[((Nat.shiftLeft 1 29290)), 0, ((Nat.shiftLeft 1 39498)), ((Nat.shiftLeft 1 39942)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29290)), 0, ((Nat.shiftLeft 1 2931)), 0, ((Nat.shiftLeft 1 7433) ||| (Nat.shiftLeft 1 39942)), 0, ((Nat.shiftLeft 1 8548)), ((Nat.shiftLeft 1 2931)), ((Nat.shiftLeft 1 39498)), 0, ((Nat.shiftLeft 1 8548) ||| (Nat.shiftLeft 1 29290)), 0, 0, 0], [⟨(some 0), 5813, 4, true, 1987⟩, ⟨(some 1), 10294, 2, true, 1987⟩, ⟨(some 2), 9238, 14, false, 6950⟩, ⟨(some 7), 26010, 8, false, 17882⟩, ⟨(some 9), 7725, 11, true, 6401⟩], 0x4020000200240000000800004000008000000000000000000440000008⟩, 0⟩,
  ⟨⟨5855, 0, []⟩, ⟨5855, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22707)), 0, ((Nat.shiftLeft 1 22707)), ((Nat.shiftLeft 1 19016)), ((Nat.shiftLeft 1 4333)), ((Nat.shiftLeft 1 22707)), 0, 0, ((Nat.shiftLeft 1 22707)), 0, 0, 0, ((Nat.shiftLeft 1 6228)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 5812, 4, true, 1507⟩, ⟨(some 2), 9239, 8, true, 6231⟩, ⟨(some 7), 26011, 6, false, 7860⟩, ⟨(some 8), 36694, 8, true, 7118⟩], 0x100000000004000000020012002000000400000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_93_checked : mhnbReplayRows12_93.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_93_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_93 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_93_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
