module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_18 : List RawMixedReplayRow := [
  ⟨⟨8598, 0, []⟩, ⟨8598, #v[0, 0, 0, ((Nat.shiftLeft 1 29490)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 13647, 12, true, 6405⟩], 0x800000000⟩, 0⟩,
  ⟨⟨8909, 0, []⟩, ⟨8909, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29740)), 0, 0], [⟨(some 4), 6020, 1, true, 884⟩], 0x100000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨8929, 0, []⟩, ⟨8929, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30565)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 13983, 6, false, 6405⟩], 0x400000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨9286, 0, []⟩, ⟨9286, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13687)), 0, 0, 0, 0], [⟨(some 9), 5740, 5, false, 1495⟩], 0x8000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨9294, 0, []⟩, ⟨9294, #v[((Nat.shiftLeft 1 24566) ||| (Nat.shiftLeft 1 30191)), ((Nat.shiftLeft 1 9258)), 0, ((Nat.shiftLeft 1 16125)), 0, 0, ((Nat.shiftLeft 1 36598)), 0, ((Nat.shiftLeft 1 14214) ||| (Nat.shiftLeft 1 19638) ||| (Nat.shiftLeft 1 26236)), 0, (decodePositions 4 0x1361c22588363b86ae9), 0, 0, ((Nat.shiftLeft 1 14214)), ((Nat.shiftLeft 1 2401)), ((Nat.shiftLeft 1 30181) ||| (Nat.shiftLeft 1 35183)), (decodePositions 6 0x4afe875ef0c0e20fbf41f5883449), ((Nat.shiftLeft 1 492)), ((Nat.shiftLeft 1 4173) ||| (Nat.shiftLeft 1 9258) ||| (Nat.shiftLeft 1 30181)), ((Nat.shiftLeft 1 3690) ||| (Nat.shiftLeft 1 19134) ||| (Nat.shiftLeft 1 27767)), ((Nat.shiftLeft 1 30191)), ((Nat.shiftLeft 1 492)), ((Nat.shiftLeft 1 13803) ||| (Nat.shiftLeft 1 29364)), ((Nat.shiftLeft 1 28286))], [⟨(some 0), 8249, 2, false, 7169⟩, ⟨(some 1), 14351, 4, false, 7169⟩, ⟨(some 3), 6542, 6, false, 1291⟩, ⟨(some 5), 4284, 0, true, 2076⟩, ⟨(some 6), 24386, 10, false, 9294⟩, ⟨(some 8), 39367, 1, false, 1111⟩, ⟨(some 9), 5698, 5, false, 1111⟩], 0x100212002000848120020680880008000000018000520000080000000400002202⟩, 0⟩,
  ⟨⟨9535, 0, []⟩, ⟨9535, #v[((Nat.shiftLeft 1 35063)), 0, 0, ((Nat.shiftLeft 1 20943) ||| (Nat.shiftLeft 1 35063)), ((Nat.shiftLeft 1 12959) ||| (Nat.shiftLeft 1 21290)), 0, 0, 0, ((Nat.shiftLeft 1 12795)), ((Nat.shiftLeft 1 14180)), 0, 0, 0, ((Nat.shiftLeft 1 20943) ||| (Nat.shiftLeft 1 33495)), 0, 0, ((Nat.shiftLeft 1 29197) ||| (Nat.shiftLeft 1 33679) ||| (Nat.shiftLeft 1 37547)), ((Nat.shiftLeft 1 31193)), 0, 0, 0, ((Nat.shiftLeft 1 20935)), ((Nat.shiftLeft 1 15755) ||| (Nat.shiftLeft 1 35063)), 0], [⟨(some 0), 7408, 0, false, 7408⟩, ⟨(some 2), 6542, 6, false, 1291⟩, ⟨(some 3), 6310, 0, false, 6310⟩, ⟨(some 4), 9294, 0, false, 9294⟩, ⟨(some 5), 4555, 10, false, 1291⟩, ⟨(some 6), 24629, 9, false, 6310⟩, ⟨(some 7), 29665, 9, false, 9294⟩], 0x120100000000000112000000008000000000100800000000004004000000020⟩, 0⟩,
  ⟨⟨11540, 0, []⟩, ⟨11540, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1112))], [⟨(some 9), 22103, 4, true, 7408⟩], 0x800000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨11661, 0, []⟩, ⟨11661, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23433))], [⟨(some 3), 39472, 5, false, 11828⟩], 0x20000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_18_checked : mhnbReplayRows10_18.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_18_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_18 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_18_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
