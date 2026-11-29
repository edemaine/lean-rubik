module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_140 : List RawMixedReplayRow := [
  ⟨⟨16244, 0, []⟩, ⟨16244, #v[0, ((Nat.shiftLeft 1 9610) ||| (Nat.shiftLeft 1 18222)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9610)), 0, 0, ((Nat.shiftLeft 1 9610) ||| (Nat.shiftLeft 1 19614)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4504)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19614))], [⟨(some 0), 16416, 3, false, 404⟩, ⟨(some 1), 404, 0, false, 404⟩, ⟨(some 9), 17707, 5, true, 6392⟩], 0x4000000000000000100000000000402000002000000000000000000000202000⟩, 0⟩,
  ⟨⟨16532, 0, []⟩, ⟨16532, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3508)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3508) ||| (Nat.shiftLeft 1 13598)), 0, ((Nat.shiftLeft 1 3508)), 0], [⟨(some 0), 16128, 5, true, 308⟩, ⟨(some 1), 692, 0, true, 308⟩, ⟨(some 4), 37289, 13, true, 7169⟩], 0x10000220000000000000000000000000000000000000000100000000000000⟩, 0⟩,
  ⟨⟨17733, 0, []⟩, ⟨17733, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 386)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 386)), ((Nat.shiftLeft 1 38785)), 0, 0, ((Nat.shiftLeft 1 4545)), 0, 0, 0, 0, 0, 0], [⟨(some 2), 12715, 5, true, 8560⟩, ⟨(some 4), 37864, 13, true, 8560⟩, ⟨(some 7), 16892, 11, false, 6428⟩], 0x1000000002004000000000000002000000000000000000000⟩, 0⟩,
  ⟨⟨17900, 0, []⟩, ⟨17900, #v[0, 0, ((Nat.shiftLeft 1 13382)), 0, 0, 0, ((Nat.shiftLeft 1 31515) ||| (Nat.shiftLeft 1 32002)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13382)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13382) ||| (Nat.shiftLeft 1 16625)), 0, 0, 0, 0, 0], [⟨(some 8), 27650, 9, true, 1412⟩, ⟨(some 9), 16514, 8, true, 1412⟩], 0x18000000000000000200000000000000018000000000080000000⟩, 0⟩,
  ⟨⟨17930, 0, []⟩, ⟨17930, #v[0, 0, ((Nat.shiftLeft 1 2043)), 0, ((Nat.shiftLeft 1 19786) ||| (Nat.shiftLeft 1 23030)), 0, ((Nat.shiftLeft 1 2043)), 0, 0, ((Nat.shiftLeft 1 30948)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9409)), ((Nat.shiftLeft 1 9409)), 0, 0, ((Nat.shiftLeft 1 9409) ||| (Nat.shiftLeft 1 30948)), 0, ((Nat.shiftLeft 1 30948))], [⟨(some 2), 12413, 1, true, 7142⟩, ⟨(some 4), 37971, 6, false, 6214⟩, ⟨(some 7), 17192, 8, false, 6214⟩], 0x40000140000000200400000000000000000000100000000200012000008000000⟩, 0⟩,
  ⟨⟨17949, 0, []⟩, ⟨17949, #v[((Nat.shiftLeft 1 15165) ||| (Nat.shiftLeft 1 30964)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10768)), 0, ((Nat.shiftLeft 1 10768)), ((Nat.shiftLeft 1 5516) ||| (Nat.shiftLeft 1 19307) ||| (Nat.shiftLeft 1 30964)), 0, 0, ((Nat.shiftLeft 1 21595)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18285)), ((Nat.shiftLeft 1 15165) ||| (Nat.shiftLeft 1 30964)), ((Nat.shiftLeft 1 21595)), 0, ((Nat.shiftLeft 1 21595))], [⟨(some 0), 19753, 12, false, 1172⟩, ⟨(some 1), 2811, 10, true, 2331⟩, ⟨(some 8), 27603, 1, false, 1406⟩, ⟨(some 9), 16489, 8, false, 2588⟩], 0x400001004020040000000000000000000400000004064000010000000000000402⟩, 0⟩,
  ⟨⟨17957, 0, []⟩, ⟨17957, #v[0, 0, 0, ((Nat.shiftLeft 1 5656)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5574)), 0, 0, 0], [⟨(some 3), 32405, 13, false, 334⟩, ⟨(some 4), 37994, 1, false, 8546⟩], 0x100000000000000000000000000000000000000000000004000000000⟩, 0⟩,
  ⟨⟨17972, 0, []⟩, ⟨17972, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 29293)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20764)), 0, 0, 0, 0, 0, 0], [⟨(some 4), 38009, 1, false, 8565⟩], 0x1000000000000000000000000000000000002000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_140_checked : mhnbReplayRows12_140.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_140_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_140 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_140_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
