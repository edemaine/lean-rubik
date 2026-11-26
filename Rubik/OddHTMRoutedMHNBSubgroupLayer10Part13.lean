module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_13 : List RawMixedReplayRow := [
  ⟨⟨6113, 0, []⟩, ⟨6113, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10225)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37371)), 0, 0], [⟨(some 7), 26392, 15, false, 6040⟩, ⟨(some 9), 7301, 13, false, 3094⟩], 0x800000000000000000000000400000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6117, 0, []⟩, ⟨6117, #v[0, 0, 0, ((Nat.shiftLeft 1 29209)), 0, ((Nat.shiftLeft 1 27834)), 0, ((Nat.shiftLeft 1 15724) ||| (Nat.shiftLeft 1 38123)), ((Nat.shiftLeft 1 27834)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15724) ||| (Nat.shiftLeft 1 38123)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10192))], [⟨(some 3), 9639, 0, false, 9639⟩, ⟨(some 6), 20996, 10, false, 8929⟩, ⟨(some 9), 7318, 14, false, 471⟩], 0x800000000000000000001000000000000000000000801000000800002000000000⟩, 0⟩,
  ⟨⟨6119, 0, []⟩, ⟨6119, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12995)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39556)), 0, 0, 0, ((Nat.shiftLeft 1 24751)), 0, 0, 0, 0, 0], [⟨(some 2), 8882, 6, true, 356⟩, ⟨(some 8), 36275, 9, false, 7913⟩], 0x200000000080000000000000000000008000000000000000000⟩, 0⟩,
  ⟨⟨6205, 0, []⟩, ⟨6205, #v[0, ((Nat.shiftLeft 1 13567) ||| (Nat.shiftLeft 1 21321) ||| (Nat.shiftLeft 1 22049)), ((Nat.shiftLeft 1 13567)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2535)), 0, 0, 0, ((Nat.shiftLeft 1 8655)), 0, ((Nat.shiftLeft 1 8655)), ((Nat.shiftLeft 1 22049)), 0, 0, ((Nat.shiftLeft 1 2535)), 0, 0], [⟨(some 0), 6296, 6, false, 1383⟩, ⟨(some 1), 10521, 2, false, 1383⟩, ⟨(some 8), 36202, 1, true, 6205⟩], 0x20000000080100000400000000008000000000000000000000080101000⟩, 0⟩,
  ⟨⟨6232, 0, []⟩, ⟨6232, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36556)), 0, 0], [⟨(some 4), 6923, 0, false, 6923⟩], 0x100000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6239, 0, []⟩, ⟨6239, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28814)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 36127, 8, true, 5189⟩], 0x200000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6268, 0, []⟩, ⟨6268, #v[0, 0, 0, ((Nat.shiftLeft 1 7857)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 36513, 7, false, 6239⟩], 0x40000000000⟩, 0⟩,
  ⟨⟨6310, 0, []⟩, ⟨6310, #v[((Nat.shiftLeft 1 31335)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21830) ||| (Nat.shiftLeft 1 27547)), ((Nat.shiftLeft 1 4041)), 0, ((Nat.shiftLeft 1 4289)), 0, 0, ((Nat.shiftLeft 1 12224) ||| (Nat.shiftLeft 1 12955)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15570)), 0, ((Nat.shiftLeft 1 2864)), ((Nat.shiftLeft 1 12224)), 0], [⟨(some 0), 6197, 4, true, 1379⟩, ⟨(some 1), 10631, 2, true, 1379⟩, ⟨(some 3), 9535, 0, false, 9535⟩, ⟨(some 6), 21404, 6, false, 9535⟩, ⟨(some 7), 26442, 6, false, 9294⟩], 0x4000200002000000000000000c0000000040000042000000000000000000002⟩, 0⟩
]

private theorem mhnbReplayRows10_13_checked : mhnbReplayRows10_13.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_13_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_13 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_13_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
