module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_15 : List RawMixedReplayRow := [
  ⟨⟨446, 0, []⟩, ⟨446, #v[((Nat.shiftLeft 1 21381)), 0, 0, ((Nat.shiftLeft 1 19988)), 0, ((Nat.shiftLeft 1 19988) ||| (Nat.shiftLeft 1 26515)), 0, 0, ((Nat.shiftLeft 1 26515)), 0, ((Nat.shiftLeft 1 21381)), 0, 0, ((Nat.shiftLeft 1 544)), 0, 0, ((Nat.shiftLeft 1 21381)), 0, 0, ((Nat.shiftLeft 1 544)), ((Nat.shiftLeft 1 19988)), 0, ((Nat.shiftLeft 1 13960) ||| (Nat.shiftLeft 1 19988) ||| (Nat.shiftLeft 1 21381)), 0], [⟨(some 4), 431, 11, false, 153⟩, ⟨(some 5), 22644, 6, false, 2267⟩, ⟨(some 7), 8244, 9, true, 2695⟩, ⟨(some 9), 30684, 11, true, 1108⟩], 0x1480000200800000040000000010000001000000400000001000004000000400⟩, 0⟩,
  ⟨⟨447, 0, []⟩, ⟨447, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3864)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 27807, 5, false, 7671⟩], 0x8000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨448, 0, []⟩, ⟨448, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20834)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34424)), 0], [⟨(some 0), 535, 11, false, 343⟩], 0x8000000000000000000000000000000000000020000000000000000000000⟩, 0⟩,
  ⟨⟨449, 0, []⟩, ⟨449, #v[0, 0, ((Nat.shiftLeft 1 15292)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15292)), 0, 0, ((Nat.shiftLeft 1 5439) ||| (Nat.shiftLeft 1 15292) ||| (Nat.shiftLeft 1 25339)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 428, 11, false, 164⟩], 0x20000000100000000000000000008000000⟩, 0⟩,
  ⟨⟨451, 0, []⟩, ⟨451, #v[((Nat.shiftLeft 1 35735)), 0, 0, ((Nat.shiftLeft 1 21430)), 0, ((Nat.shiftLeft 1 35735)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21430)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 420, 11, false, 148⟩], 0x10000000000000000000001000004000000020⟩, 0⟩,
  ⟨⟨454, 0, []⟩, ⟨454, #v[(decodePositions 4 0x10d3410a701db100b34), 0, 0, ((Nat.shiftLeft 1 17052)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17052) ||| (Nat.shiftLeft 1 34458)), ((Nat.shiftLeft 1 17052) ||| (Nat.shiftLeft 1 34458)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34458)), 0, 0, 0], [⟨(some 1), 16294, 3, false, 6068⟩, ⟨(some 2), 479, 0, false, 479⟩, ⟨(some 7), 8250, 2, false, 7874⟩, ⟨(some 8), 4535, 10, false, 2711⟩], 0x100000000000000004108200000000000000000000000000080000020c⟩, 0⟩,
  ⟨⟨455, 0, []⟩, ⟨455, #v[0, ((Nat.shiftLeft 1 37855)), 0, 0, ((Nat.shiftLeft 1 19217) ||| (Nat.shiftLeft 1 21649)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13464)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37855)), ((Nat.shiftLeft 1 9390)), 0, 0, 0, 0, 0], [⟨(some 1), 16295, 3, false, 6165⟩, ⟨(some 8), 4534, 0, true, 2722⟩, ⟨(some 9), 30691, 11, true, 1229⟩], 0x110000000000000004000000000000000000060000000100000⟩, 0⟩,
  ⟨⟨468, 0, []⟩, ⟨468, #v[0, 0, ((Nat.shiftLeft 1 10685)), 0, 0, ((Nat.shiftLeft 1 27446) ||| (Nat.shiftLeft 1 34323)), 0, 0, ((Nat.shiftLeft 1 25697)), 0, 0, 0, ((Nat.shiftLeft 1 10685)), ((Nat.shiftLeft 1 14137)), 0, 0, 0, 0, ((Nat.shiftLeft 1 31855)), ((Nat.shiftLeft 1 25697)), 0, ((Nat.shiftLeft 1 29183)), 0, 0], [⟨(some 0), 513, 11, false, 479⟩, ⟨(some 1), 16308, 15, false, 8908⟩, ⟨(some 8), 4552, 10, true, 1817⟩], 0x20000048000000000000002002000000000020000010100000000800000⟩, 0⟩
]

private theorem mhnbReplayRows12_15_checked : mhnbReplayRows12_15.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_15_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_15 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_15_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
