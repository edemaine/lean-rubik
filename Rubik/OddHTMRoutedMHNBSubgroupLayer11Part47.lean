module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_47 : List RawMixedReplayRow := [
  ⟨⟨5873, 0, []⟩, ⟨5873, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22412)), 0, 0], [⟨(some 7), 26032, 6, true, 6420⟩], 0x800000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5877, 0, []⟩, ⟨5877, #v[((Nat.shiftLeft 1 34904)), ((Nat.shiftLeft 1 25695)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6919)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9136, 15, false, 1817⟩, ⟨(some 8), 36704, 8, false, 5877⟩], 0x100000000000000100200⟩, 0⟩,
  ⟨⟨5889, 0, []⟩, ⟨5889, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 33753)), ((Nat.shiftLeft 1 35120)), ((Nat.shiftLeft 1 22754) ||| (Nat.shiftLeft 1 24935) ||| (Nat.shiftLeft 1 33753)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33753)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35120)), 0, 0, ((Nat.shiftLeft 1 28711) ||| (Nat.shiftLeft 1 29371)), 0], [⟨(some 0), 5892, 3, true, 1449⟩, ⟨(some 1), 10089, 1, true, 1449⟩, ⟨(some 8), 36476, 1, false, 19244⟩], 0x18000004000000000000000000004000000000000000190000400000000000⟩, 0⟩,
  ⟨⟨5897, 0, []⟩, ⟨5897, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6279)), 0, 0, 0, 0, 0], [⟨(some 9), 7397, 0, false, 7397⟩], 0x10000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5903, 0, []⟩, ⟨5903, #v[((Nat.shiftLeft 1 6350) ||| (Nat.shiftLeft 1 19358)), ((Nat.shiftLeft 1 7658)), (decodePositions 6 0x476f87e150f3621cdec34c881151), (decodePositions 16 0xf02819f102f1385e040b71a148d021be0379b06e7e0d6e41ac20319f053980a43c13ea00794), ((Nat.shiftLeft 1 21049) ||| (Nat.shiftLeft 1 32277)), (decodePositions 5 0x82e50c78417d1424cb80489), ((Nat.shiftLeft 1 7658) ||| (Nat.shiftLeft 1 29563)), ((Nat.shiftLeft 1 1161) ||| (Nat.shiftLeft 1 2129) ||| (Nat.shiftLeft 1 12333)), ((Nat.shiftLeft 1 12965) ||| (Nat.shiftLeft 1 24389)), (decodePositions 5 0x7e3f0f4421cdec1aa201dea), (decodePositions 5 0x778b0be8a1711425cf032a5), 0, ((Nat.shiftLeft 1 7418)), (decodePositions 14 0x47c2078140cf8817810291a0437c06b920d6e41ac20319f05a5a09f500efd80794), (decodePositions 12 0xf02819f102f1385234086f80de6c1b9f835b90633e0c0b417b6829cc), (decodePositions 4 0x11ce81e88434c883544), (decodePositions 6 0x3e8e86a850d2f217d1417f482d31), (decodePositions 4 0xfc2a1a6442cf505239), (decodePositions 8 0xf9cc1e6c436ab038250702c073e80c9c81151), (decodePositions 4 0x132ec18f082fa28439a), ((Nat.shiftLeft 1 2129) ||| (Nat.shiftLeft 1 8986)), ((Nat.shiftLeft 1 7418) ||| (Nat.shiftLeft 1 32277)), (decodePositions 15 0x252143eda878140d51019f102f1385b8d0a46810df01b9f835b90633e0bdb414e601dfb), (decodePositions 4 0xf442151c41aa201dea)], [⟨(some 0), 5884, 5, false, 1449⟩, ⟨(some 1), 10103, 1, false, 1449⟩, ⟨(some 2), 8726, 9, false, 883⟩, ⟨(some 3), 9950, 8, true, 6310⟩, ⟨(some 4), 7094, 8, true, 5854⟩, ⟨(some 5), 883, 0, false, 883⟩, ⟨(some 6), 21067, 1, true, 6310⟩, ⟨(some 7), 26059, 1, true, 5854⟩, ⟨(some 8), 36463, 3, false, 7412⟩, ⟨(some 9), 7412, 0, false, 7412⟩], 0x841899022201d092103068c5097993004000522900601501016800c89c88020008⟩, 0⟩,
  ⟨⟨5913, 0, []⟩, ⟨5913, #v[((Nat.shiftLeft 1 26185)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26185)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 36386, 3, false, 19122⟩], 0x80000000000000000000000000000000000000200⟩, 0⟩,
  ⟨⟨5921, 0, []⟩, ⟨5921, #v[0, 0, ((Nat.shiftLeft 1 14720)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 26104, 1, true, 6040⟩], 0x40000000⟩, 0⟩,
  ⟨⟨5924, 0, []⟩, ⟨5924, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13079)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10124, 11, false, 1820⟩], 0x400000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_47_checked : mhnbReplayRows11_47.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_47_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_47 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_47_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
