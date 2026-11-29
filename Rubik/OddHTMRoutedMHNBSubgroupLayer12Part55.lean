module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_55 : List RawMixedReplayRow := [
  ⟨⟨1481, 0, []⟩, ⟨1481, #v[0, ((Nat.shiftLeft 1 17424)), 0, 0, ((Nat.shiftLeft 1 38126)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1287)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4466, 10, false, 1266⟩, ⟨(some 8), 2916, 7, true, 1465⟩], 0x400000000000000000002000000010000⟩, 0⟩,
  ⟨⟨1484, 0, []⟩, ⟨1484, #v[0, (decodePositions 5 0x89910dde814d48244080331), 0, 0, ((Nat.shiftLeft 1 32154) ||| (Nat.shiftLeft 1 35217)), 0, ((Nat.shiftLeft 1 34676)), 0, 0, ((Nat.shiftLeft 1 17555) ||| (Nat.shiftLeft 1 19890)), 0, ((Nat.shiftLeft 1 2964)), ((Nat.shiftLeft 1 17555)), 0, 0, ((Nat.shiftLeft 1 3121) ||| (Nat.shiftLeft 1 4896)), 0, ((Nat.shiftLeft 1 35217)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1536, 4, true, 3⟩, ⟨(some 1), 16724, 11, false, 6188⟩, ⟨(some 8), 2912, 9, true, 1236⟩, ⟨(some 9), 31964, 13, true, 7148⟩], 0x20000080400000004400000020000000080040200000201000⟩, 0⟩,
  ⟨⟨1485, 0, []⟩, ⟨1485, #v[0, ((Nat.shiftLeft 1 25763) ||| (Nat.shiftLeft 1 36804)), 0, 0, ((Nat.shiftLeft 1 24869) ||| (Nat.shiftLeft 1 36804)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30527)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36804)), 0, 0, ((Nat.shiftLeft 1 31569)), 0, ((Nat.shiftLeft 1 30527) ||| (Nat.shiftLeft 1 36804))], [⟨(some 0), 1537, 10, false, 37⟩, ⟨(some 4), 4479, 10, false, 1965⟩, ⟨(some 5), 21669, 7, false, 909⟩, ⟨(some 8), 2913, 10, false, 2267⟩], 0x404000200000008000000000000000000040000000000000000022000000110000⟩, 0⟩,
  ⟨⟨1487, 0, []⟩, ⟨1487, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18665)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 16727, 9, false, 6177⟩], 0x400000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1503, 0, []⟩, ⟨1503, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 27197)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5865)), 0, 0, 0, 0, 0, 0], [⟨(some 1), 16743, 11, false, 6035⟩, ⟨(some 4), 4494, 10, false, 1220⟩], 0x1000000000000000000000000000000000000400000000000⟩, 0⟩,
  ⟨⟨1507, 0, []⟩, ⟨1507, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4008)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 2891, 13, true, 83⟩], 0x400000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1521, 0, []⟩, ⟨1521, #v[0, 0, ((Nat.shiftLeft 1 10120) ||| (Nat.shiftLeft 1 11750) ||| (Nat.shiftLeft 1 40285)), 0, ((Nat.shiftLeft 1 39072)), 0, ((Nat.shiftLeft 1 10120)), 0, 0, ((Nat.shiftLeft 1 8981)), 0, ((Nat.shiftLeft 1 23309)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1679)), 0, 0, (decodePositions 4 0x13aba262803f3380697), 0, ((Nat.shiftLeft 1 23309) ||| (Nat.shiftLeft 1 38921))], [⟨(some 0), 1500, 6, false, 852⟩, ⟨(some 1), 16761, 5, false, 5927⟩, ⟨(some 8), 2969, 7, true, 2219⟩, ⟨(some 9), 32001, 12, false, 7137⟩], 0x404003010000000100000000000000000400001000000008000000200181000000⟩, 0⟩,
  ⟨⟨1524, 0, []⟩, ⟨1524, #v[0, ((Nat.shiftLeft 1 3363) ||| (Nat.shiftLeft 1 23133) ||| (Nat.shiftLeft 1 32822)), ((Nat.shiftLeft 1 20296) ||| (Nat.shiftLeft 1 28069)), 0, 0, 0, ((Nat.shiftLeft 1 32822) ||| (Nat.shiftLeft 1 32828)), 0, 0, 0, 0, 0, (decodePositions 4 0xe1381b69414a700d23), 0, 0, 0, 0, (decodePositions 6 0x36d285a5d0a31213d2014a700d23), 0, 0, 0, (decodePositions 5 0x9d040eb681867428c48294e), 0, 0], [⟨(some 0), 1497, 0, false, 1497⟩, ⟨(some 1), 16764, 9, false, 1497⟩, ⟨(some 8), 2973, 7, false, 1497⟩, ⟨(some 9), 32004, 12, false, 1497⟩], 0x3010000000030200000000000206000000000000010100000000080302000⟩, 0⟩
]

private theorem mhnbReplayRows12_55_checked : mhnbReplayRows12_55.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_55_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_55 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_55_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
