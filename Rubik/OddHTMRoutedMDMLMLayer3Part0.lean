module

public import Rubik.OddHTMRoutedMDMLMLayer2
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows3_0 : List RawMixedReplayRow := [
  ⟨⟨0, 0, []⟩,
    ⟨0, rawLanesWithFallback 0 0 #v[((Nat.shiftLeft 1 0)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 0, 0, false, 0⟩], 0x1⟩,
    0⟩,
  ⟨⟨28, 0, []⟩,
    ⟨28, rawLanesWithFallback 28 0 #v[0, ((Nat.shiftLeft 1 72)), 0, 0, ((Nat.shiftLeft 1 72)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 165, 0, false, 165⟩, ⟨(some 5), 22378, 7, false, 165⟩], 0x4000000010000⟩,
    0⟩,
  ⟨⟨150, 0, []⟩,
    ⟨150, rawLanesWithFallback 150 0 #v[((Nat.shiftLeft 1 434) ||| (Nat.shiftLeft 1 33122)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 233, 11, true, 165⟩, ⟨(some 1), 15990, 9, true, 165⟩], 0x6⟩,
    0⟩,
  ⟨⟨288, 0, []⟩,
    ⟨288, rawLanesWithFallback 288 0 #v[((Nat.shiftLeft 1 122) ||| (Nat.shiftLeft 1 5042)), ((Nat.shiftLeft 1 2)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 692, 0, true, 308⟩, ⟨(some 1), 16128, 5, true, 308⟩, ⟨(some 3), 308, 0, false, 308⟩, ⟨(some 6), 27648, 5, false, 308⟩], 0x2000000000000008006⟩,
    0⟩,
  ⟨⟨299, 0, []⟩,
    ⟨299, rawLanesWithFallback 299 0 #v[0, ((Nat.shiftLeft 1 459)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 308, 0, false, 308⟩], 0x10000⟩,
    0⟩,
  ⟨⟨448, 0, []⟩,
    ⟨448, rawLanesWithFallback 448 0 #v[0, ((Nat.shiftLeft 1 556)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 429, 11, false, 165⟩], 0x10000⟩,
    0⟩,
  ⟨⟨1050, 0, []⟩,
    ⟨1050, rawLanesWithFallback 1050 0 #v[0, 0, 0, ((Nat.shiftLeft 1 843)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15250)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1370, 4, true, 308⟩, ⟨(some 1), 15450, 2, true, 308⟩], 0x1000000000000000000000000000000400000000⟩,
    0⟩,
  ⟨⟨1386, 0, []⟩,
    ⟨1386, rawLanesWithFallback 1386 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 845)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6488)), 0], [⟨(some 3), 4388, 7, false, 2252⟩, ⟨(some 6), 26568, 4, false, 2252⟩], 0x200000000000000000000000000000000000000000000000800000000000000⟩,
    0⟩,
  ⟨⟨1891, 0, []⟩,
    ⟨1891, rawLanesWithFallback 1891 0 #v[0, 0, 0, ((Nat.shiftLeft 1 3411)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1971, 4, true, 165⟩], 0x400000000⟩,
    0⟩,
  ⟨⟨1978, 0, []⟩,
    ⟨1978, rawLanesWithFallback 1978 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3533)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4388, 7, false, 2252⟩], 0x1000000000000000⟩,
    0⟩,
  ⟨⟨2232, 0, []⟩,
    ⟨2232, rawLanesWithFallback 2232 0 #v[0, 0, (decodePositions 4 0x4ec001680000300001), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4388, 7, false, 2252⟩, ⟨(some 1), 17592, 6, false, 2252⟩, ⟨(some 8), 2252, 0, false, 2252⟩, ⟨(some 9), 31272, 3, false, 2252⟩], 0x181800000⟩,
    0⟩,
  ⟨⟨2587, 0, []⟩,
    ⟨2587, rawLanesWithFallback 2587 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1971)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4875, 10, false, 165⟩], 0x400000000⟩,
    0⟩,
  ⟨⟨3094, 0, []⟩,
    ⟨3094, rawLanesWithFallback 3094 0 #v[0, 0, 0, ((Nat.shiftLeft 1 4035)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 3773, 10, true, 165⟩], 0x400000000⟩,
    0⟩,
  ⟨⟨5996, 0, []⟩,
    ⟨5996, rawLanesWithFallback 5996 0 #v[0, ((Nat.shiftLeft 1 21347)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 8657, 13, false, 165⟩], 0x4000⟩,
    0⟩,
  ⟨⟨6405, 0, []⟩,
    ⟨6405, rawLanesWithFallback 6405 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 21088)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9406, 7, true, 165⟩], 0x1000000000000⟩,
    0⟩,
  ⟨⟨6987, 0, []⟩,
    ⟨6987, rawLanesWithFallback 6987 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 23723)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 9406, 7, true, 165⟩], 0x2000000000000⟩,
    0⟩,
  ⟨⟨7169, 0, []⟩,
    ⟨7169, rawLanesWithFallback 7169 0 #v[0, ((Nat.shiftLeft 1 23171)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 8657, 13, false, 165⟩], 0x8000⟩,
    0⟩,
  ⟨⟨8143, 0, []⟩,
    ⟨8143, rawLanesWithFallback 8143 0 #v[((Nat.shiftLeft 1 24232)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 8143, 0, false, 8143⟩], 0x1⟩,
    0⟩,
  ⟨⟨8152, 0, []⟩,
    ⟨8152, rawLanesWithFallback 8152 0 #v[0, ((Nat.shiftLeft 1 24233)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24233)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 7941, 1, true, 165⟩, ⟨(some 9), 8143, 0, false, 8143⟩], 0x400000000000000000000000000000004000⟩,
    0⟩,
  ⟨⟨8204, 0, []⟩,
    ⟨8204, rawLanesWithFallback 8204 0 #v[0, ((Nat.shiftLeft 1 24063)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24063)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 8174, 15, false, 165⟩, ⟨(some 5), 429, 11, false, 165⟩], 0x20000000000000000000000000000020000⟩,
    0⟩,
  ⟨⟨9639, 0, []⟩,
    ⟨9639, rawLanesWithFallback 9639 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21924) ||| (Nat.shiftLeft 1 37372)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 35557, 2, true, 165⟩, ⟨(some 9), 9406, 7, true, 165⟩], 0x60000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨13979, 0, []⟩,
    ⟨13979, rawLanesWithFallback 13979 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29980) ||| (Nat.shiftLeft 1 32916)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 34848, 2, false, 15860⟩, ⟨(some 8), 13928, 6, false, 165⟩], 0x20800000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨15860, 0, []⟩,
    ⟨15860, rawLanesWithFallback 15860 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 15860, 0, false, 15860⟩], 0x20000000000000000000⟩,
    0⟩,
  ⟨⟨16148, 0, []⟩,
    ⟨16148, rawLanesWithFallback 16148 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 129) ||| (Nat.shiftLeft 1 5049)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15964) ||| (Nat.shiftLeft 1 15972)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 16512, 3, false, 308⟩, ⟨(some 3), 34848, 2, false, 15860⟩, ⟨(some 6), 15860, 0, false, 15860⟩, ⟨(some 8), 26162, 6, false, 308⟩], 0x21000000000000000000000001040000000000000000000⟩,
    0⟩,
  ⟨⟨16532, 0, []⟩,
    ⟨16532, rawLanesWithFallback 16532 0 #v[0, ((Nat.shiftLeft 1 5171)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5171)), ((Nat.shiftLeft 1 131) ||| (Nat.shiftLeft 1 5051)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 16128, 5, true, 308⟩, ⟨(some 1), 692, 0, true, 308⟩, ⟨(some 3), 34580, 1, false, 308⟩, ⟨(some 6), 16512, 3, false, 308⟩], 0xc2000000000000008000⟩,
    0⟩,
  ⟨⟨17612, 0, []⟩,
    ⟨17612, rawLanesWithFallback 17612 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 16696)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1447) ||| (Nat.shiftLeft 1 10087)), 0, 0, ((Nat.shiftLeft 1 16696)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 20088, 5, false, 2252⟩, ⟨(some 3), 32642, 6, true, 308⟩, ⟨(some 8), 28032, 0, false, 28032⟩, ⟨(some 9), 15860, 0, false, 15860⟩], 0x10000002010000000000020000000000000⟩,
    0⟩,
  ⟨⟨20108, 0, []⟩,
    ⟨20108, rawLanesWithFallback 20108 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x5a0c0b40413b3805a7), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 17592, 6, false, 2252⟩, ⟨(some 1), 4388, 7, false, 2252⟩, ⟨(some 8), 25820, 1, false, 2252⟩, ⟨(some 9), 20088, 5, false, 2252⟩], 0xc0c000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨28032, 0, []⟩,
    ⟨28032, rawLanesWithFallback 28032 0 #v[((Nat.shiftLeft 1 5176)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 28032, 0, false, 28032⟩], 0x1⟩,
    0⟩
]

theorem mdmlmPhaseRows3_0_checked : mdmlmPhaseRows3_0.all (fun row => row.check mdmlmPhaseLayer2) = true := by
  decide +kernel

theorem mdmlmPhaseRows3_0_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows3_0 c).Sound 3 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer2_sound mdmlmPhaseRows3_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
