module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_38 : List RawMixedReplayRow := [
  ⟨⟨1169, 0, []⟩, ⟨1169, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7761)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1254, 0, false, 1254⟩], 0x10000000000000000000000000⟩, 0⟩,
  ⟨⟨1170, 0, []⟩, ⟨1170, #v[0, 0, 0, ((Nat.shiftLeft 1 19454)), 0, 0, 0, ((Nat.shiftLeft 1 17965) ||| (Nat.shiftLeft 1 19192) ||| (Nat.shiftLeft 1 21077)), ((Nat.shiftLeft 1 22086)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19454)), 0, 0, 0, ((Nat.shiftLeft 1 15528)), 0, 0, 0, 0, 0], [⟨(some 0), 1250, 4, true, 190⟩, ⟨(some 1), 15570, 11, false, 1346⟩, ⟨(some 8), 929, 0, false, 929⟩, ⟨(some 9), 32854, 12, false, 7868⟩], 0x8000000000001000000000000004004040000000000800000000⟩, 0⟩,
  ⟨⟨1171, 0, []⟩, ⟨1171, #v[0, 0, ((Nat.shiftLeft 1 19872) ||| (Nat.shiftLeft 1 22550)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15571, 11, false, 1347⟩, ⟨(some 8), 928, 0, false, 928⟩], 0x81000000⟩, 0⟩,
  ⟨⟨1172, 0, []⟩, ⟨1172, #v[((Nat.shiftLeft 1 6698)), 0, 0, ((Nat.shiftLeft 1 8850)), 0, ((Nat.shiftLeft 1 6698)), 0, 0, 0, ((Nat.shiftLeft 1 24718)), 0, ((Nat.shiftLeft 1 13331)), 0, ((Nat.shiftLeft 1 8850)), 0, 0, ((Nat.shiftLeft 1 39429)), ((Nat.shiftLeft 1 13331)), 0, ((Nat.shiftLeft 1 8850) ||| (Nat.shiftLeft 1 23910)), 0, 0, 0, 0], [⟨(some 0), 1248, 10, false, 146⟩, ⟨(some 1), 15572, 11, false, 1364⟩, ⟨(some 5), 20973, 4, true, 6421⟩, ⟨(some 8), 925, 0, false, 925⟩], 0x40010000200000001000400000200000000000200000400000002⟩, 0⟩,
  ⟨⟨1173, 0, []⟩, ⟨1173, #v[0, 0, ((Nat.shiftLeft 1 2101)), 0, 0, ((Nat.shiftLeft 1 845) ||| (Nat.shiftLeft 1 2555)), 0, ((Nat.shiftLeft 1 845) ||| (Nat.shiftLeft 1 34148)), ((Nat.shiftLeft 1 35841)), 0, 0, ((Nat.shiftLeft 1 24306) ||| (Nat.shiftLeft 1 24974) ||| (Nat.shiftLeft 1 27845)), ((Nat.shiftLeft 1 8449)), 0, 0, ((Nat.shiftLeft 1 3517) ||| (Nat.shiftLeft 1 24974)), ((Nat.shiftLeft 1 2555)), 0, ((Nat.shiftLeft 1 36683)), 0, 0, 0, ((Nat.shiftLeft 1 5144) ||| (Nat.shiftLeft 1 8630) ||| (Nat.shiftLeft 1 35841)), 0], [⟨(some 0), 1249, 4, true, 188⟩, ⟨(some 1), 15573, 11, false, 1365⟩, ⟨(some 3), 4688, 15, true, 766⟩, ⟨(some 4), 1864, 10, false, 1817⟩, ⟨(some 5), 20972, 4, true, 9306⟩, ⟨(some 6), 26372, 13, false, 12956⟩, ⟨(some 7), 6093, 0, false, 6093⟩, ⟨(some 8), 924, 0, false, 924⟩], 0x100000000008000002050000000010260000000200880001000000000800000⟩, 0⟩,
  ⟨⟨1174, 0, []⟩, ⟨1174, #v[((Nat.shiftLeft 1 37787)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7918)), ((Nat.shiftLeft 1 37787)), ((Nat.shiftLeft 1 23794)), ((Nat.shiftLeft 1 21849)), ((Nat.shiftLeft 1 23794)), ((Nat.shiftLeft 1 31478) ||| (Nat.shiftLeft 1 31546)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33721))], [⟨(some 2), 4079, 10, true, 3047⟩, ⟨(some 4), 1863, 0, false, 1863⟩, ⟨(some 5), 20970, 3, false, 1170⟩], 0x80000000000000000402001008020020000000000000000000000000000000020⟩, 0⟩,
  ⟨⟨1183, 0, []⟩, ⟨1183, #v[0, (decodePositions 4 0x10ad01c86c11770011b), ((Nat.shiftLeft 1 12265) ||| (Nat.shiftLeft 1 33422)), 0, ((Nat.shiftLeft 1 15190) ||| (Nat.shiftLeft 1 38273) ||| (Nat.shiftLeft 1 39689)), 0, (decodePositions 6 0x3a1b068f809cd00bfa411770011b), 0, 0, (decodePositions 4 0x1051c1d914390d86ac4), ((Nat.shiftLeft 1 15718)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19003) ||| (Nat.shiftLeft 1 20072)), 0, ((Nat.shiftLeft 1 12265)), 0, 0, 0, ((Nat.shiftLeft 1 33422)), 0, ((Nat.shiftLeft 1 11379))], [⟨(some 0), 1240, 0, false, 1240⟩, ⟨(some 1), 15583, 11, false, 1231⟩, ⟨(some 8), 863, 0, false, 863⟩, ⟨(some 9), 32857, 6, true, 7650⟩], 0x8000010000000000200000400000000000012030000000180020600001803000⟩, 0⟩,
  ⟨⟨1184, 0, []⟩, ⟨1184, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23309)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3976, 10, true, 2068⟩], 0x40000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_38_checked : mhnbReplayRows12_38.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_38_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_38 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_38_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
