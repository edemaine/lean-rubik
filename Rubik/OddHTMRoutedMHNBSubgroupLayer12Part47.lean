module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_47 : List RawMixedReplayRow := [
  ⟨⟨1338, 0, []⟩, ⟨1338, #v[0, 0, ((Nat.shiftLeft 1 27103)), 0, ((Nat.shiftLeft 1 25778)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1565) ||| (Nat.shiftLeft 1 12712) ||| (Nat.shiftLeft 1 35122)), 0, ((Nat.shiftLeft 1 18583) ||| (Nat.shiftLeft 1 32992)), ((Nat.shiftLeft 1 27103)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1565) ||| (Nat.shiftLeft 1 27103))], [⟨(some 0), 962, 6, false, 290⟩, ⟨(some 1), 15738, 2, false, 290⟩, ⟨(some 8), 786, 0, false, 786⟩], 0xc000000000000080100000c00000000000000000000000000020000000800000⟩, 0⟩,
  ⟨⟨1339, 0, []⟩, ⟨1339, #v[0, 0, ((Nat.shiftLeft 1 8419) ||| (Nat.shiftLeft 1 18183) ||| (Nat.shiftLeft 1 31547)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20743)), 0, 0, 0, ((Nat.shiftLeft 1 3625) ||| (Nat.shiftLeft 1 5524)), 0, 0, ((Nat.shiftLeft 1 18183) ||| (Nat.shiftLeft 1 31547)), 0, 0, 0, 0, 0], [⟨(some 0), 963, 0, false, 963⟩, ⟨(some 3), 4411, 12, false, 924⟩, ⟨(some 6), 26521, 1, true, 1158⟩, ⟨(some 9), 33001, 12, false, 2523⟩], 0x2080000080000000000004000000000000000000000004800000⟩, 0⟩,
  ⟨⟨1340, 0, []⟩, ⟨1340, #v[0, ((Nat.shiftLeft 1 9000) ||| (Nat.shiftLeft 1 28314)), 0, 0, ((Nat.shiftLeft 1 9000)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6444) ||| (Nat.shiftLeft 1 9000) ||| (Nat.shiftLeft 1 28314)), ((Nat.shiftLeft 1 2353) ||| (Nat.shiftLeft 1 26845) ||| (Nat.shiftLeft 1 36241)), ((Nat.shiftLeft 1 28314) ||| (Nat.shiftLeft 1 37379)), ((Nat.shiftLeft 1 21510) ||| (Nat.shiftLeft 1 28314)), ((Nat.shiftLeft 1 34101)), 0, ((Nat.shiftLeft 1 2859) ||| (Nat.shiftLeft 1 9000) ||| (Nat.shiftLeft 1 28314)), ((Nat.shiftLeft 1 17597)), ((Nat.shiftLeft 1 28314)), ((Nat.shiftLeft 1 37379)), 0, 0, ((Nat.shiftLeft 1 9333)), ((Nat.shiftLeft 1 17597)), ((Nat.shiftLeft 1 28314) ||| (Nat.shiftLeft 1 36588))], [⟨(some 0), 960, 6, false, 50⟩, ⟨(some 1), 15740, 11, true, 788⟩, ⟨(some 2), 3737, 0, true, 2301⟩, ⟨(some 4), 2036, 0, false, 2036⟩, ⟨(some 7), 6368, 1, true, 867⟩, ⟨(some 9), 33002, 1, false, 2810⟩], 0x1840080000000008020082080020040400c480060000000000000800000006000⟩, 0⟩,
  ⟨⟨1341, 0, []⟩, ⟨1341, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15022)), 0, 0, 0], [⟨(some 9), 33003, 15, false, 2126⟩], 0x4000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1343, 0, []⟩, ⟨1343, #v[0, 0, 0, ((Nat.shiftLeft 1 20255)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 21481, 1, true, 1182⟩], 0x8000000000⟩, 0⟩,
  ⟨⟨1345, 0, []⟩, ⟨1345, #v[((Nat.shiftLeft 1 37973)), ((Nat.shiftLeft 1 37612)), 0, 0, ((Nat.shiftLeft 1 16777)), ((Nat.shiftLeft 1 37973)), 0, 0, 0, ((Nat.shiftLeft 1 16777)), ((Nat.shiftLeft 1 28495)), 0, 0, 0, ((Nat.shiftLeft 1 37973)), ((Nat.shiftLeft 1 37612)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16777)), ((Nat.shiftLeft 1 11525)), ((Nat.shiftLeft 1 16777))], [⟨(some 2), 3744, 10, false, 1224⟩, ⟨(some 4), 1963, 3, false, 1357⟩, ⟨(some 5), 21539, 2, true, 6215⟩, ⟨(some 7), 6479, 9, false, 5927⟩], 0x40100100000000000000004040000000000080100000000000402000000010008⟩, 0⟩,
  ⟨⟨1346, 0, []⟩, ⟨1346, #v[((Nat.shiftLeft 1 4679)), ((Nat.shiftLeft 1 29706)), 0, ((Nat.shiftLeft 1 24147) ||| (Nat.shiftLeft 1 30725)), ((Nat.shiftLeft 1 441) ||| (Nat.shiftLeft 1 8193)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25057)), 0, 0, ((Nat.shiftLeft 1 8193)), ((Nat.shiftLeft 1 11688)), 0, ((Nat.shiftLeft 1 8193)), ((Nat.shiftLeft 1 4679) ||| (Nat.shiftLeft 1 30135)), 0], [⟨(some 0), 1074, 12, true, 882⟩, ⟨(some 1), 15746, 11, false, 1170⟩, ⟨(some 8), 752, 0, false, 752⟩, ⟨(some 9), 33116, 1, false, 7868⟩], 0x808020008000100000080000000000000000000000000000000680000200002⟩, 0⟩,
  ⟨⟨1347, 0, []⟩, ⟨1347, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16997)), 0, ((Nat.shiftLeft 1 9639)), 0, 0, 0], [⟨(some 2), 3748, 10, false, 1228⟩, ⟨(some 4), 1965, 0, false, 1965⟩], 0x80000800000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_47_checked : mhnbReplayRows12_47.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_47_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_47 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_47_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
