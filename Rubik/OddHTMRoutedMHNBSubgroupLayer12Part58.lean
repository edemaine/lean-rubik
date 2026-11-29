module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_58 : List RawMixedReplayRow := [
  ⟨⟨1847, 0, []⟩, ⟨1847, #v[0, ((Nat.shiftLeft 1 33967)), ((Nat.shiftLeft 1 30722)), 0, (decodePositions 5 0x89191095e1e008372486a99), ((Nat.shiftLeft 1 20407) ||| (Nat.shiftLeft 1 35063) ||| (Nat.shiftLeft 1 35880)), 0, ((Nat.shiftLeft 1 20407) ||| (Nat.shiftLeft 1 35063)), 0, ((Nat.shiftLeft 1 30722)), ((Nat.shiftLeft 1 20407) ||| (Nat.shiftLeft 1 35880)), 0, ((Nat.shiftLeft 1 35097)), ((Nat.shiftLeft 1 32331) ||| (Nat.shiftLeft 1 35530) ||| (Nat.shiftLeft 1 35880)), ((Nat.shiftLeft 1 27046)), ((Nat.shiftLeft 1 35097)), 0, ((Nat.shiftLeft 1 25583)), 0, 0, 0, ((Nat.shiftLeft 1 30722) ||| (Nat.shiftLeft 1 34353) ||| (Nat.shiftLeft 1 35097)), 0, 0], [⟨(some 0), 2020, 4, false, 131⟩, ⟨(some 1), 16963, 11, false, 6147⟩, ⟨(some 8), 3035, 10, false, 2723⟩, ⟨(some 9), 32107, 12, false, 6944⟩], 0x3000000000010000080100301002001001000008080020260600080200000⟩, 0⟩,
  ⟨⟨1855, 0, []⟩, ⟨1855, #v[0, 0, ((Nat.shiftLeft 1 16916) ||| (Nat.shiftLeft 1 27601)), ((Nat.shiftLeft 1 19939)), (decodePositions 4 0x1216a1af44210a02c28), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21074) ||| (Nat.shiftLeft 1 33700)), 0, 0, 0], [⟨(some 0), 2008, 0, false, 2008⟩, ⟨(some 1), 16927, 5, true, 5187⟩, ⟨(some 8), 3023, 0, false, 3023⟩, ⟨(some 9), 32065, 5, false, 9268⟩], 0x4020000000000000000000000000000000000000000060480100800000⟩, 0⟩,
  ⟨⟨1859, 0, []⟩, ⟨1859, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 682) ||| (Nat.shiftLeft 1 14646)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36889)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14108)), ((Nat.shiftLeft 1 24207)), 0, 0], [⟨(some 0), 2007, 0, false, 2007⟩, ⟨(some 8), 3019, 10, true, 2022⟩, ⟨(some 9), 32069, 7, true, 6160⟩], 0x1002000000000000000000000000004000000000000020000000000000000⟩, 0⟩,
  ⟨⟨1861, 0, []⟩, ⟨1861, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28539)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 1170, 0, false, 1170⟩], 0x200000000000000000⟩, 0⟩,
  ⟨⟨1863, 0, []⟩, ⟨1863, #v[0, 0, 0, ((Nat.shiftLeft 1 27067)), 0, ((Nat.shiftLeft 1 19103)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12731)), 0, 0, ((Nat.shiftLeft 1 36286)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 2003, 0, false, 2003⟩, ⟨(some 1), 16935, 11, false, 5795⟩, ⟨(some 8), 3014, 10, false, 1950⟩], 0x20000000001000000000000000000010000000800000000⟩, 0⟩,
  ⟨⟨1867, 0, []⟩, ⟨1867, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34258)), 0, 0, 0, ((Nat.shiftLeft 1 34258)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34258))], [⟨(some 3), 4064, 10, false, 1135⟩, ⟨(some 6), 27071, 3, false, 5919⟩], 0x100000000000000000000010000000000020000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1871, 0, []⟩, ⟨1871, #v[0, 0, ((Nat.shiftLeft 1 19570)), ((Nat.shiftLeft 1 9956)), ((Nat.shiftLeft 1 19570)), 0, ((Nat.shiftLeft 1 17802)), 0, ((Nat.shiftLeft 1 9956)), ((Nat.shiftLeft 1 19570)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19570)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19570)), 0, 0], [⟨(some 0), 1996, 10, false, 160⟩, ⟨(some 1), 16943, 11, false, 5793⟩, ⟨(some 8), 3007, 0, true, 2287⟩], 0x20000000000000000800000000000000020020000100000440001000000⟩, 0⟩,
  ⟨⟨1884, 0, []⟩, ⟨1884, #v[((Nat.shiftLeft 1 7157) ||| (Nat.shiftLeft 1 17287)), (decodePositions 8 0x12a2c1f58c3df404b860669405f1006d6807b5), ((Nat.shiftLeft 1 19334)), ((Nat.shiftLeft 1 7048)), (decodePositions 4 0xfac61cff008d280dad), ((Nat.shiftLeft 1 7157)), (decodePositions 4 0x12a2c12e1808d280dad), 0, ((Nat.shiftLeft 1 7157)), (decodePositions 6 0x3c3504b86077d60aa8c0be201064), 0, ((Nat.shiftLeft 1 19334)), (decodePositions 4 0xfac61cff0305200dad), ((Nat.shiftLeft 1 7157)), 0, ((Nat.shiftLeft 1 3852) ||| (Nat.shiftLeft 1 19334) ||| (Nat.shiftLeft 1 32099)), 0, (decodePositions 5 0x96390e8f61cff027e584b86), ((Nat.shiftLeft 1 3852) ||| (Nat.shiftLeft 1 19334) ||| (Nat.shiftLeft 1 32099)), ((Nat.shiftLeft 1 7157)), ((Nat.shiftLeft 1 7157)), (decodePositions 6 0x4b1c891a10e7f813f2c131a00f0c), ((Nat.shiftLeft 1 7157)), (decodePositions 7 0x258e425c303beb0554605f1008d281064)], [⟨(some 1), 17000, 9, false, 1977⟩, ⟨(some 3), 3976, 10, true, 2068⟩, ⟨(some 4), 4747, 10, true, 2036⟩, ⟨(some 5), 21794, 9, false, 1184⟩, ⟨(some 6), 27072, 4, true, 2068⟩, ⟨(some 8), 3093, 10, true, 1895⟩, ⟨(some 9), 32126, 6, true, 1895⟩], 0x52010048040080240080005200002041010000008020001a00106100400424a030⟩, 0⟩
]

private theorem mhnbReplayRows12_58_checked : mhnbReplayRows12_58.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_58_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_58 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_58_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
