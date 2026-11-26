module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_17 : List RawMixedReplayRow := [
  ⟨⟨1111, 0, []⟩, ⟨1111, #v[0, ((Nat.shiftLeft 1 7831)), ((Nat.shiftLeft 1 30410) ||| (Nat.shiftLeft 1 30796) ||| (Nat.shiftLeft 1 32752)), ((Nat.shiftLeft 1 7763) ||| (Nat.shiftLeft 1 37749)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37749)), ((Nat.shiftLeft 1 2097)), (decodePositions 8 0x12c3224dd4340c85cf50b0b6135b0115801e53), 0, ((Nat.shiftLeft 1 7831) ||| (Nat.shiftLeft 1 18730)), 0, ((Nat.shiftLeft 1 7763) ||| (Nat.shiftLeft 1 20249) ||| (Nat.shiftLeft 1 27660)), ((Nat.shiftLeft 1 7831)), ((Nat.shiftLeft 1 37749)), 0, ((Nat.shiftLeft 1 3840) ||| (Nat.shiftLeft 1 10394)), ((Nat.shiftLeft 1 6492) ||| (Nat.shiftLeft 1 7763) ||| (Nat.shiftLeft 1 20249)), 0, 0, ((Nat.shiftLeft 1 8880) ||| (Nat.shiftLeft 1 23041) ||| (Nat.shiftLeft 1 23797)), 0], [⟨(some 0), 1312, 0, false, 1312⟩, ⟨(some 1), 15511, 11, false, 1111⟩, ⟨(some 2), 3996, 9, false, 2604⟩, ⟨(some 3), 4724, 10, false, 2587⟩, ⟨(some 4), 1828, 0, false, 1828⟩, ⟨(some 5), 20929, 9, false, 5378⟩, ⟨(some 6), 26329, 4, true, 1978⟩, ⟨(some 8), 883, 0, false, 883⟩], 0x300000000c40800002000412800002000980080400000000000004081801000⟩, 0⟩,
  ⟨⟨1117, 0, []⟩, ⟨1117, #v[((Nat.shiftLeft 1 20638)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32823, 4, false, 6273⟩], 0x400⟩, 0⟩,
  ⟨⟨1120, 0, []⟩, ⟨1120, #v[((Nat.shiftLeft 1 19860) ||| (Nat.shiftLeft 1 30394)), 0, 0, ((Nat.shiftLeft 1 31122)), (decodePositions 7 0x1f8143b24075670ea0a136201bf400d9f), ((Nat.shiftLeft 1 14456) ||| (Nat.shiftLeft 1 17738)), 0, ((Nat.shiftLeft 1 37386)), ((Nat.shiftLeft 1 35370)), ((Nat.shiftLeft 1 30280)), ((Nat.shiftLeft 1 20472) ||| (Nat.shiftLeft 1 20482) ||| (Nat.shiftLeft 1 37386)), (decodePositions 10 0x4b0488a251022c1d59c3a0806787095e41243c06e6004d4), ((Nat.shiftLeft 1 19468)), (decodePositions 6 0x4bea08a2d0c6580e4781c3c0106e), (decodePositions 4 0xf3240a478135c82123), (decodePositions 6 0x4c8e87e050eace1642025790346b), 0, 0, ((Nat.shiftLeft 1 19938)), (decodePositions 4 0xed741400826ca0106e), 0, 0, ((Nat.shiftLeft 1 19860)), (decodePositions 6 0x464b876480eace1d414215e0397b)], [⟨(some 0), 1303, 0, false, 1303⟩, ⟨(some 1), 15520, 11, false, 1120⟩, ⟨(some 2), 4007, 10, true, 3767⟩, ⟨(some 3), 4704, 10, false, 3978⟩, ⟨(some 4), 1833, 10, false, 1193⟩, ⟨(some 5), 20945, 10, false, 6797⟩, ⟨(some 6), 26345, 1, false, 11733⟩, ⟨(some 7), 6040, 0, false, 6040⟩, ⟨(some 9), 32825, 4, false, 6401⟩], 0x25c0100000012c020000001702504f4000e4058020040040000205c02000000006⟩, 0⟩,
  ⟨⟨1124, 0, []⟩, ⟨1124, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 34978) ||| (Nat.shiftLeft 1 36544)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7683)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 26349, 6, false, 6785⟩, ⟨(some 8), 867, 0, false, 867⟩], 0x40000000000000000000000020000000000000⟩, 0⟩,
  ⟨⟨1135, 0, []⟩, ⟨1135, #v[0, 0, ((Nat.shiftLeft 1 15569)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15535, 11, false, 871⟩], 0x1000000⟩, 0⟩,
  ⟨⟨1136, 0, []⟩, ⟨1136, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26452)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1819, 0, true, 1813⟩], 0x1000000000000000⟩, 0⟩,
  ⟨⟨1138, 0, []⟩, ⟨1138, #v[0, ((Nat.shiftLeft 1 24661)), 0, 0, ((Nat.shiftLeft 1 8666) ||| (Nat.shiftLeft 1 26263) ||| (Nat.shiftLeft 1 40285)), (decodePositions 5 0x79d70a6ce084c40bb08047b), ((Nat.shiftLeft 1 16915)), ((Nat.shiftLeft 1 5708) ||| (Nat.shiftLeft 1 24645) ||| (Nat.shiftLeft 1 34031)), ((Nat.shiftLeft 1 5708)), ((Nat.shiftLeft 1 34209)), 0, 0, ((Nat.shiftLeft 1 34209)), ((Nat.shiftLeft 1 1075) ||| (Nat.shiftLeft 1 1155) ||| (Nat.shiftLeft 1 21351)), ((Nat.shiftLeft 1 21351)), ((Nat.shiftLeft 1 34209)), (decodePositions 6 0x3ce4853d40a6ce0d5c8105881159), ((Nat.shiftLeft 1 16915)), 0, 0, 0, 0, ((Nat.shiftLeft 1 374) ||| (Nat.shiftLeft 1 9954)), 0], [⟨(some 0), 1286, 9, false, 878⟩, ⟨(some 2), 4041, 10, false, 1197⟩, ⟨(some 3), 4789, 10, false, 1891⟩, ⟨(some 4), 1820, 0, false, 1820⟩, ⟨(some 5), 20908, 5, false, 1820⟩, ⟨(some 6), 26308, 14, false, 1891⟩, ⟨(some 7), 6058, 14, false, 1197⟩, ⟨(some 8), 946, 0, false, 946⟩, ⟨(some 9), 32788, 12, false, 12866⟩], 0x20000000000001020801080140008000000800104401031420200000080000⟩, 0⟩,
  ⟨⟨1139, 0, []⟩, ⟨1139, #v[0, 0, 0, ((Nat.shiftLeft 1 6129)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6129)), 0], [⟨(some 8), 947, 0, false, 947⟩], 0x800000000000000000000000000000000000000000000000000040000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_17_checked : mhnbReplayRows11_17.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_17_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_17 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_17_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
