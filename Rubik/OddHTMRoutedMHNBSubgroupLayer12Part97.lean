module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_97 : List RawMixedReplayRow := [
  ⟨⟨6041, 0, []⟩, ⟨6041, #v[((Nat.shiftLeft 1 37595)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23350) ||| (Nat.shiftLeft 1 32049)), 0, ((Nat.shiftLeft 1 6505)), 0, 0, 0, ((Nat.shiftLeft 1 34999)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29661)), ((Nat.shiftLeft 1 37595)), ((Nat.shiftLeft 1 34457))], [⟨(some 0), 6462, 5, true, 2303⟩, ⟨(some 2), 8972, 11, true, 6092⟩, ⟨(some 4), 6722, 9, true, 781⟩, ⟨(some 7), 26344, 6, false, 6664⟩], 0x200080010000000000000000400000000200000040000000000000000000000020⟩, 0⟩,
  ⟨⟨6044, 0, []⟩, ⟨6044, #v[0, (decodePositions 4 0x12f8e23cdc32c58313b), ((Nat.shiftLeft 1 1537) ||| (Nat.shiftLeft 1 38682)), 0, ((Nat.shiftLeft 1 25691) ||| (Nat.shiftLeft 1 36663)), 0, (decodePositions 5 0x97c711e6e1f108322d80830), 0, 0, (decodePositions 8 0x12f8e2486c479b8786a0c314125d81d5300676), 0, ((Nat.shiftLeft 1 26954)), ((Nat.shiftLeft 1 36663)), 0, 0, (decodePositions 6 0x4b8d0921b11e6e1962c0c1f80990), 0, ((Nat.shiftLeft 1 36663)), ((Nat.shiftLeft 1 10867) ||| (Nat.shiftLeft 1 11391) ||| (Nat.shiftLeft 1 31810)), 0, 0, ((Nat.shiftLeft 1 33746)), 0, (decodePositions 4 0x11e6e1f108230481498)], [⟨(some 0), 6456, 8, true, 95⟩, ⟨(some 2), 8969, 11, true, 6213⟩, ⟨(some 3), 9701, 9, false, 6067⟩, ⟨(some 4), 6734, 9, false, 1147⟩, ⟨(some 5), 1124, 0, false, 1124⟩, ⟨(some 6), 20949, 6, false, 6067⟩, ⟨(some 7), 26349, 6, false, 6785⟩, ⟨(some 9), 7295, 13, false, 2375⟩], 0x7000080000001420040008d400000020200000980000006600005000010205000⟩, 0⟩,
  ⟨⟨6045, 0, []⟩, ⟨6045, #v[0, ((Nat.shiftLeft 1 4489)), 0, ((Nat.shiftLeft 1 11373)), 0, 0, ((Nat.shiftLeft 1 7939)), 0, 0, ((Nat.shiftLeft 1 7939)), 0, 0, ((Nat.shiftLeft 1 11357) ||| (Nat.shiftLeft 1 13147)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7939)), 0, 0, 0, 0, 0], [⟨(some 0), 6457, 3, false, 215⟩, ⟨(some 1), 10341, 11, false, 1509⟩, ⟨(some 8), 36338, 15, true, 9306⟩, ⟨(some 9), 7294, 13, false, 2357⟩], 0x100000000000000600000000020000000100000000400100000⟩, 0⟩,
  ⟨⟨6047, 0, []⟩, ⟨6047, #v[0, ((Nat.shiftLeft 1 28678) ||| (Nat.shiftLeft 1 31469)), 0, 0, ((Nat.shiftLeft 1 19475)), 0, ((Nat.shiftLeft 1 1585) ||| (Nat.shiftLeft 1 2400) ||| (Nat.shiftLeft 1 19811)), 0, 0, (decodePositions 6 0x4c0787aed0f2320f014100980631), 0, 0, ((Nat.shiftLeft 1 36312)), 0, 0, 0, 0, (decodePositions 9 0x9b0d1301e249d03cfb8780e0d4541a1c8295d00631), 0, 0, 0, (decodePositions 12 0x1361a249d03ea5079850d0e41840c2308042f80780a0bd4c04b000631), 0, (decodePositions 9 0x980f124e820b3834e7045e9053b60343804b000631)], [⟨(some 0), 6460, 5, false, 1497⟩, ⟨(some 1), 10343, 11, false, 1497⟩, ⟨(some 8), 36337, 3, false, 2372⟩, ⟨(some 9), 7292, 13, false, 2372⟩], 0x40c003030000000030300000000000400000002030000010100000400000002000⟩, 0⟩,
  ⟨⟨6053, 0, []⟩, ⟨6053, #v[((Nat.shiftLeft 1 5193)), 0, 0, ((Nat.shiftLeft 1 5193)), 0, ((Nat.shiftLeft 1 5193)), 0, ((Nat.shiftLeft 1 5193)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 8940, 6, false, 753⟩, ⟨(some 7), 26315, 5, true, 6933⟩], 0x2000000400001000000008⟩, 0⟩,
  ⟨⟨6059, 0, []⟩, ⟨6059, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15057)), 0, ((Nat.shiftLeft 1 15057) ||| (Nat.shiftLeft 1 23370)), ((Nat.shiftLeft 1 33425)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33226)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 8928, 6, false, 764⟩, ⟨(some 4), 6788, 0, false, 6788⟩, ⟨(some 5), 1139, 0, false, 1139⟩, ⟨(some 7), 26309, 5, true, 6931⟩], 0x2000000000000000082800001000000000000000⟩, 0⟩,
  ⟨⟨6061, 0, []⟩, ⟨6061, #v[((Nat.shiftLeft 1 27116) ||| (Nat.shiftLeft 1 36920)), 0, 0, ((Nat.shiftLeft 1 36720)), 0, ((Nat.shiftLeft 1 6632) ||| (Nat.shiftLeft 1 13710)), 0, 0, ((Nat.shiftLeft 1 22403) ||| (Nat.shiftLeft 1 24682)), 0, ((Nat.shiftLeft 1 6632)), 0, 0, ((Nat.shiftLeft 1 13710) ||| (Nat.shiftLeft 1 36720)), ((Nat.shiftLeft 1 13710) ||| (Nat.shiftLeft 1 27116)), 0, ((Nat.shiftLeft 1 6632) ||| (Nat.shiftLeft 1 13710) ||| (Nat.shiftLeft 1 27116)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4511) ||| (Nat.shiftLeft 1 6632)), 0], [⟨(some 2), 8951, 0, false, 8951⟩, ⟨(some 3), 9656, 14, false, 6236⟩, ⟨(some 5), 1141, 0, false, 1141⟩, ⟨(some 6), 20919, 5, false, 6668⟩, ⟨(some 7), 26319, 9, true, 7125⟩, ⟨(some 8), 36252, 1, true, 1108⟩], 0x400000000000000011800022104000000400001400000000400040000000010⟩, 0⟩,
  ⟨⟨6063, 0, []⟩, ⟨6063, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4427)), ((Nat.shiftLeft 1 11570) ||| (Nat.shiftLeft 1 11998) ||| (Nat.shiftLeft 1 36755)), ((Nat.shiftLeft 1 4427)), 0, 0, 0, ((Nat.shiftLeft 1 1437) ||| (Nat.shiftLeft 1 16449)), 0, 0, ((Nat.shiftLeft 1 4427)), ((Nat.shiftLeft 1 13799)), ((Nat.shiftLeft 1 4427)), 0, ((Nat.shiftLeft 1 1058) ||| (Nat.shiftLeft 1 13799)), 0, 0, 0, ((Nat.shiftLeft 1 4427)), ((Nat.shiftLeft 1 1058) ||| (Nat.shiftLeft 1 12348) ||| (Nat.shiftLeft 1 36755))], [⟨(some 2), 8948, 11, true, 7892⟩, ⟨(some 7), 26317, 9, true, 7107⟩], 0x210020000000004200000801002000000200000000002004008000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_97_checked : mhnbReplayRows12_97.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_97_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_97 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_97_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
