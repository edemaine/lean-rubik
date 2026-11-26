module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_70 : List RawMixedReplayRow := [
  ⟨⟨12548, 0, []⟩, ⟨12548, #v[0, 0, 0, ((Nat.shiftLeft 1 21498)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23658)), 0, 0, 0], [⟨(some 3), 37728, 14, true, 1346⟩, ⟨(some 6), 10365, 11, true, 1433⟩], 0x800000000000000000000000000000000000000000000002000000000⟩, 0⟩,
  ⟨⟨12573, 0, []⟩, ⟨12573, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26343)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26343)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23846)), 0], [⟨(some 5), 13053, 12, true, 6040⟩, ⟨(some 6), 10412, 2, false, 1358⟩], 0x200000000000000000000010000000000000000000800000000000000000000⟩, 0⟩,
  ⟨⟨12645, 0, []⟩, ⟨12645, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23967)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16420)), ((Nat.shiftLeft 1 26703)), 0, 0, 0, 0, 0, 0], [⟨(some 2), 32789, 7, true, 6208⟩, ⟨(some 4), 17677, 9, true, 6931⟩], 0x402000000000000000000000200000000000000000000000⟩, 0⟩,
  ⟨⟨12676, 0, []⟩, ⟨12676, #v[0, 0, ((Nat.shiftLeft 1 1140)), 0, ((Nat.shiftLeft 1 22092)), 0, 0, ((Nat.shiftLeft 1 18564)), 0, 0, 0, ((Nat.shiftLeft 1 32974)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10076) ||| (Nat.shiftLeft 1 30103)), 0, 0], [⟨(some 0), 14951, 14, true, 7007⟩, ⟨(some 1), 7643, 15, true, 7007⟩, ⟨(some 8), 12455, 1, true, 7007⟩, ⟨(some 9), 21275, 5, true, 7007⟩], 0x30000000000000000000000000800000000000040000040000080000000⟩, 0⟩,
  ⟨⟨12866, 0, []⟩, ⟨12866, #v[0, 0, 0, (decodePositions 5 0x97c912ed61cbb003bf0056e), 0, 0, ((Nat.shiftLeft 1 6992) ||| (Nat.shiftLeft 1 27961)), (decodePositions 4 0x12b561c7481ecc0097d), 0, ((Nat.shiftLeft 1 26095)), ((Nat.shiftLeft 1 20486)), 0, 0, 0, 0, 0, (decodePositions 4 0x11e741fcdc1e8c0020f), 0, ((Nat.shiftLeft 1 29326)), (decodePositions 4 0x12ed61ebcc1e788077e), 0, ((Nat.shiftLeft 1 13081) ||| (Nat.shiftLeft 1 33312)), 0, 0], [⟨(some 0), 14754, 12, false, 1138⟩, ⟨(some 1), 7898, 10, true, 7729⟩, ⟨(some 2), 32549, 13, false, 6814⟩, ⟨(some 4), 17804, 14, true, 9286⟩, ⟨(some 5), 13676, 12, true, 9286⟩, ⟨(some 6), 10707, 11, false, 1891⟩, ⟨(some 7), 11456, 11, false, 6814⟩, ⟨(some 9), 21599, 9, false, 6401⟩], 0x20200020c0100000e00000000000000200010000d80180000005000000000⟩, 0⟩,
  ⟨⟨12897, 0, []⟩, ⟨12897, #v[((Nat.shiftLeft 1 12083)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28213)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 12488, 6, false, 333⟩, ⟨(some 9), 21534, 14, false, 2588⟩], 0x100000000000000000000000000000000000400⟩, 0⟩,
  ⟨⟨12916, 0, []⟩, ⟨12916, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26121)), 0, ((Nat.shiftLeft 1 11575)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11575)), 0, ((Nat.shiftLeft 1 11575)), 0], [⟨(some 1), 7893, 0, false, 7893⟩, ⟨(some 8), 12575, 6, false, 7893⟩], 0x800000040000000000000000000000000010002000000000000000000000000⟩, 0⟩,
  ⟨⟨13709, 0, []⟩, ⟨13709, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9488) ||| (Nat.shiftLeft 1 11656)), 0, 0, ((Nat.shiftLeft 1 29538)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9488)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 13078, 14, false, 1823⟩, ⟨(some 8), 13712, 9, false, 2728⟩, ⟨(some 9), 22889, 11, false, 8153⟩], 0x4000000000000000000800000c000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_70_checked : mhnbReplayRows11_70.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_70_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_70 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_70_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
