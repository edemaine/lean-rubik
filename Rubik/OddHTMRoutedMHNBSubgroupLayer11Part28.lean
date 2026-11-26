module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_28 : List RawMixedReplayRow := [
  ⟨⟨1943, 0, []⟩, ⟨1943, #v[0, 0, 0, ((Nat.shiftLeft 1 1978)), 0, ((Nat.shiftLeft 1 26836)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3722)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 3806, 9, false, 902⟩, ⟨(some 6), 27167, 7, false, 6419⟩], 0x40000000000000000000000800002000000000⟩, 0⟩,
  ⟨⟨1945, 0, []⟩, ⟨1945, #v[((Nat.shiftLeft 1 19630)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 3756, 3, false, 2275⟩], 0x10⟩, 0⟩,
  ⟨⟨1952, 0, []⟩, ⟨1952, #v[0, 0, ((Nat.shiftLeft 1 6830)), 0, ((Nat.shiftLeft 1 30505)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15328)), 0, 0, ((Nat.shiftLeft 1 11425) ||| (Nat.shiftLeft 1 15328)), 0, 0, 0, 0], [⟨(some 2), 1353, 0, false, 1353⟩, ⟨(some 3), 3754, 10, false, 3389⟩, ⟨(some 6), 27128, 6, false, 1815⟩, ⟨(some 7), 6962, 9, false, 1099⟩, ⟨(some 9), 32238, 6, true, 1966⟩], 0x2200000000800000000000000000000000000000040000020000000⟩, 0⟩,
  ⟨⟨1966, 0, []⟩, ⟨1966, #v[0, 0, ((Nat.shiftLeft 1 33773)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31861)), 0, 0, 0, 0, ((Nat.shiftLeft 1 34616)), 0, 0, ((Nat.shiftLeft 1 34981))], [⟨(some 1), 17085, 11, false, 6237⟩, ⟨(some 2), 1348, 0, false, 1348⟩, ⟨(some 7), 6978, 3, true, 824⟩], 0x10000000080000000000000800000000000000000000000000000000040000000⟩, 0⟩,
  ⟨⟨1977, 0, []⟩, ⟨1977, #v[((Nat.shiftLeft 1 4203)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30410)), 0, ((Nat.shiftLeft 1 4203) ||| (Nat.shiftLeft 1 30789)), ((Nat.shiftLeft 1 26675)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30410)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26675)), 0, ((Nat.shiftLeft 1 30410)), 0], [⟨(some 0), 1884, 0, false, 1884⟩, ⟨(some 1), 17101, 5, false, 6101⟩, ⟨(some 8), 3380, 0, false, 3380⟩, ⟨(some 9), 32215, 3, false, 7912⟩], 0x800000040000000000000000100000000000000048040010000000000000002⟩, 0⟩,
  ⟨⟨1978, 0, []⟩, ⟨1978, #v[0, 0, 0, ((Nat.shiftLeft 1 18162) ||| (Nat.shiftLeft 1 36510)), 0, 0, 0, ((Nat.shiftLeft 1 19519)), 0, 0, ((Nat.shiftLeft 1 1855) ||| (Nat.shiftLeft 1 18162) ||| (Nat.shiftLeft 1 36510)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14745)), 0, 0, 0], [⟨(some 0), 1886, 0, false, 1886⟩, ⟨(some 1), 17105, 11, false, 6113⟩], 0x40000000000000000000000000018000000040000000000c00000000⟩, 0⟩,
  ⟨⟨1987, 0, []⟩, ⟨1987, #v[0, (decodePositions 14 0x4bd40881b0fefc1d65436430602d0b36c101801486825be0311c00f34019d00256), 0, (decodePositions 4 0x11b82225ac1afc003c4), 0, ((Nat.shiftLeft 1 6260)), ((Nat.shiftLeft 1 16480) ||| (Nat.shiftLeft 1 35183)), ((Nat.shiftLeft 1 21150)), ((Nat.shiftLeft 1 12005) ||| (Nat.shiftLeft 1 27406)), 0, (decodePositions 5 0x68b206bf00bbd8082c003a8), ((Nat.shiftLeft 1 10509)), 0, ((Nat.shiftLeft 1 4184)), ((Nat.shiftLeft 1 35179)), (decodePositions 4 0x110361b59809cc803cd), 0, (decodePositions 8 0x13460205a83aca85d2d0b36c0a43412df0033a), (decodePositions 6 0x3fbf070d40dacc194b82cdb025be), ((Nat.shiftLeft 1 21150) ||| (Nat.shiftLeft 1 23316)), ((Nat.shiftLeft 1 4184)), ((Nat.shiftLeft 1 16358)), ((Nat.shiftLeft 1 23706) ||| (Nat.shiftLeft 1 35179)), ((Nat.shiftLeft 1 4313))], [⟨(some 0), 1875, 10, false, 471⟩, ⟨(some 1), 17109, 11, false, 6117⟩, ⟨(some 8), 3371, 10, true, 2158⟩, ⟨(some 9), 32226, 2, true, 5821⟩], 0x580100400c0081b03000c0880200000801800004024008010000040c00303000⟩, 0⟩,
  ⟨⟨1990, 0, []⟩, ⟨1990, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28970)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10967)), 0, 0, 0, ((Nat.shiftLeft 1 28970)), 0, ((Nat.shiftLeft 1 35587)), 0], [⟨(some 2), 1374, 0, false, 1374⟩, ⟨(some 3), 3775, 10, false, 1316⟩, ⟨(some 7), 7006, 14, false, 5391⟩], 0x20001000000000001000000000000000000000000100000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_28_checked : mhnbReplayRows11_28.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_28_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_28 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_28_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
