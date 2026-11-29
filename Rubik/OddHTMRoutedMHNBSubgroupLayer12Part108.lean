module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_108 : List RawMixedReplayRow := [
  ⟨⟨6391, 0, []⟩, ⟨6391, #v[((Nat.shiftLeft 1 34463)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1340) ||| (Nat.shiftLeft 1 26010) ||| (Nat.shiftLeft 1 34463)), 0, 0, 0, ((Nat.shiftLeft 1 34463)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26010) ||| (Nat.shiftLeft 1 37103)), ((Nat.shiftLeft 1 34463)), 0, ((Nat.shiftLeft 1 34463)), 0], [⟨(some 2), 8790, 6, true, 3476⟩, ⟨(some 7), 26569, 8, true, 2372⟩], 0x20001000100000000000002000000000400000000000000000000000000008⟩, 0⟩,
  ⟨⟨6392, 0, []⟩, ⟨6392, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 9063) ||| (Nat.shiftLeft 1 31028)), ((Nat.shiftLeft 1 27592) ||| (Nat.shiftLeft 1 36124)), 0, 0, 0, ((Nat.shiftLeft 1 7513) ||| (Nat.shiftLeft 1 9063) ||| (Nat.shiftLeft 1 31028)), 0, ((Nat.shiftLeft 1 4467)), ((Nat.shiftLeft 1 9063) ||| (Nat.shiftLeft 1 31028)), ((Nat.shiftLeft 1 36124) ||| (Nat.shiftLeft 1 39757)), ((Nat.shiftLeft 1 36124)), ((Nat.shiftLeft 1 31028)), ((Nat.shiftLeft 1 36124)), ((Nat.shiftLeft 1 3819) ||| (Nat.shiftLeft 1 13620)), 0, ((Nat.shiftLeft 1 36124)), 0, ((Nat.shiftLeft 1 2652) ||| (Nat.shiftLeft 1 13620)), ((Nat.shiftLeft 1 39757)), ((Nat.shiftLeft 1 9063) ||| (Nat.shiftLeft 1 31028))], [⟨(some 0), 6109, 3, false, 1895⟩, ⟨(some 1), 10713, 11, false, 1895⟩, ⟨(some 8), 36026, 3, false, 19098⟩, ⟨(some 9), 7903, 0, false, 7903⟩], 0x808800030004000000120080080100404800003020000000030040400000000000⟩, 0⟩,
  ⟨⟨6395, 0, []⟩, ⟨6395, #v[0, ((Nat.shiftLeft 1 1814)), (decodePositions 5 0x87f10dc32190f01c7d822d2), 0, ((Nat.shiftLeft 1 10183) ||| (Nat.shiftLeft 1 19616) ||| (Nat.shiftLeft 1 24788)), 0, ((Nat.shiftLeft 1 20339)), 0, 0, ((Nat.shiftLeft 1 21061) ||| (Nat.shiftLeft 1 28115) ||| (Nat.shiftLeft 1 31165)), 0, (decodePositions 6 0x4551086de0f16e17c2c1c94020f2), (decodePositions 4 0xdc32190f01f0d838fb), 0, 0, (decodePositions 7 0x21fc43d01079bd0d93c190f0320984f00), ((Nat.shiftLeft 1 21084)), ((Nat.shiftLeft 1 10183) ||| (Nat.shiftLeft 1 31165)), ((Nat.shiftLeft 1 10183)), 0, 0, ((Nat.shiftLeft 1 28115)), 0, (decodePositions 5 0x6e190c826183dc2650027c7)], [⟨(some 0), 6111, 0, false, 6111⟩, ⟨(some 1), 10711, 2, false, 1189⟩, ⟨(some 2), 8792, 6, true, 3479⟩, ⟨(some 8), 36029, 9, false, 6386⟩, ⟨(some 9), 7905, 8, false, 6395⟩], 0x40c001000000008010100840c00000602c04003010000000100020600181802000⟩, 0⟩,
  ⟨⟨6399, 0, []⟩, ⟨6399, #v[0, 0, ((Nat.shiftLeft 1 31049)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39081)), 0, ((Nat.shiftLeft 1 10147) ||| (Nat.shiftLeft 1 16731)), 0, 0], [⟨(some 1), 10720, 11, false, 1888⟩, ⟨(some 2), 8806, 13, false, 8789⟩], 0x20000100000000000000000000000000000000000000000000001000000⟩, 0⟩,
  ⟨⟨6400, 0, []⟩, ⟨6400, #v[((Nat.shiftLeft 1 24322)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24322)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24322)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24322)), 0, 0, ((Nat.shiftLeft 1 24322)), 0], [⟨(some 0), 6103, 0, false, 6103⟩], 0x8000000040000000000000800000000000000000000000100000000000002⟩, 0⟩,
  ⟨⟨6401, 0, []⟩, ⟨6401, #v[0, 0, (decodePositions 5 0x90780fb961b034349101f56), ((Nat.shiftLeft 1 37649)), ((Nat.shiftLeft 1 27363) ||| (Nat.shiftLeft 1 38526)), (decodePositions 13 0x999612e56203243f63871a20d78617ad42f3f840d8078aa0aee40a9d0027b), ((Nat.shiftLeft 1 26914)), (decodePositions 9 0x7ea50c236162c828b683f19078aa0aef00ec381585), ((Nat.shiftLeft 1 11193)), ((Nat.shiftLeft 1 17221)), 0, ((Nat.shiftLeft 1 36984)), (decodePositions 8 0x1303219c2c2f6385d2f0513809b400d4c006ef), (decodePositions 8 0x138b42711445cd862220c2360f1541d7f02bb9), ((Nat.shiftLeft 1 24245) ||| (Nat.shiftLeft 1 25796) ||| (Nat.shiftLeft 1 28148)), (decodePositions 9 0x81840f8921d4883a8d864d50a5960a3f80d230028d), 0, 0, (decodePositions 13 0x978a127a8206103e24875220ea361d3f839da0683d0c9aa012640146800e0), 0, (decodePositions 7 0x26e684683875b00dbe8145b4212a002be), 0, ((Nat.shiftLeft 1 1018) ||| (Nat.shiftLeft 1 11193)), (decodePositions 10 0x4a33081840ec0c119b01e7e826d00363003a78024c80140)], [⟨(some 0), 6102, 14, false, 1303⟩, ⟨(some 1), 10718, 2, false, 1120⟩, ⟨(some 8), 36040, 8, false, 12866⟩, ⟨(some 9), 7898, 10, true, 7729⟩], 0xc0d0000060600181800000c05003036040080020040080c0130340440181000000⟩, 0⟩,
  ⟨⟨6404, 0, []⟩, ⟨6404, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24197)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6096, 14, false, 942⟩], 0x200000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6405, 0, []⟩, ⟨6405, #v[((Nat.shiftLeft 1 30920)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13008)), 0, 0, 0, ((Nat.shiftLeft 1 30920)), 0, 0, 0], [⟨(some 0), 6097, 3, false, 3094⟩, ⟨(some 8), 36044, 4, false, 8929⟩], 0x2000000000000200000000000000000000000000000000000000000200⟩, 0⟩
]

private theorem mhnbReplayRows12_108_checked : mhnbReplayRows12_108.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_108_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_108 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_108_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
