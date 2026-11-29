module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_19 : List RawMixedReplayRow := [
  ⟨⟨766, 0, []⟩, ⟨766, #v[0, ((Nat.shiftLeft 1 34345)), 0, ((Nat.shiftLeft 1 4038)), ((Nat.shiftLeft 1 32440)), 0, ((Nat.shiftLeft 1 34345) ||| (Nat.shiftLeft 1 35421)), 0, 0, ((Nat.shiftLeft 1 13781)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23913)), ((Nat.shiftLeft 1 32440)), 0, 0, 0, ((Nat.shiftLeft 1 21216)), 0], [⟨(some 0), 821, 10, false, 291⟩, ⟨(some 2), 4107, 0, true, 1109⟩, ⟨(some 3), 4965, 0, true, 1049⟩, ⟨(some 5), 21186, 5, true, 1267⟩, ⟨(some 7), 6186, 5, true, 767⟩], 0x100000000004000800000000000000000000080000004200010000400004000⟩, 0⟩,
  ⟨⟨781, 0, []⟩, ⟨781, #v[0, ((Nat.shiftLeft 1 2058) ||| (Nat.shiftLeft 1 3584)), 0, 0, ((Nat.shiftLeft 1 2058)), 0, ((Nat.shiftLeft 1 25829)), 0, 0, ((Nat.shiftLeft 1 1581)), 0, (decodePositions 4 0xc9ca07acc07000080a), ((Nat.shiftLeft 1 3584)), 0, 0, ((Nat.shiftLeft 1 3584) ||| (Nat.shiftLeft 1 25829)), 0, ((Nat.shiftLeft 1 24089)), (decodePositions 5 0x5e19049900518804050062d), 0, 0, ((Nat.shiftLeft 1 2058) ||| (Nat.shiftLeft 1 15222)), 0, ((Nat.shiftLeft 1 2058))], [⟨(some 0), 800, 0, true, 782⟩, ⟨(some 2), 4148, 0, true, 1172⟩, ⟨(some 4), 1618, 10, false, 977⟩, ⟨(some 5), 21159, 5, false, 6665⟩, ⟨(some 7), 6159, 0, false, 6159⟩], 0x40000210000001802000001000000008240000200000004000004000000014000⟩, 0⟩,
  ⟨⟨783, 0, []⟩, ⟨783, #v[((Nat.shiftLeft 1 17958)), 0, ((Nat.shiftLeft 1 22223)), 0, 0, 0, ((Nat.shiftLeft 1 22223)), 0, 0, 0, ((Nat.shiftLeft 1 17958)), ((Nat.shiftLeft 1 8821)), 0, ((Nat.shiftLeft 1 17958)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17525)), ((Nat.shiftLeft 1 22223))], [⟨(some 1), 15183, 11, false, 971⟩, ⟨(some 4), 1614, 9, false, 176⟩, ⟨(some 5), 21157, 12, true, 2003⟩, ⟨(some 9), 32703, 6, false, 6201⟩], 0x80010000000000000000000000200000041000000000000800000000008000400⟩, 0⟩,
  ⟨⟨785, 0, []⟩, ⟨785, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1176) ||| (Nat.shiftLeft 1 3415)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15213) ||| (Nat.shiftLeft 1 34153)), 0, 0, 0, ((Nat.shiftLeft 1 23800)), ((Nat.shiftLeft 1 2123)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22662)), 0, ((Nat.shiftLeft 1 28200) ||| (Nat.shiftLeft 1 34153)), ((Nat.shiftLeft 1 2123))], [⟨(some 0), 798, 0, false, 798⟩, ⟨(some 1), 15185, 11, false, 977⟩, ⟨(some 3), 4978, 5, false, 1126⟩, ⟨(some 6), 26225, 3, false, 11855⟩, ⟨(some 8), 1337, 1, true, 1217⟩, ⟨(some 9), 32705, 4, false, 6425⟩], 0x20810004000000000000010100000000000808000000000010200000000000000⟩, 0⟩,
  ⟨⟨786, 0, []⟩, ⟨786, #v[0, ((Nat.shiftLeft 1 18791)), ((Nat.shiftLeft 1 18791) ||| (Nat.shiftLeft 1 32804) ||| (Nat.shiftLeft 1 38549)), 0, ((Nat.shiftLeft 1 18791)), 0, ((Nat.shiftLeft 1 18791)), 0, 0, ((Nat.shiftLeft 1 18791) ||| (Nat.shiftLeft 1 38549)), 0, ((Nat.shiftLeft 1 18791)), 0, 0, 0, ((Nat.shiftLeft 1 1017)), 0, ((Nat.shiftLeft 1 18791) ||| (Nat.shiftLeft 1 39416)), ((Nat.shiftLeft 1 18791)), 0, 0, ((Nat.shiftLeft 1 18791)), 0, ((Nat.shiftLeft 1 18791))], [⟨(some 0), 794, 10, false, 290⟩, ⟨(some 1), 15186, 14, false, 290⟩], 0x4000010000000080300000400000000004000010000000080000200001801000⟩, 0⟩,
  ⟨⟨788, 0, []⟩, ⟨788, #v[((Nat.shiftLeft 1 2460) ||| (Nat.shiftLeft 1 7611)), 0, ((Nat.shiftLeft 1 34077)), ((Nat.shiftLeft 1 34455)), ((Nat.shiftLeft 1 20686) ||| (Nat.shiftLeft 1 40073)), ((Nat.shiftLeft 1 34455)), ((Nat.shiftLeft 1 20584) ||| (Nat.shiftLeft 1 20686) ||| (Nat.shiftLeft 1 34077)), ((Nat.shiftLeft 1 2460) ||| (Nat.shiftLeft 1 21576) ||| (Nat.shiftLeft 1 34455)), ((Nat.shiftLeft 1 7611) ||| (Nat.shiftLeft 1 34455)), (decodePositions 4 0xa19c141a0181701d44), ((Nat.shiftLeft 1 34455)), ((Nat.shiftLeft 1 34077) ||| (Nat.shiftLeft 1 40073)), 0, ((Nat.shiftLeft 1 2460)), ((Nat.shiftLeft 1 7611) ||| (Nat.shiftLeft 1 8690) ||| (Nat.shiftLeft 1 34455)), ((Nat.shiftLeft 1 20524)), ((Nat.shiftLeft 1 2460) ||| (Nat.shiftLeft 1 34455)), ((Nat.shiftLeft 1 20524)), 0, ((Nat.shiftLeft 1 2460) ||| (Nat.shiftLeft 1 7611) ||| (Nat.shiftLeft 1 28232)), (decodePositions 4 0x10d2e1512009930099c), 0, ((Nat.shiftLeft 1 2460) ||| (Nat.shiftLeft 1 21576)), ((Nat.shiftLeft 1 2132) ||| (Nat.shiftLeft 1 3650) ||| (Nat.shiftLeft 1 20524))], [⟨(some 0), 792, 3, false, 90⟩, ⟨(some 1), 15188, 11, false, 980⟩, ⟨(some 3), 4986, 10, false, 980⟩, ⟨(some 4), 1621, 0, true, 1147⟩, ⟨(some 5), 21165, 4, true, 6785⟩, ⟨(some 6), 26228, 3, false, 16172⟩, ⟨(some 8), 1340, 0, false, 1340⟩, ⟨(some 9), 32708, 8, false, 17972⟩], 0xc8080000c20e00001003008028020000440042000100618004042010080000030⟩, 0⟩,
  ⟨⟨790, 0, []⟩, ⟨790, #v[0, ((Nat.shiftLeft 1 822)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6149)), 0, ((Nat.shiftLeft 1 822)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30784)), 0, 0, ((Nat.shiftLeft 1 6149)), 0, 0, ((Nat.shiftLeft 1 730))], [⟨(some 2), 4135, 0, true, 1351⟩, ⟨(some 7), 6162, 5, true, 1123⟩, ⟨(some 8), 1342, 1, true, 1339⟩, ⟨(some 9), 32710, 6, false, 6212⟩], 0x400000000080000010000000000000000000002000002000000000000000200000⟩, 0⟩,
  ⟨⟨798, 0, []⟩, ⟨798, #v[((Nat.shiftLeft 1 3152) ||| (Nat.shiftLeft 1 25646)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2249)), 0, ((Nat.shiftLeft 1 2249) ||| (Nat.shiftLeft 1 15481)), 0, 0, ((Nat.shiftLeft 1 2249) ||| (Nat.shiftLeft 1 15481)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11225) ||| (Nat.shiftLeft 1 22962)), 0, 0, 0, ((Nat.shiftLeft 1 3152) ||| (Nat.shiftLeft 1 26785)), 0, 0, 0], [⟨(some 0), 785, 0, false, 785⟩, ⟨(some 8), 1406, 0, false, 1406⟩, ⟨(some 9), 32718, 9, false, 2588⟩], 0x402000000004020000000000000180000000c000020000000000000002⟩, 0⟩
]

private theorem mhnbReplayRows12_19_checked : mhnbReplayRows12_19.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_19_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_19 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_19_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
