module

public import Rubik.OddHTMRoutedMDMLMLayer5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows6_1 : List RawMixedReplayRow := [
  ⟨⟨747, 0, []⟩,
    ⟨747, rawLanesWithFallback 747 0 #v[((Nat.shiftLeft 1 792) ||| (Nat.shiftLeft 1 26599)), ((Nat.shiftLeft 1 796) ||| (Nat.shiftLeft 1 804)), 0, ((Nat.shiftLeft 1 792)), (decodePositions 4 0xcfee19fa401920031c), 0, ((Nat.shiftLeft 1 26601) ||| (Nat.shiftLeft 1 26615)), ((Nat.shiftLeft 1 792) ||| (Nat.shiftLeft 1 26599)), ((Nat.shiftLeft 1 26599)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 792) ||| (Nat.shiftLeft 1 26599)), 0, ((Nat.shiftLeft 1 792)), 0, 0, ((Nat.shiftLeft 1 792) ||| (Nat.shiftLeft 1 26599)), 0, 0, ((Nat.shiftLeft 1 792)), 0], [⟨none, 747, 0, false, 747⟩, ⟨(some 2), 4120, 10, false, 1048⟩, ⟨(some 4), 1606, 0, true, 1138⟩, ⟨(some 5), 21177, 9, true, 6117⟩], 0x10000000050000000010000a000000000000000400400800004000200010040⟩,
    0⟩,
  ⟨⟨754, 0, []⟩,
    ⟨754, rawLanesWithFallback 754 0 #v[0, 0, ((Nat.shiftLeft 1 793) ||| (Nat.shiftLeft 1 34611)), 0, 0, 0, ((Nat.shiftLeft 1 30318) ||| (Nat.shiftLeft 1 34611)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26598) ||| (Nat.shiftLeft 1 30318)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 793) ||| (Nat.shiftLeft 1 26598)), 0, 0, 0, 0, 0, 0], [⟨(some 4), 1592, 9, true, 878⟩, ⟨(some 5), 21172, 5, true, 1987⟩], 0x2000000000000000040000000000001000000000008000000⟩,
    0⟩,
  ⟨⟨757, 0, []⟩,
    ⟨757, rawLanesWithFallback 757 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 793) ||| (Nat.shiftLeft 1 30891)), 0, ((Nat.shiftLeft 1 30891) ||| (Nat.shiftLeft 1 35382)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 793) ||| (Nat.shiftLeft 1 24342)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24342) ||| (Nat.shiftLeft 1 35382))], [⟨(some 3), 4945, 12, false, 1225⟩, ⟨(some 6), 26197, 6, false, 7136⟩], 0x100000000000000004000000000000000000000000000000400001000000000000⟩,
    0⟩,
  ⟨⟨780, 0, []⟩,
    ⟨780, rawLanesWithFallback 780 0 #v[0, (decodePositions 4 0x12d001928027d004be), 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x1315c23918027d004be), (decodePositions 4 0x12d001928027d004be), 0, 0, (decodePositions 4 0x12100240e004b40064a), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4149, 0, true, 1193⟩, ⟨(some 7), 6158, 6, true, 1193⟩], 0x20000000100010000000000000000000000000004000⟩,
    0⟩,
  ⟨⟨815, 0, []⟩,
    ⟨815, rawLanesWithFallback 815 0 #v[0, 0, ((Nat.shiftLeft 1 784) ||| (Nat.shiftLeft 1 4129)), 0, 0, 0, ((Nat.shiftLeft 1 4129) ||| (Nat.shiftLeft 1 19282)), 0, 0, ((Nat.shiftLeft 1 4129) ||| (Nat.shiftLeft 1 20967)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1574, 9, false, 848⟩, ⟨(some 5), 21211, 3, false, 1245⟩], 0x200000001000000000008000000⟩,
    0⟩,
  ⟨⟨848, 0, []⟩,
    ⟨848, rawLanesWithFallback 848 0 #v[0, 0, ((Nat.shiftLeft 1 1092) ||| (Nat.shiftLeft 1 1204)), 0, (decodePositions 4 0xf50e19e24025a00444), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26505) ||| (Nat.shiftLeft 1 31367)), (decodePositions 4 0xf50e19e24025a00444), 0, 0, ((Nat.shiftLeft 1 26505) ||| (Nat.shiftLeft 1 31367)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 848, 0, false, 848⟩, ⟨(some 8), 1197, 0, false, 1197⟩, ⟨(some 9), 32552, 6, false, 2121⟩], 0xc0000000600c00000000000000000060000000400000⟩,
    0⟩,
  ⟨⟨853, 0, []⟩,
    ⟨853, rawLanesWithFallback 853 0 #v[0, 0, 0, 0, 0, (decodePositions 12 0x116a219444093300ab600a92014ac0225804370066a00bd4012000180), 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 12 0x1183222d44451c065110a0ae13bb81eb903c86024cc02ad8012000180), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 848, 0, false, 848⟩, ⟨(some 1), 15253, 12, false, 352⟩, ⟨(some 8), 1193, 0, false, 1193⟩, ⟨(some 9), 32557, 12, true, 2039⟩], 0x181000000000000000000000030300000000000000⟩,
    0⟩,
  ⟨⟨862, 0, []⟩,
    ⟨862, rawLanesWithFallback 862 0 #v[0, 0, 0, (decodePositions 12 0x130221692407cb00e400171002c58027b804b50091201114018d802fb), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 12 0x130221692424c48492808cfe119981db103b3601f2c0390005c400b16), 0], [⟨(some 0), 845, 4, false, 352⟩, ⟨(some 1), 15262, 11, false, 848⟩, ⟨(some 8), 1182, 0, false, 1182⟩, ⟨(some 9), 32566, 13, false, 6797⟩], 0x18180000000000000000000000000000000000000000000000000c0400000000⟩,
    0⟩,
  ⟨⟨878, 0, []⟩,
    ⟨878, rawLanesWithFallback 878 0 #v[(decodePositions 12 0x119d62256c416e072600b6ec147380962009e400ae601380024a0045e), (decodePositions 4 0x1255620b281e3580482), ((Nat.shiftLeft 1 1154)), 0, ((Nat.shiftLeft 1 1154) ||| (Nat.shiftLeft 1 33482)), 0, 0, (decodePositions 12 0x136f226128495806b230bf7e15fbc1ec383d5a078e00f10c1d4483167), 0, ((Nat.shiftLeft 1 15467) ||| (Nat.shiftLeft 1 37547)), 0, ((Nat.shiftLeft 1 15467) ||| (Nat.shiftLeft 1 37547)), ((Nat.shiftLeft 1 1154) ||| (Nat.shiftLeft 1 33482)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1154) ||| (Nat.shiftLeft 1 33482)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15467) ||| (Nat.shiftLeft 1 37547))], [⟨none, 878, 0, false, 878⟩, ⟨(some 0), 946, 0, false, 946⟩, ⟨(some 1), 15278, 9, false, 1138⟩, ⟨(some 3), 4829, 0, true, 3507⟩, ⟨(some 6), 26054, 6, false, 1987⟩, ⟨(some 8), 1120, 0, false, 1120⟩, ⟨(some 9), 32534, 9, false, 1303⟩], 0x10000000000000018000000000000008000c00008000c0c0000001000000403606⟩,
    0⟩,
  ⟨⟨880, 0, []⟩,
    ⟨880, rawLanesWithFallback 880 0 #v[0, ((Nat.shiftLeft 1 1036) ||| (Nat.shiftLeft 1 4754)), 0, 0, ((Nat.shiftLeft 1 4754) ||| (Nat.shiftLeft 1 36315)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4754) ||| (Nat.shiftLeft 1 40282)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3646, 13, false, 3629⟩, ⟨(some 7), 5897, 0, false, 5897⟩], 0x20000000000000000000000000000000800000004000⟩,
    0⟩,
  ⟨⟨883, 0, []⟩,
    ⟨883, rawLanesWithFallback 883 0 #v[((Nat.shiftLeft 1 1155) ||| (Nat.shiftLeft 1 15466)), ((Nat.shiftLeft 1 1173) ||| (Nat.shiftLeft 1 1394)), 0, (decodePositions 11 0x20b2c166902be10577e06c0402ba8054e009e60120c022e80423), (decodePositions 4 0x57c6060cc03a880481), ((Nat.shiftLeft 1 1155) ||| (Nat.shiftLeft 1 15466)), ((Nat.shiftLeft 1 15426) ||| (Nat.shiftLeft 1 15707) ||| (Nat.shiftLeft 1 15750)), ((Nat.shiftLeft 1 1155) ||| (Nat.shiftLeft 1 15466)), ((Nat.shiftLeft 1 1155) ||| (Nat.shiftLeft 1 15466)), (decodePositions 4 0x57c6060cc03a880481), ((Nat.shiftLeft 1 1155) ||| (Nat.shiftLeft 1 15466)), 0, (decodePositions 4 0x84140f198145b01aaa), ((Nat.shiftLeft 1 1155) ||| (Nat.shiftLeft 1 15466)), (decodePositions 11 0x24aa81ec703d5807a660f3281e3503c460570c06e6c0d5301a82), (decodePositions 4 0x7b0c0f56c02708045f), ((Nat.shiftLeft 1 1155) ||| (Nat.shiftLeft 1 15466)), (decodePositions 4 0x7b0c0f56c1e3883c42), (decodePositions 4 0x78e20f10802b900495), ((Nat.shiftLeft 1 1155) ||| (Nat.shiftLeft 1 15466)), 0, (decodePositions 4 0xae401384024a8045f), ((Nat.shiftLeft 1 1155) ||| (Nat.shiftLeft 1 15466)), (decodePositions 4 0x84140f198145b01aaa)], [⟨none, 883, 0, false, 883⟩, ⟨(some 0), 939, 10, true, 299⟩, ⟨(some 1), 15283, 12, true, 299⟩, ⟨(some 3), 4837, 10, false, 883⟩, ⟨(some 6), 26059, 1, true, 5854⟩, ⟨(some 8), 1111, 0, false, 1111⟩, ⟨(some 9), 32539, 3, false, 1111⟩], 0x1000470100002381b02080c0d81c088100000444008100c00440810c0e00000801⟩,
    0⟩,
  ⟨⟨884, 0, []⟩,
    ⟨884, rawLanesWithFallback 884 0 #v[0, ((Nat.shiftLeft 1 1129) ||| (Nat.shiftLeft 1 16282)), 0, 0, ((Nat.shiftLeft 1 1129) ||| (Nat.shiftLeft 1 15916)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1129) ||| (Nat.shiftLeft 1 36065)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3629, 0, false, 3629⟩, ⟨(some 7), 5901, 13, false, 5897⟩], 0x20000000000000000000000000000000800000004000⟩,
    0⟩,
  ⟨⟨905, 0, []⟩,
    ⟨905, rawLanesWithFallback 905 0 #v[0, 0, 0, 0, (decodePositions 4 0x11c72222c809250046d), 0, 0, 0, 0, 0, 0, (decodePositions 4 0x1378626478471c8046d), 0, 0, 0, (decodePositions 4 0x111640e5440d240124a), 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x13786264781ca881a48)], [⟨(some 3), 4857, 10, false, 3767⟩, ⟨(some 6), 26104, 1, true, 6040⟩], 0x100000000000000000000010000000000020000000000000000001000000000000⟩,
    0⟩,
  ⟨⟨908, 0, []⟩,
    ⟨908, rawLanesWithFallback 908 0 #v[0, (decodePositions 4 0xfdc20804c043c80469), 0, 0, ((Nat.shiftLeft 1 1129) ||| (Nat.shiftLeft 1 32481)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2169) ||| (Nat.shiftLeft 1 32481)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3658, 10, false, 3629⟩, ⟨(some 7), 5924, 0, false, 5924⟩], 0x20000000000000000000000000000000800000084000⟩,
    0⟩,
  ⟨⟨918, 0, []⟩,
    ⟨918, rawLanesWithFallback 918 0 #v[0, 0, (decodePositions 4 0x10fee214a03d510043a), 0, (decodePositions 4 0x132f21ea8807d68043a), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x132f20dacc0d3180fad), 0, 0, 0, 0, (decodePositions 4 0x10fee214a01b5981a63)], [⟨(some 3), 4807, 15, true, 1182⟩, ⟨(some 6), 26120, 9, false, 2039⟩], 0x100000000000000400000000000000000000000000000000000001000020000000⟩,
    0⟩,
  ⟨⟨923, 0, []⟩,
    ⟨923, rawLanesWithFallback 923 0 #v[0, 0, ((Nat.shiftLeft 1 1275) ||| (Nat.shiftLeft 1 26505)), 0, ((Nat.shiftLeft 1 1275) ||| (Nat.shiftLeft 1 34969)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30802) ||| (Nat.shiftLeft 1 34969)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26505) ||| (Nat.shiftLeft 1 30802))], [⟨(some 4), 2144, 10, true, 1987⟩, ⟨(some 5), 21089, 1, true, 6401⟩], 0x40000000000000000000008000000000000000000000000000002000010000000⟩,
    0⟩,
  ⟨⟨927, 0, []⟩,
    ⟨927, rawLanesWithFallback 927 0 #v[0, 0, (decodePositions 4 0x132f203eb4024a0031a), 0, 0, 0, (decodePositions 4 0x132f2091f811f980fad), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xcfd6091f811f98192c), 0, 0, (decodePositions 4 0xcfd6064b0024a0031a), 0, 0], [⟨(some 4), 2158, 0, false, 2158⟩, ⟨(some 5), 21073, 12, true, 1303⟩], 0x200000000800000000000000000000000000000001000000000008000000⟩,
    0⟩,
  ⟨⟨932, 0, []⟩,
    ⟨932, rawLanesWithFallback 932 0 #v[0, (decodePositions 4 0x8a3a0f1ac043d80469), ((Nat.shiftLeft 1 1129) ||| (Nat.shiftLeft 1 15467)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2171) ||| (Nat.shiftLeft 1 15467))], [⟨(some 0), 888, 4, true, 70⟩, ⟨(some 1), 15332, 11, false, 1436⟩], 0xc000000000000000000000000000000000000000000000000000000001803000⟩,
    0⟩,
  ⟨⟨946, 0, []⟩,
    ⟨946, rawLanesWithFallback 946 0 #v[0, 0, 0, 0, 0, (decodePositions 10 0x4be48967d12b721ecd02963810cb0143601594020f0040d), 0, ((Nat.shiftLeft 1 1181) ||| (Nat.shiftLeft 1 32480)), ((Nat.shiftLeft 1 1181)), 0, 0, 0, ((Nat.shiftLeft 1 1193) ||| (Nat.shiftLeft 1 32493)), ((Nat.shiftLeft 1 32480)), 0, 0, 0, ((Nat.shiftLeft 1 1193) ||| (Nat.shiftLeft 1 1369)), 0, 0, 0, ((Nat.shiftLeft 1 23790) ||| (Nat.shiftLeft 1 32493)), (decodePositions 10 0x4abe8957810934173f82bb703c50070620c5d015b701a8e), ((Nat.shiftLeft 1 1369) ||| (Nat.shiftLeft 1 23790))], [⟨(some 0), 878, 0, false, 878⟩, ⟨(some 3), 4882, 10, false, 3094⟩, ⟨(some 4), 2121, 0, false, 2121⟩, ⟨(some 6), 26142, 14, false, 3094⟩, ⟨(some 8), 1138, 0, false, 1138⟩, ⟨(some 9), 32622, 1, true, 7729⟩], 0x400a0b000000000030000000000008400000000000800400010900000000000000⟩,
    0⟩,
  ⟨⟨969, 0, []⟩,
    ⟨969, rawLanesWithFallback 969 0 #v[0, 0, ((Nat.shiftLeft 1 1178) ||| (Nat.shiftLeft 1 1428)), 0, ((Nat.shiftLeft 1 1418) ||| (Nat.shiftLeft 1 31444)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1428) ||| (Nat.shiftLeft 1 31458)), 0, 0, 0, 0, ((Nat.shiftLeft 1 31444) ||| (Nat.shiftLeft 1 36658)), ((Nat.shiftLeft 1 31444) ||| (Nat.shiftLeft 1 31578)), 0, 0, ((Nat.shiftLeft 1 1428) ||| (Nat.shiftLeft 1 26192)), 0, 0], [⟨(some 2), 3875, 10, true, 1245⟩, ⟨(some 7), 5763, 8, false, 848⟩, ⟨(some 8), 1016, 0, false, 1016⟩, ⟨(some 9), 32409, 13, false, 321⟩], 0x3000000004000400000000000400000000000000000000000800180000000⟩,
    0⟩,
  ⟨⟨995, 0, []⟩,
    ⟨995, rawLanesWithFallback 995 0 #v[0, 0, ((Nat.shiftLeft 1 939) ||| (Nat.shiftLeft 1 2743)), 0, ((Nat.shiftLeft 1 939) ||| (Nat.shiftLeft 1 35079)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19570) ||| (Nat.shiftLeft 1 35079)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2743) ||| (Nat.shiftLeft 1 19570))], [⟨(some 2), 3920, 10, true, 878⟩, ⟨(some 7), 5813, 4, true, 1987⟩], 0x200000000000000000000001000000000000000000000000000010000002000000⟩,
    0⟩,
  ⟨⟨999, 0, []⟩,
    ⟨999, rawLanesWithFallback 999 0 #v[0, (decodePositions 4 0x162e0210c02aa0052a), 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x134ce23c7002aa0052a), 0, 0, 0, (decodePositions 4 0x1246624858058b80843), 0, (decodePositions 4 0x134ce248cc490b08f1c), 0, 0, 0, 0, 0, 0], [⟨(some 2), 3934, 10, true, 1120⟩, ⟨(some 7), 5821, 0, false, 5821⟩], 0x400020000000000200000000000000000000000000004000⟩,
    0⟩,
  ⟨⟨1016, 0, []⟩,
    ⟨1016, rawLanesWithFallback 1016 0 #v[((Nat.shiftLeft 1 1179) ||| (Nat.shiftLeft 1 26168)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1179)), 0, ((Nat.shiftLeft 1 1179) ||| (Nat.shiftLeft 1 26168)), 0, 0, ((Nat.shiftLeft 1 26168)), 0, 0, ((Nat.shiftLeft 1 1179)), ((Nat.shiftLeft 1 26168)), 0, ((Nat.shiftLeft 1 1179) ||| (Nat.shiftLeft 1 26168)), 0, 0, ((Nat.shiftLeft 1 26168)), 0, 0, ((Nat.shiftLeft 1 1179)), 0], [⟨(some 2), 3892, 10, true, 747⟩, ⟨(some 3), 4621, 10, true, 1436⟩, ⟨(some 4), 1751, 10, true, 1197⟩, ⟨(some 5), 21296, 9, true, 1197⟩], 0x100000000100000001000008008000000080000000100002000000000000020⟩,
    0⟩,
  ⟨⟨1034, 0, []⟩,
    ⟨1034, rawLanesWithFallback 1034 0 #v[(decodePositions 12 0x7bdc0f78c152202a3e054660a8c001ae003560069600d20000700003), (decodePositions 4 0x33b606748016f002d3), (decodePositions 28 0x7ccc0f96c1dc503b1e076260b61816bd82ab6055560a91c152102a3f054780a8e4151a019520277c04ecc01af8035a006ae00d5001a88034c005c600b6800430007b), ((Nat.shiftLeft 1 6611)), ((Nat.shiftLeft 1 842) ||| (Nat.shiftLeft 1 10802) ||| (Nat.shiftLeft 1 15251)), (decodePositions 25 0x412a07be80f7b81ef183de0076240aaa8152202a3004ec40674c0b7d005a2006b800d200172802e2005c200b7c016b002d10002800038000180000), (decodePositions 4 0x33b606748016f002d3), (decodePositions 12 0x77360ee601dc903b8f05a260b4280cb181960032b40655c0a1d81432), (decodePositions 25 0x412a07be80f7b81ef183de0076240aaa8152202a3004ec40674c0b7d005a2006b800d200172802e2005c200b7c016b002d10002800038000180000), ((Nat.shiftLeft 1 6491) ||| (Nat.shiftLeft 1 10802) ||| (Nat.shiftLeft 1 15251)), ((Nat.shiftLeft 1 722)), (decodePositions 6 0x1dc982a32033b606748016f002d3), (decodePositions 4 0x77260a8c80cad8034a), (decodePositions 25 0x4133077300ee3c1d8d82d1305a200b428168382ab304ed6067740ced019d9033ae067380ce481960032ae05c0c0a1d8143802864050bc02d5802d2), ((Nat.shiftLeft 1 6611)), (decodePositions 28 0x7cd60f9881dcf83b9a0772e0ee501dc883b8c076460ec6816c582d82055760aac8151d819d6033960659c0cb10195f032b8065640caa013c30277400d4c004580082), (decodePositions 12 0x77360ee601dc903b8f05a260b4280cb181960032b40655c0a1d81432), (decodePositions 4 0x33b606748016f002d3), (decodePositions 6 0x1dc982a32033b606748016f002d3), ((Nat.shiftLeft 1 722)), (decodePositions 12 0x7bdc0f78c152202a3e054660a8c001ae003560069600d20000700003), (decodePositions 4 0x33b606748016f002d3), (decodePositions 25 0x4133077300ee3c1d8d82d1305a200b428168382ab304ed6067740ced019d9033ae067380ce481960032ae05c0c0a1d8143802864050bc02d5802d2), ((Nat.shiftLeft 1 842) ||| (Nat.shiftLeft 1 10802) ||| (Nat.shiftLeft 1 15251))], [⟨(some 0), 1386, 0, false, 1386⟩, ⟨(some 1), 15434, 9, false, 1386⟩, ⟨(some 2), 3950, 10, true, 1111⟩, ⟨(some 3), 4580, 10, true, 1386⟩, ⟨(some 4), 1709, 10, true, 1312⟩, ⟨(some 6), 25994, 4, true, 1386⟩, ⟨(some 8), 1050, 0, false, 1050⟩, ⟨(some 9), 32474, 9, false, 1050⟩], 0x121a5b0060601185300606c0c0234b090c2808048696c0d8034b09004181b00606⟩,
    0⟩,
  ⟨⟨1039, 0, []⟩,
    ⟨1039, rawLanesWithFallback 1039 0 #v[((Nat.shiftLeft 1 1371) ||| (Nat.shiftLeft 1 32963)), ((Nat.shiftLeft 1 1178) ||| (Nat.shiftLeft 1 1383)), 0, 0, ((Nat.shiftLeft 1 1178) ||| (Nat.shiftLeft 1 11451)), ((Nat.shiftLeft 1 1371) ||| (Nat.shiftLeft 1 32963)), ((Nat.shiftLeft 1 24034) ||| (Nat.shiftLeft 1 32971)), 0, ((Nat.shiftLeft 1 1371) ||| (Nat.shiftLeft 1 32963)), ((Nat.shiftLeft 1 1178) ||| (Nat.shiftLeft 1 11451)), 0, 0, ((Nat.shiftLeft 1 24034) ||| (Nat.shiftLeft 1 32483)), ((Nat.shiftLeft 1 1371) ||| (Nat.shiftLeft 1 32963)), 0, 0, 0, ((Nat.shiftLeft 1 24034) ||| (Nat.shiftLeft 1 32971)), 0, 0, 0, ((Nat.shiftLeft 1 1178) ||| (Nat.shiftLeft 1 1383)), ((Nat.shiftLeft 1 1371) ||| (Nat.shiftLeft 1 32963)), ((Nat.shiftLeft 1 24034) ||| (Nat.shiftLeft 1 32483))], [⟨none, 1039, 0, false, 1039⟩, ⟨(some 2), 3945, 10, true, 1355⟩, ⟨(some 3), 4571, 10, true, 946⟩, ⟨(some 6), 25999, 4, false, 7729⟩, ⟨(some 8), 1048, 0, false, 1048⟩, ⟨(some 9), 32479, 13, false, 1039⟩], 0x100047000000000030000000000040810000000400110018004081000000300008⟩,
    0⟩,
  ⟨⟨1048, 0, []⟩,
    ⟨1048, rawLanesWithFallback 1048 0 #v[0, ((Nat.shiftLeft 1 1191) ||| (Nat.shiftLeft 1 1370)), 0, 0, ((Nat.shiftLeft 1 1370) ||| (Nat.shiftLeft 1 11259)), ((Nat.shiftLeft 1 1179) ||| (Nat.shiftLeft 1 24035)), ((Nat.shiftLeft 1 24043) ||| (Nat.shiftLeft 1 32962)), ((Nat.shiftLeft 1 1179) ||| (Nat.shiftLeft 1 24035)), ((Nat.shiftLeft 1 1179) ||| (Nat.shiftLeft 1 24035)), ((Nat.shiftLeft 1 1370) ||| (Nat.shiftLeft 1 11259)), 0, 0, ((Nat.shiftLeft 1 23795) ||| (Nat.shiftLeft 1 32962)), ((Nat.shiftLeft 1 1179) ||| (Nat.shiftLeft 1 24035)), 0, 0, ((Nat.shiftLeft 1 1179) ||| (Nat.shiftLeft 1 24035)), ((Nat.shiftLeft 1 24043) ||| (Nat.shiftLeft 1 32962)), 0, 0, 0, ((Nat.shiftLeft 1 1191) ||| (Nat.shiftLeft 1 1370)), ((Nat.shiftLeft 1 1179) ||| (Nat.shiftLeft 1 24035)), ((Nat.shiftLeft 1 23795) ||| (Nat.shiftLeft 1 32962))], [⟨none, 1048, 0, false, 1048⟩, ⟨(some 2), 3940, 10, false, 747⟩, ⟨(some 3), 4575, 10, true, 1138⟩, ⟨(some 6), 26008, 8, true, 12866⟩, ⟨(some 8), 1039, 0, false, 1039⟩, ⟨(some 9), 32488, 13, false, 1048⟩], 0x100047000000000030001000000040810000000400110118004081000000300000⟩,
    0⟩,
  ⟨⟨1050, 0, []⟩,
    ⟨1050, rawLanesWithFallback 1050 0 #v[((Nat.shiftLeft 1 843) ||| (Nat.shiftLeft 1 15250)), 0, 0, (decodePositions 4 0xf06219084091b00ae6), 0, 0, 0, ((Nat.shiftLeft 1 843) ||| (Nat.shiftLeft 1 15250)), 0, 0, 0, 0, 0, 0, (decodePositions 4 0xf06219084091b00ae6), 0, ((Nat.shiftLeft 1 843) ||| (Nat.shiftLeft 1 15250)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1370, 4, true, 308⟩, ⟨(some 1), 15450, 2, true, 308⟩, ⟨(some 4), 1717, 10, true, 1291⟩], 0x20000018000000000000000000c0000000000c00000006⟩,
    0⟩,
  ⟨⟨1093, 0, []⟩,
    ⟨1093, rawLanesWithFallback 1093 0 #v[0, ((Nat.shiftLeft 1 1321) ||| (Nat.shiftLeft 1 37928)), ((Nat.shiftLeft 1 1321) ||| (Nat.shiftLeft 1 33793)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15606) ||| (Nat.shiftLeft 1 37928)), 0, ((Nat.shiftLeft 1 15606) ||| (Nat.shiftLeft 1 33793)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1208, 6, false, 182⟩, ⟨(some 1), 15493, 11, true, 747⟩], 0x200000c00000000000000000000000000000000001801000⟩,
    0⟩,
  ⟨⟨1099, 0, []⟩,
    ⟨1099, rawLanesWithFallback 1099 0 #v[0, ((Nat.shiftLeft 1 1201) ||| (Nat.shiftLeft 1 2744)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1201) ||| (Nat.shiftLeft 1 17857)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15606) ||| (Nat.shiftLeft 1 17857)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2744) ||| (Nat.shiftLeft 1 15606))], [⟨(some 0), 1203, 4, true, 182⟩, ⟨(some 1), 15499, 11, false, 747⟩], 0xc000000000000000200000000000006000000000000000000000000000001000⟩,
    0⟩,
  ⟨⟨1111, 0, []⟩,
    ⟨1111, rawLanesWithFallback 1111 0 #v[((Nat.shiftLeft 1 1397) ||| (Nat.shiftLeft 1 7067)), ((Nat.shiftLeft 1 1153) ||| (Nat.shiftLeft 1 1361)), ((Nat.shiftLeft 1 1153) ||| (Nat.shiftLeft 1 1361) ||| (Nat.shiftLeft 1 11477)), ((Nat.shiftLeft 1 7067)), (decodePositions 4 0x59aa06e600d5500481), (decodePositions 26 0x46b1087da0f0ca12f68204b84084080d80fcbc1eda82cd2059780adfc09928055800a9401498027180493008ba010b8020e00406005180095c01220014f), ((Nat.shiftLeft 1 6826) ||| (Nat.shiftLeft 1 7027)), 0, ((Nat.shiftLeft 1 7067)), 0, 0, (decodePositions 4 0x59aa015c802a880481), (decodePositions 4 0x7ab606dcc02b900551), ((Nat.shiftLeft 1 1397)), 0, ((Nat.shiftLeft 1 6826) ||| (Nat.shiftLeft 1 7027)), ((Nat.shiftLeft 1 1397) ||| (Nat.shiftLeft 1 7067)), ((Nat.shiftLeft 1 1153) ||| (Nat.shiftLeft 1 1361)), (decodePositions 4 0x7ab606e600db981aaa), ((Nat.shiftLeft 1 1397)), 0, ((Nat.shiftLeft 1 6826) ||| (Nat.shiftLeft 1 7027)), (decodePositions 26 0x4ead898480f8500f5601e8783ce8074500bd3017a482f0105da80b1ec123581c020378c06d840da881b240362a06b7c0d5881a8202cc6059680ad781588), 0], [⟨none, 1111, 0, false, 1111⟩, ⟨(some 0), 1312, 0, false, 1312⟩, ⟨(some 1), 15511, 11, false, 1111⟩, ⟨(some 2), 3996, 9, false, 2604⟩, ⟨(some 3), 4724, 10, false, 2587⟩, ⟨(some 4), 1828, 0, false, 1828⟩, ⟨(some 6), 26329, 4, true, 1978⟩, ⟨(some 8), 883, 0, false, 883⟩, ⟨(some 9), 32809, 1, false, 9294⟩], 0x1a1b0000001181b0008000200040406c0c000000100018030b20604000700010⟩,
    0⟩,
  ⟨⟨1120, 0, []⟩,
    ⟨1120, rawLanesWithFallback 1120 0 #v[0, 0, 0, (decodePositions 12 0x11f762359044ad887dc104141821c166a026d402646015cc02a800480), 0, 0, 0, 0, 0, (decodePositions 4 0x11ac621f6c099200574), 0, (decodePositions 4 0x13ab42612446b180574), (decodePositions 4 0x13ab4261241d1481b9a), 0, (decodePositions 12 0x13ab226a844c25092a7118f41c310271083d5a0745406e640db901aab), (decodePositions 4 0x10fb60e8a40dcd01324), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1303, 0, false, 1303⟩, ⟨(some 1), 15520, 11, false, 1120⟩, ⟨(some 2), 4007, 10, true, 3767⟩, ⟨(some 3), 4704, 10, false, 3978⟩, ⟨(some 4), 1833, 10, false, 1193⟩, ⟨(some 6), 26345, 1, false, 11733⟩, ⟨(some 8), 878, 0, false, 878⟩, ⟨(some 9), 32825, 4, false, 6401⟩], 0x11818000100400004000000000000000c0c00000000⟩,
    0⟩,
  ⟨⟨1138, 0, []⟩,
    ⟨1138, rawLanesWithFallback 1138 0 #v[((Nat.shiftLeft 1 1373) ||| (Nat.shiftLeft 1 23792)), ((Nat.shiftLeft 1 1385)), 0, 0, ((Nat.shiftLeft 1 1177) ||| (Nat.shiftLeft 1 32478)), (decodePositions 10 0x47a2075ad0e9d21d0a4336b8130b018b6013780266804a5), ((Nat.shiftLeft 1 23805)), 0, ((Nat.shiftLeft 1 1373)), ((Nat.shiftLeft 1 1385) ||| (Nat.shiftLeft 1 23805)), 0, 0, 0, ((Nat.shiftLeft 1 23792)), 0, 0, ((Nat.shiftLeft 1 1373) ||| (Nat.shiftLeft 1 23792)), ((Nat.shiftLeft 1 1177) ||| (Nat.shiftLeft 1 1385)), 0, 0, 0, ((Nat.shiftLeft 1 23805) ||| (Nat.shiftLeft 1 32478)), (decodePositions 10 0x4d8107eee0e71a1ce2036eb03d10074e20ced0161701b4e), 0], [⟨none, 1138, 0, false, 1138⟩, ⟨(some 0), 1286, 9, false, 878⟩, ⟨(some 2), 4041, 10, false, 1197⟩, ⟨(some 3), 4789, 10, false, 1891⟩, ⟨(some 6), 26308, 14, false, 1891⟩, ⟨(some 8), 946, 0, false, 946⟩, ⟨(some 9), 32788, 12, false, 12866⟩], 0xa0b000000000030001000000008000000002000800000050920000000000808⟩,
    0⟩
]

theorem mdmlmPhaseRows6_1_checked : mdmlmPhaseRows6_1.all (fun row => row.check mdmlmPhaseLayer5) = true := by
  decide +kernel

theorem mdmlmPhaseRows6_1_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows6_1 c).Sound 6 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer5_sound mdmlmPhaseRows6_1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
