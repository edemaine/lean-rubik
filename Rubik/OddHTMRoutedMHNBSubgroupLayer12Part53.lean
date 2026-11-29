module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_53 : List RawMixedReplayRow := [
  ⟨⟨1425, 0, []⟩, ⟨1425, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37437))], [⟨(some 9), 33032, 3, true, 7862⟩], 0x800000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1428, 0, []⟩, ⟨1428, #v[0, ((Nat.shiftLeft 1 17344)), ((Nat.shiftLeft 1 660)), 0, 0, 0, ((Nat.shiftLeft 1 660)), 0, 0, ((Nat.shiftLeft 1 17344)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 660) ||| (Nat.shiftLeft 1 26035)), 0, 0, 0, 0, 0, 0], [⟨(some 2), 3811, 3, false, 1435⟩, ⟨(some 7), 6423, 6, false, 6309⟩], 0x8400000000000000000000800000000200000000002004000⟩, 0⟩,
  ⟨⟨1430, 0, []⟩, ⟨1430, #v[((Nat.shiftLeft 1 7433)), ((Nat.shiftLeft 1 25693)), ((Nat.shiftLeft 1 5042)), ((Nat.shiftLeft 1 15469)), 0, 0, 0, ((Nat.shiftLeft 1 15469)), (decodePositions 5 0x77220b4ec109281e3681d09), 0, 0, ((Nat.shiftLeft 1 20125)), 0, (decodePositions 4 0xd6480cddc0e84807b0), ((Nat.shiftLeft 1 874) ||| (Nat.shiftLeft 1 1968)), ((Nat.shiftLeft 1 20125)), 0, 0, 0, ((Nat.shiftLeft 1 15469)), ((Nat.shiftLeft 1 15469) ||| (Nat.shiftLeft 1 30498)), ((Nat.shiftLeft 1 5042) ||| (Nat.shiftLeft 1 20125)), ((Nat.shiftLeft 1 874)), 0], [⟨(some 0), 994, 10, true, 975⟩, ⟨(some 1), 15830, 11, false, 922⟩, ⟨(some 8), 831, 0, true, 803⟩, ⟨(some 9), 33041, 4, false, 6087⟩], 0x1001004040080000000040100202000400000006060080000000000880100004⟩, 0⟩,
  ⟨⟨1432, 0, []⟩, ⟨1432, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 22870)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11323) ||| (Nat.shiftLeft 1 38600)), 0, 0, 0, ((Nat.shiftLeft 1 6141)), 0, ((Nat.shiftLeft 1 22870)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6141) ||| (Nat.shiftLeft 1 38600))], [⟨(some 1), 15832, 11, false, 928⟩, ⟨(some 2), 3813, 10, true, 1841⟩, ⟨(some 7), 6421, 0, false, 6421⟩, ⟨(some 8), 828, 0, false, 828⟩, ⟨(some 9), 33039, 4, false, 5973⟩], 0x810000000000000010000080000000000208000000000000000020000000000000⟩, 0⟩,
  ⟨⟨1433, 0, []⟩, ⟨1433, #v[0, 0, 0, ((Nat.shiftLeft 1 1428) ||| (Nat.shiftLeft 1 15929)), 0, ((Nat.shiftLeft 1 229) ||| (Nat.shiftLeft 1 31229)), 0, ((Nat.shiftLeft 1 37400)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 951)), 0, 0, 0], [⟨(some 0), 990, 9, true, 176⟩, ⟨(some 1), 15833, 11, false, 929⟩, ⟨(some 8), 829, 0, true, 811⟩, ⟨(some 9), 33038, 4, false, 6094⟩], 0x20000000000000000000000000000000004000030000080800000000⟩, 0⟩,
  ⟨⟨1435, 0, []⟩, ⟨1435, #v[((Nat.shiftLeft 1 3931)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30729)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3931) ||| (Nat.shiftLeft 1 23682)), 0], [⟨(some 0), 987, 0, false, 987⟩, ⟨(some 1), 15835, 2, true, 323⟩, ⟨(some 8), 827, 0, true, 783⟩], 0x810000000000000000000000800000000000000000000000000000000000200⟩, 0⟩,
  ⟨⟨1439, 0, []⟩, ⟨1439, #v[0, 0, 0, ((Nat.shiftLeft 1 19492)), ((Nat.shiftLeft 1 733)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9260)), 0, 0, 0, ((Nat.shiftLeft 1 23280)), 0, ((Nat.shiftLeft 1 9260)), 0, 0, 0, ((Nat.shiftLeft 1 19467) ||| (Nat.shiftLeft 1 30680) ||| (Nat.shiftLeft 1 37693)), 0, 0], [⟨(some 0), 988, 10, true, 976⟩, ⟨(some 2), 3806, 9, false, 902⟩, ⟨(some 7), 6419, 0, false, 6419⟩], 0x840000000000400000400000000010000000000000000000800400000000⟩, 0⟩,
  ⟨⟨1449, 0, []⟩, ⟨1449, #v[(decodePositions 11 0x258ac435e880d70f57a1d6402c7b0381006ffe0d2a008790003b), (decodePositions 9 0x9a4813172241d044e687da00df6216b5425ec80734), (decodePositions 22 0x4bca872f10c64017e7c2f7a85e020b39e134dc1fb5835cc05ebe0b5d011260224802cf8057a00a5c0148f028d8051400a1e810ac), (decodePositions 15 0x267c04ccf0962b101ae1eaf43ac806c40097ca0dffc15ce0278802934043c8001d80023), (decodePositions 23 0x26af0483a072f10dc841a574319005f9f0bdea1673c22fc840af06b980bd7c119a816c802cf8057a00a5c0148f028a0050f408560022c), (decodePositions 14 0x4ccf086bd1068c2035c362005f5f0ab0e12f9425d8037ff0695005268087900647), (decodePositions 8 0x1335c263a44c5c889bc108ca1bec4319005ad5), (decodePositions 9 0x985912c5621af4406b8759006ffe0d2a015ce016af), (decodePositions 12 0x133e021f583ac806ca80969e1063c1c120381006d200cfb00b578149a), (decodePositions 8 0x13578206383e4606fb10b94416b54143f02825), ((Nat.shiftLeft 1 5329) ||| (Nat.shiftLeft 1 19421) ||| (Nat.shiftLeft 1 19429)), (decodePositions 20 0x130161cbc4319005f9f0bdea179fc2ce7855640a2b812d0817b402f5f0447e086940e560167c02bd0052e00a4781450), (decodePositions 10 0x4d5e0888f110281fb503e4605ad50276e01d14038b80085), ((Nat.shiftLeft 1 5219) ||| (Nat.shiftLeft 1 34774)), (decodePositions 5 0x7e140db6a12f9425ee81f7a), (decodePositions 11 0x2602c319005ead0b5aa14d9c24bf02ab50339a050f4038b80040), (decodePositions 6 0x3f0a067570ab0e12f9425ee81f7a), (decodePositions 15 0x26af0406d87bd20d2fe18c802eff85cc9081380b7dc169b8287e031aa01c5c02e38022c), (decodePositions 17 0x99ae1102820638365506b8e0bd5a1732425a1045f906d440ba70144a023350276e01c5c004280040), (decodePositions 9 0x99f01333c261644b15880d70eb201b1001bff8149a), ((Nat.shiftLeft 1 5329) ||| (Nat.shiftLeft 1 19429) ||| (Nat.shiftLeft 1 32276)), ((Nat.shiftLeft 1 28593) ||| (Nat.shiftLeft 1 33108) ||| (Nat.shiftLeft 1 39496)), (decodePositions 16 0x133e0258ac43eb07e140eb201cfcc2faf85587097ca12f7420c783ae305ec60aab004de80072), (decodePositions 18 0x434087bd20d2ba18c802fcf85ef50b39e12244205783f6b05ebe0893011240223f0434a059f00a478146c)], [⟨(some 0), 1452, 0, false, 1452⟩, ⟨(some 1), 16689, 1, false, 5903⟩, ⟨(some 2), 1282, 0, false, 1282⟩, ⟨(some 3), 4281, 0, true, 1991⟩, ⟨(some 4), 4546, 5, false, 874⟩, ⟨(some 5), 21627, 13, false, 1282⟩, ⟨(some 7), 6531, 8, false, 874⟩, ⟨(some 8), 2996, 0, false, 2996⟩, ⟨(some 9), 31929, 5, false, 7408⟩], 0xccd91802604c0dc5837704c9dc303040687d80203626c0513b03036c0c09a03602⟩, 0⟩
]

private theorem mhnbReplayRows12_53_checked : mhnbReplayRows12_53.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_53_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_53 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_53_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
