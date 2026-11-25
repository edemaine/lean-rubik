module

public import Rubik.OddHTMRoutedMDMLMLayer5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows6_5 : List RawMixedReplayRow := [
  ⟨⟨5800, 0, []⟩,
    ⟨5800, rawLanesWithFallback 5800 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24694) ||| (Nat.shiftLeft 1 37475)), 0, ((Nat.shiftLeft 1 21542) ||| (Nat.shiftLeft 1 37475)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36184) ||| (Nat.shiftLeft 1 37475))], [⟨(some 8), 36641, 6, false, 8819⟩, ⟨(some 9), 7756, 0, false, 7756⟩], 0x4000000000000000300000c0000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5821, 0, []⟩,
    ⟨5821, rawLanesWithFallback 5821 0 #v[0, 0, (decodePositions 4 0x1380a236ec2a2b053ff), 0, 0, (decodePositions 12 0x13a6e2705c4e0208dbd11b52151642a27053fe0a7da149fc191681235), 0, 0, 0, 0, 0, 0, (decodePositions 4 0xada61515829ff85139), 0, 0, ((Nat.shiftLeft 1 37066)), 0, 0, (decodePositions 4 0x12194242002b6985139), 0, 0, 0, (decodePositions 12 0x121a22431848420908111f2015b942b688513d0a27014060268081e99), (decodePositions 4 0x1380a24328484008dbb)], [⟨none, 5821, 0, false, 5821⟩, ⟨(some 0), 5840, 6, true, 1312⟩, ⟨(some 1), 10261, 2, true, 1312⟩, ⟨(some 8), 36613, 1, true, 1138⟩, ⟨(some 9), 7729, 0, false, 7729⟩], 0x40d818000000018180000000200000406000000000000000030300000181800000⟩,
    0⟩,
  ⟨⟨5824, 0, []⟩,
    ⟨5824, rawLanesWithFallback 5824 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x139ee2498c4760053ae), 0, 0, 0, (decodePositions 4 0xf976181701ccd01215), 0, (decodePositions 4 0x139ee2498c3e5d8399a), 0, 0, 0, 0, 0, (decodePositions 4 0x139ee2498c3e5d8399a)], [⟨(some 2), 9187, 11, true, 6797⟩, ⟨(some 7), 25961, 15, true, 6797⟩], 0x200000000000000000400001000000000200000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5828, 0, []⟩,
    ⟨5828, rawLanesWithFallback 5828 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21027) ||| (Nat.shiftLeft 1 36283)), 0, ((Nat.shiftLeft 1 16552) ||| (Nat.shiftLeft 1 36283)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16507) ||| (Nat.shiftLeft 1 36283))], [⟨(some 8), 36620, 1, true, 1436⟩, ⟨(some 9), 7751, 0, false, 7751⟩], 0x4000000000000000300000c0000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5829, 0, []⟩,
    ⟨5829, rawLanesWithFallback 5829 0 #v[0, (decodePositions 4 0x1050214ebc27a080111), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21423) ||| (Nat.shiftLeft 1 33409)), 0, 0, 0, ((Nat.shiftLeft 1 273) ||| (Nat.shiftLeft 1 20289)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5833, 3, true, 202⟩, ⟨(some 1), 10269, 2, true, 1259⟩], 0xc0000000000c000000000000000000000000003000⟩,
    0⟩,
  ⟨⟨5849, 0, []⟩,
    ⟨5849, rawLanesWithFallback 5849 0 #v[((Nat.shiftLeft 1 5315) ||| (Nat.shiftLeft 1 21343)), (decodePositions 4 0xa85e0c66409e980113), 0, 0, 0, ((Nat.shiftLeft 1 5315) ||| (Nat.shiftLeft 1 21343)), 0, 0, 0, ((Nat.shiftLeft 1 12697) ||| (Nat.shiftLeft 1 21551)), 0, 0, 0, ((Nat.shiftLeft 1 5315) ||| (Nat.shiftLeft 1 21343)), ((Nat.shiftLeft 1 5315)), 0, ((Nat.shiftLeft 1 5315) ||| (Nat.shiftLeft 1 21343)), 0, 0, ((Nat.shiftLeft 1 21343)), 0, 0, 0, ((Nat.shiftLeft 1 275) ||| (Nat.shiftLeft 1 5075))], [⟨(some 2), 9233, 6, true, 6117⟩, ⟨(some 3), 9977, 15, true, 1259⟩, ⟨(some 7), 26008, 8, true, 12866⟩], 0x200000000000100000010000002088000000000800000000008800000000004008⟩,
    0⟩,
  ⟨⟨5854, 0, []⟩,
    ⟨5854, rawLanesWithFallback 5854 0 #v[((Nat.shiftLeft 1 18995) ||| (Nat.shiftLeft 1 21087)), (decodePositions 4 0xa4cc14978292e85253), 0, (decodePositions 10 0x46ab87bdb0a6fc14dcc293105252063660c27c184900f4b), (decodePositions 4 0xf306152dc29bf83093), ((Nat.shiftLeft 1 21087)), (decodePositions 4 0x9476128c8251804a2d), ((Nat.shiftLeft 1 18995) ||| (Nat.shiftLeft 1 21087)), ((Nat.shiftLeft 1 18995)), ((Nat.shiftLeft 1 31107)), ((Nat.shiftLeft 1 18995)), 0, (decodePositions 4 0xf9a41250c22d90366b), ((Nat.shiftLeft 1 18995)), (decodePositions 10 0x3e6d07cd30f7c414008251d04a2a09296125082489831ba), (decodePositions 4 0xf9a4152dc1b3583093), 0, (decodePositions 4 0x9476128c8251804a2d), (decodePositions 4 0xf30614dfc24a1845b2), 0, 0, (decodePositions 4 0xa4cc14978292e85253), ((Nat.shiftLeft 1 21087)), ((Nat.shiftLeft 1 13931) ||| (Nat.shiftLeft 1 17842) ||| (Nat.shiftLeft 1 31954))], [⟨none, 5854, 0, false, 5854⟩, ⟨(some 0), 5813, 4, true, 1987⟩, ⟨(some 2), 9238, 14, false, 6950⟩, ⟨(some 3), 9982, 14, true, 1291⟩, ⟨(some 5), 1050, 0, false, 1050⟩, ⟨(some 8), 36695, 8, true, 6401⟩], 0x2040200000000202000001090808010000020008100101000801048400020008⟩,
    0⟩,
  ⟨⟨5897, 0, []⟩,
    ⟨5897, rawLanesWithFallback 5897 0 #v[0, 0, ((Nat.shiftLeft 1 20920) ||| (Nat.shiftLeft 1 36112)), 0, (decodePositions 4 0x1291223440309b851b8), 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x1291223440309b851b8), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20920) ||| (Nat.shiftLeft 1 36112)), 0, 0, 0, 0, 0], [⟨(some 8), 36469, 2, true, 9286⟩, ⟨(some 9), 7397, 0, false, 7397⟩], 0x18000000000000000600000000000000000000060000180000000⟩,
    0⟩,
  ⟨⟨5903, 0, []⟩,
    ⟨5903, rawLanesWithFallback 5903 0 #v[((Nat.shiftLeft 1 19303) ||| (Nat.shiftLeft 1 21271)), (decodePositions 8 0xf552157842a0b853290a64e14c64295883169), 0, 0, 0, ((Nat.shiftLeft 1 19303) ||| (Nat.shiftLeft 1 21271)), (decodePositions 8 0xf93c12f1825bb84b690968e127f8226c837b6), 0, ((Nat.shiftLeft 1 19303) ||| (Nat.shiftLeft 1 21271)), (decodePositions 8 0xf552157842a0b853290a64e14c64295883169), ((Nat.shiftLeft 1 19303) ||| (Nat.shiftLeft 1 21271)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19303) ||| (Nat.shiftLeft 1 21271)), 0, 0, ((Nat.shiftLeft 1 19303) ||| (Nat.shiftLeft 1 21271)), 0, 0, 0, (decodePositions 8 0xf93c12f1825bb84b690968e127f8226c837b6)], [⟨(some 2), 8726, 9, false, 883⟩, ⟨(some 3), 9950, 8, true, 6310⟩, ⟨(some 4), 7094, 8, true, 5854⟩, ⟨(some 5), 883, 0, false, 883⟩, ⟨(some 7), 26059, 1, true, 5854⟩], 0x240000000000300000002000000000000000060900280001201400000000024008⟩,
    0⟩,
  ⟨⟨5921, 0, []⟩,
    ⟨5921, rawLanesWithFallback 5921 0 #v[0, (decodePositions 4 0x11cb01847c29a501277), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xf8b01847c1d5d01277), 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x13ab424d403e2c03aba)], [⟨(some 2), 8687, 13, false, 3767⟩, ⟨(some 7), 26104, 1, true, 6040⟩], 0x200000000000000000000001000000000000000000000000000000000000004000⟩,
    0⟩,
  ⟨⟨5924, 0, []⟩,
    ⟨5924, rawLanesWithFallback 5924 0 #v[0, 0, ((Nat.shiftLeft 1 21321) ||| (Nat.shiftLeft 1 33513)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21321) ||| (Nat.shiftLeft 1 33513)), 0, 0, 0, 0, 0], [⟨(some 0), 5976, 8, false, 33⟩, ⟨(some 1), 10124, 11, false, 1820⟩], 0x180000000000000000000000000000000000000000001800000⟩,
    0⟩,
  ⟨⟨5939, 0, []⟩,
    ⟨5939, rawLanesWithFallback 5939 0 #v[0, 0, 0, 0, (decodePositions 4 0xc2e414f8029dc05019), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20505) ||| (Nat.shiftLeft 1 24946)), 0, ((Nat.shiftLeft 1 21432) ||| (Nat.shiftLeft 1 24946)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20505) ||| (Nat.shiftLeft 1 21432))], [⟨(some 4), 7136, 0, false, 7136⟩, ⟨(some 5), 845, 4, false, 352⟩], 0x40000000000000001000008000000000000000000000000000004000000000000⟩,
    0⟩,
  ⟨⟨5961, 0, []⟩,
    ⟨5961, rawLanesWithFallback 5961 0 #v[0, (decodePositions 4 0x138b621bc042a1058cd), 0, 0, 0, 0, (decodePositions 4 0x138b621bc042a1058cd), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xf73a19f2c29cb05326), 0, 0, 0, (decodePositions 4 0xf73a19f2c29cb05326), 0, 0], [⟨(some 3), 9850, 15, true, 1303⟩, ⟨(some 6), 21073, 12, true, 1303⟩], 0x400000000000800000000000000000000000000002000000000000008000⟩,
    0⟩,
  ⟨⟨5996, 0, []⟩,
    ⟨5996, rawLanesWithFallback 5996 0 #v[0, (decodePositions 5 0x57af0a83213b1c0a5f8001f), 0, ((Nat.shiftLeft 1 21547)), (decodePositions 4 0x11a20195c02a0c851b8), 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x11a201506428dc051a8), ((Nat.shiftLeft 1 21341)), ((Nat.shiftLeft 1 21341)), 0, ((Nat.shiftLeft 1 21341) ||| (Nat.shiftLeft 1 21547)), (decodePositions 6 0x468807c890a370146a02583830e1), 0, 0, 0, (decodePositions 6 0x468807c890cae0146e02583830e1), ((Nat.shiftLeft 1 21547)), (decodePositions 7 0x1f2242bd784ec70960e0c3840a5f8001f)], [⟨none, 5996, 0, false, 5996⟩, ⟨(some 2), 8657, 13, false, 165⟩, ⟨(some 3), 9932, 1, false, 8204⟩, ⟨(some 4), 7169, 0, false, 7169⟩, ⟨(some 5), 939, 10, true, 299⟩, ⟨(some 6), 21104, 8, false, 6051⟩, ⟨(some 7), 26157, 1, true, 6405⟩, ⟨(some 8), 36428, 4, false, 9286⟩], 0x38210150000000001040100000802030000000000000000000002500400000c800⟩,
    0⟩,
  ⟨⟨6040, 0, []⟩,
    ⟨6040, rawLanesWithFallback 6040 0 #v[0, 0, 0, 0, (decodePositions 4 0x11b1a183b42a0a811b6), 0, 0, 0, 0, (decodePositions 4 0x11b1a183b42a0a811b6), 0, (decodePositions 4 0x135a02522446c685415), 0, 0, 0, ((Nat.shiftLeft 1 14406) ||| (Nat.shiftLeft 1 32262)), 0, 0, (decodePositions 4 0x135a02522446c685415), 0, 0, 0, 0, ((Nat.shiftLeft 1 14406) ||| (Nat.shiftLeft 1 32262))], [⟨none, 6040, 0, false, 6040⟩, ⟨(some 2), 8973, 14, false, 6113⟩, ⟨(some 3), 9718, 14, false, 1193⟩, ⟨(some 4), 6723, 9, true, 5821⟩, ⟨(some 7), 26345, 1, false, 11733⟩], 0x2000000000000200000000200000000040000800000000000001000000000000⟩,
    0⟩,
  ⟨⟨6045, 0, []⟩,
    ⟨6045, rawLanesWithFallback 6045 0 #v[0, (decodePositions 4 0x1069e1488c2800800c7), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 199) ||| (Nat.shiftLeft 1 20481)), 0, ((Nat.shiftLeft 1 20481) ||| (Nat.shiftLeft 1 33615)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 199) ||| (Nat.shiftLeft 1 33615))], [⟨(some 0), 6457, 3, false, 215⟩, ⟨(some 1), 10341, 11, false, 1509⟩], 0xc000000000000000200000c00000000000000000000000000000000000003000⟩,
    0⟩,
  ⟨⟨6051, 0, []⟩,
    ⟨6051, rawLanesWithFallback 6051 0 #v[0, ((Nat.shiftLeft 1 20289)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36708)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6451, 3, true, 2121⟩, ⟨(some 8), 36261, 1, true, 1197⟩], 0x200000000000000000000000000000001000⟩,
    0⟩,
  ⟨⟨6113, 0, []⟩,
    ⟨6113, rawLanesWithFallback 6113 0 #v[0, (decodePositions 6 0x4e9a08f930ab86149f029008501b), ((Nat.shiftLeft 1 21116)), 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x13a6823334293e05201), (decodePositions 6 0x48f508ccd0ab86149f029008501b), 0, 0, (decodePositions 32 0x124a62492847d208f9a118b82314844fd889f20fba61ef843c1f878210d39c1a21c34338644f0c206183e82a69054b40a04414010279984f2a073340c94c191982f8305ef4048ec00b18015a), 0, 0, (decodePositions 4 0x13a6823334293e05201), 0, 0, (decodePositions 4 0x13a68247a847c988ccd), 0, (decodePositions 4 0x13a68247a847c988ccd)], [⟨none, 6113, 0, false, 6113⟩, ⟨(some 0), 6390, 5, true, 2587⟩, ⟨(some 1), 10430, 11, false, 1978⟩, ⟨(some 2), 8903, 1, true, 3767⟩, ⟨(some 3), 9626, 11, true, 9066⟩, ⟨(some 4), 6797, 0, false, 6797⟩, ⟨(some 8), 36276, 3, false, 1891⟩, ⟨(some 9), 7301, 13, false, 3094⟩], 0x40c0001000000181800000c0c0000060602c000000000000000000000000407000⟩,
    0⟩,
  ⟨⟨6117, 0, []⟩,
    ⟨6117, rawLanesWithFallback 6117 0 #v[0, 0, 0, 0, (decodePositions 4 0x11e501ebe0338c052c8), ((Nat.shiftLeft 1 26380)), 0, (decodePositions 14 0x4d8109af4109342113c371206dcb0d1e218d702bbf857630aa5213e1c1ab083201), ((Nat.shiftLeft 1 26380)), 0, ((Nat.shiftLeft 1 21196)), 0, ((Nat.shiftLeft 1 21192)), ((Nat.shiftLeft 1 21196)), ((Nat.shiftLeft 1 26380)), ((Nat.shiftLeft 1 21192) ||| (Nat.shiftLeft 1 36648)), (decodePositions 6 0x47ab88f340f68e1ebd0336b852c7), 0, ((Nat.shiftLeft 1 26392) ||| (Nat.shiftLeft 1 31480)), 0, 0, 0, ((Nat.shiftLeft 1 21196)), 0], [⟨none, 6117, 0, false, 6117⟩, ⟨(some 0), 6385, 12, true, 3507⟩, ⟨(some 2), 8884, 15, false, 1820⟩, ⟨(some 3), 9639, 0, false, 9639⟩, ⟨(some 4), 6814, 0, false, 6814⟩, ⟨(some 6), 20996, 10, false, 8929⟩, ⟨(some 8), 36273, 8, false, 6117⟩, ⟨(some 9), 7318, 14, false, 471⟩], 0x2000000000180000210c0008008001000020000801040000860000000000000⟩,
    0⟩,
  ⟨⟨6163, 0, []⟩,
    ⟨6163, rawLanesWithFallback 6163 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 12 0xf8a61c2842b53856770a59614a3c2853827ff0367e038bc058c8039f), (decodePositions 12 0x1237023fcc3850856a70acee1429c25000411b077b60b06c071780b19), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6339, 8, true, 2039⟩, ⟨(some 1), 10487, 2, false, 1193⟩, ⟨(some 8), 36149, 9, false, 6446⟩, ⟨(some 9), 7628, 0, false, 7628⟩], 0x181a03000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6164, 0, []⟩,
    ⟨6164, rawLanesWithFallback 6164 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16020) ||| (Nat.shiftLeft 1 16044)), (decodePositions 4 0x11cc414ebc1f5603e94), 0, 0, ((Nat.shiftLeft 1 21423) ||| (Nat.shiftLeft 1 36450)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 36147, 1, true, 6416⟩, ⟨(some 9), 7630, 5, true, 1355⟩], 0xc0000000600c00000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6177, 0, []⟩,
    ⟨6177, rawLanesWithFallback 6177 0 #v[((Nat.shiftLeft 1 21396) ||| (Nat.shiftLeft 1 26572)), 0, 0, ((Nat.shiftLeft 1 21396)), (decodePositions 4 0xcfb019f2029cc05388), ((Nat.shiftLeft 1 26572)), 0, 0, ((Nat.shiftLeft 1 26572)), 0, ((Nat.shiftLeft 1 26572)), 0, (decodePositions 4 0x11cd01e8a033ec05398), ((Nat.shiftLeft 1 21396)), ((Nat.shiftLeft 1 21396)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26572)), 0, 0, ((Nat.shiftLeft 1 21396)), 0], [⟨(some 2), 9082, 11, true, 6416⟩, ⟨(some 3), 9833, 11, true, 6117⟩, ⟨(some 4), 6858, 5, false, 747⟩, ⟨(some 6), 21177, 9, true, 6117⟩, ⟨(some 8), 36225, 8, false, 6177⟩, ⟨(some 9), 7647, 0, false, 7647⟩], 0x200000000100000000000002008600000080000800000000801004000000010⟩,
    0⟩,
  ⟨⟨6179, 0, []⟩,
    ⟨6179, rawLanesWithFallback 6179 0 #v[((Nat.shiftLeft 1 5623) ||| (Nat.shiftLeft 1 21396)), 0, 0, ((Nat.shiftLeft 1 21396)), 0, ((Nat.shiftLeft 1 21396)), 0, ((Nat.shiftLeft 1 5623) ||| (Nat.shiftLeft 1 21396)), ((Nat.shiftLeft 1 21396)), 0, ((Nat.shiftLeft 1 21396)), 0, 0, ((Nat.shiftLeft 1 21396)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21396)), 0, 0, 0, 0], [⟨(some 2), 9080, 6, true, 1197⟩, ⟨(some 3), 9828, 11, true, 6268⟩, ⟨(some 4), 6861, 11, true, 5849⟩, ⟨(some 7), 26189, 5, true, 6814⟩], 0x100000000000000080000000080001000100000800001000000008⟩,
    0⟩,
  ⟨⟨6183, 0, []⟩,
    ⟨6183, rawLanesWithFallback 6183 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21544) ||| (Nat.shiftLeft 1 39439)), 0, 0, 0, 0, 0, (decodePositions 4 0x1341e239a02e0105428), 0, 0, (decodePositions 4 0x1341e170080afb010a7), 0, ((Nat.shiftLeft 1 5622) ||| (Nat.shiftLeft 1 21397)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5622) ||| (Nat.shiftLeft 1 38913))], [⟨(some 2), 9094, 3, false, 6446⟩, ⟨(some 7), 26197, 6, false, 7136⟩, ⟨(some 8), 36231, 13, false, 6179⟩, ⟨(some 9), 7633, 0, false, 7633⟩], 0x2000000000000000080000c1000000600000000000000018000000000000000000⟩,
    0⟩,
  ⟨⟨6202, 0, []⟩,
    ⟨6202, rawLanesWithFallback 6202 0 #v[0, ((Nat.shiftLeft 1 22595) ||| (Nat.shiftLeft 1 25053)), 0, 0, ((Nat.shiftLeft 1 21039) ||| (Nat.shiftLeft 1 25053)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21039) ||| (Nat.shiftLeft 1 24993)), 0, ((Nat.shiftLeft 1 22595) ||| (Nat.shiftLeft 1 24993))], [⟨(some 3), 9738, 5, false, 1225⟩, ⟨(some 6), 21202, 8, false, 7136⟩], 0x100000400000000000000000000000000000000000000000000001000000008000⟩,
    0⟩,
  ⟨⟨6211, 0, []⟩,
    ⟨6211, rawLanesWithFallback 6211 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17123) ||| (Nat.shiftLeft 1 22849)), 0, 0, ((Nat.shiftLeft 1 6327) ||| (Nat.shiftLeft 1 22849)), 0, 0, ((Nat.shiftLeft 1 17123) ||| (Nat.shiftLeft 1 21412)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6327) ||| (Nat.shiftLeft 1 21412)), 0, 0, 0, 0, 0, 0], [⟨(some 3), 9731, 15, true, 1245⟩, ⟨(some 6), 21211, 3, false, 1245⟩], 0x800000000000010000000400000002000000000000000000⟩,
    0⟩,
  ⟨⟨6229, 0, []⟩,
    ⟨6229, rawLanesWithFallback 6229 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21039) ||| (Nat.shiftLeft 1 22900)), 0, 0, ((Nat.shiftLeft 1 22900) ||| (Nat.shiftLeft 1 40307)), 0, 0, ((Nat.shiftLeft 1 21039) ||| (Nat.shiftLeft 1 36385)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36385) ||| (Nat.shiftLeft 1 40307))], [⟨(some 8), 36137, 1, true, 5849⟩, ⟨(some 9), 7659, 0, false, 7659⟩], 0x4000000000000180000000c0000000400000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6239, 0, []⟩,
    ⟨6239, rawLanesWithFallback 6239 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20747) ||| (Nat.shiftLeft 1 29036)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20747) ||| (Nat.shiftLeft 1 21219)), 0, 0, ((Nat.shiftLeft 1 5625) ||| (Nat.shiftLeft 1 20747)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6268, 0, false, 6268⟩, ⟨(some 1), 10543, 11, false, 1951⟩], 0xc00000006000000000000000100000000000000000⟩,
    0⟩,
  ⟨⟨6268, 0, []⟩,
    ⟨6268, rawLanesWithFallback 6268 0 #v[((Nat.shiftLeft 1 5722) ||| (Nat.shiftLeft 1 21196)), 0, 0, ((Nat.shiftLeft 1 5722)), 0, ((Nat.shiftLeft 1 21196)), 0, ((Nat.shiftLeft 1 5722) ||| (Nat.shiftLeft 1 21196)), ((Nat.shiftLeft 1 21196)), 0, ((Nat.shiftLeft 1 5722)), 0, 0, ((Nat.shiftLeft 1 21196)), ((Nat.shiftLeft 1 5722)), 0, ((Nat.shiftLeft 1 5722) ||| (Nat.shiftLeft 1 21196)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9286, 0, false, 9286⟩, ⟨(some 3), 9519, 13, false, 8819⟩, ⟨(some 4), 6525, 7, false, 1259⟩, ⟨(some 7), 26458, 7, false, 9286⟩], 0x1000002080000000020001000100000800004000000008⟩,
    0⟩,
  ⟨⟨6273, 0, []⟩,
    ⟨6273, rawLanesWithFallback 6273 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34504) ||| (Nat.shiftLeft 1 34593)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21197) ||| (Nat.shiftLeft 1 34593)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5723) ||| (Nat.shiftLeft 1 34593))], [⟨(some 2), 9272, 8, false, 7882⟩, ⟨(some 7), 26451, 4, false, 2721⟩], 0x200000000000000200000000000000000000000000000004000000000000000000⟩,
    0⟩,
  ⟨⟨6310, 0, []⟩,
    ⟨6310, rawLanesWithFallback 6310 0 #v[0, (decodePositions 4 0xa63214b882962851c3), 0, 0, (decodePositions 4 0x97a212e0825b484ae2), 0, (decodePositions 4 0x97a212e0825b484ae2), 0, 0, (decodePositions 4 0xf61e15624295883003), 0, 0, (decodePositions 4 0xa63214b882962851c3), ((Nat.shiftLeft 1 19402)), 0, 0, 0, (decodePositions 4 0xfc4412f1822fd83819), 0, 0, 0, (decodePositions 4 0xf61e15624295883003), ((Nat.shiftLeft 1 21171)), (decodePositions 4 0xfc4412f1822fd83819)], [⟨(some 2), 9294, 0, false, 9294⟩, ⟨(some 4), 6542, 6, false, 1291⟩, ⟨(some 5), 1291, 0, false, 1291⟩, ⟨(some 7), 26442, 6, false, 9294⟩], 0x200020040000000000400000000004020000000800000001000002000000020000⟩,
    0⟩,
  ⟨⟨6346, 0, []⟩,
    ⟨6346, rawLanesWithFallback 6346 0 #v[((Nat.shiftLeft 1 21221) ||| (Nat.shiftLeft 1 32362)), 0, (decodePositions 8 0xfccc1f8883ec1052e20a562147d425c103035), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21221) ||| (Nat.shiftLeft 1 32362)), (decodePositions 4 0xa5c414ac428fa83035), 0, ((Nat.shiftLeft 1 21221) ||| (Nat.shiftLeft 1 32362)), 0, (decodePositions 4 0xfccc1f8883ec104b82), 0, 0, 0, (decodePositions 26 0x447f880e3101b41f8003542869900cdd617aa02f0e0575f0adde159e0299d852a60a52e1454c288f84c7f0940c0febc1f6703ebd07cde043fc055d803bf), 0, 0, (decodePositions 26 0x482908fd9111fe204a04071880da0ff9e1f8003e4187c750f8821dba43542869900adde159e028a98511f065200bf1417e002f9c05b020b244087f80abb), 0], [⟨(some 0), 6158, 6, true, 1193⟩, ⟨(some 1), 10665, 11, false, 2039⟩, ⟨(some 2), 9250, 1, false, 2587⟩, ⟨(some 3), 9489, 13, false, 5217⟩, ⟨(some 4), 6562, 7, false, 1312⟩, ⟨(some 5), 1312, 0, false, 1312⟩, ⟨(some 7), 26500, 4, false, 2587⟩, ⟨(some 8), 36565, 3, true, 1193⟩, ⟨(some 9), 7546, 14, false, 2039⟩], 0x1c1800000c1c00000000080000880000400a0000000000000000000018000008⟩,
    0⟩
]

theorem mdmlmPhaseRows6_5_checked : mdmlmPhaseRows6_5.all (fun row => row.check mdmlmPhaseLayer5) = true := by
  decide +kernel

theorem mdmlmPhaseRows6_5_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows6_5 c).Sound 6 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer5_sound mdmlmPhaseRows6_5_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
