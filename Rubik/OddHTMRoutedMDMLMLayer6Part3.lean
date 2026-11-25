module

public import Rubik.OddHTMRoutedMDMLMLayer5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows6_3 : List RawMixedReplayRow := [
  ⟨⟨1487, 0, []⟩,
    ⟨1487, rawLanesWithFallback 1487 0 #v[0, ((Nat.shiftLeft 1 2275) ||| (Nat.shiftLeft 1 2955)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17626) ||| (Nat.shiftLeft 1 18446)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1540, 4, false, 11⟩, ⟨(some 1), 16727, 9, false, 6177⟩], 0x200000000000000000000000000000000000000000001000⟩,
    0⟩,
  ⟨⟨1495, 0, []⟩,
    ⟨1495, rawLanesWithFallback 1495 0 #v[0, 0, ((Nat.shiftLeft 1 3524) ||| (Nat.shiftLeft 1 3673) ||| (Nat.shiftLeft 1 14353)), 0, ((Nat.shiftLeft 1 3673) ||| (Nat.shiftLeft 1 14353)), 0, 0, 0, 0, (decodePositions 4 0x905a07eb406fd80dc4), 0, 0, (decodePositions 4 0x905a07eb406fd80dc4), 0, 0, (decodePositions 4 0x905a08c88111981fad), 0, 0, (decodePositions 4 0x905a08c88111981fad), 0, 0, 0, 0, 0], [⟨none, 1495, 0, false, 1495⟩, ⟨(some 0), 1528, 0, false, 1528⟩, ⟨(some 1), 16735, 9, false, 5217⟩, ⟨(some 8), 2903, 13, true, 33⟩, ⟨(some 9), 31975, 5, false, 9286⟩], 0x181800000c0c00000406000002030000000000000100000400000⟩,
    0⟩,
  ⟨⟨1509, 0, []⟩,
    ⟨1509, rawLanesWithFallback 1509 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23845)), 0, ((Nat.shiftLeft 1 3411)), 0, 0, ((Nat.shiftLeft 1 23845)), ((Nat.shiftLeft 1 3411)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3411)), 0, 0, ((Nat.shiftLeft 1 23845)), 0], [⟨(some 2), 1259, 0, false, 1259⟩, ⟨(some 3), 4267, 10, false, 1436⟩, ⟨(some 4), 4500, 10, true, 1820⟩, ⟨(some 5), 21620, 13, true, 1820⟩], 0x20000000200000000000010010000000100000200000000000000000000000⟩,
    0⟩,
  ⟨⟨1528, 0, []⟩,
    ⟨1528, rawLanesWithFallback 1528 0 #v[0, 0, (decodePositions 8 0x114481bf7012ae024e804950035a0069200c58), (decodePositions 27 0x1d26039d6873a90e6c01c3d4370204d3b075000e8001c200381004f500993812ea8258c049c808c8c0a7a013bc0228004398072c00e4701c2202e3c002700049), 0, (decodePositions 27 0x25d384b9e8971812b1823ad445fe0841b075000e1001c08034a804f5004500087300e5801c8e0384406e280d6c01a9202f5005c780a9100410001f0002700049), 0, ((Nat.shiftLeft 1 3436) ||| (Nat.shiftLeft 1 9444)), ((Nat.shiftLeft 1 3436) ||| (Nat.shiftLeft 1 9444)), 0, ((Nat.shiftLeft 1 3436)), (decodePositions 4 0xdfb8035a0069200c58), 0, ((Nat.shiftLeft 1 9444)), ((Nat.shiftLeft 1 3436) ||| (Nat.shiftLeft 1 9444)), (decodePositions 4 0x11448095701274024a8), ((Nat.shiftLeft 1 3436) ||| (Nat.shiftLeft 1 9444)), 0, 0, ((Nat.shiftLeft 1 3436)), 0, 0, ((Nat.shiftLeft 1 9444)), 0], [⟨none, 1528, 0, false, 1528⟩, ⟨(some 0), 1495, 0, false, 1495⟩, ⟨(some 1), 16768, 0, true, 6040⟩, ⟨(some 2), 1312, 0, false, 1312⟩, ⟨(some 3), 4216, 15, false, 1828⟩, ⟨(some 4), 4461, 10, true, 1978⟩, ⟨(some 5), 21677, 13, true, 1978⟩, ⟨(some 7), 6562, 7, false, 1312⟩, ⟨(some 8), 2971, 7, false, 1495⟩, ⟨(some 9), 32008, 7, true, 6040⟩], 0x40000000200000020010140008002000040002808000313800c8e42000000⟩,
    0⟩,
  ⟨⟨1547, 0, []⟩,
    ⟨1547, rawLanesWithFallback 1547 0 #v[((Nat.shiftLeft 1 3461) ||| (Nat.shiftLeft 1 32515)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3461) ||| (Nat.shiftLeft 1 32515)), ((Nat.shiftLeft 1 32515)), 0, ((Nat.shiftLeft 1 3461)), 0, 0, ((Nat.shiftLeft 1 32515)), ((Nat.shiftLeft 1 3461)), 0, ((Nat.shiftLeft 1 3461) ||| (Nat.shiftLeft 1 32515)), 0, 0, ((Nat.shiftLeft 1 3461)), 0, 0, ((Nat.shiftLeft 1 32515)), 0], [⟨(some 2), 1208, 6, false, 182⟩, ⟨(some 3), 4304, 10, true, 1951⟩, ⟨(some 4), 4523, 10, true, 2121⟩, ⟨(some 5), 21719, 13, true, 2121⟩], 0x20000000200000002000010010000000100000200800000000000000000008⟩,
    0⟩,
  ⟨⟨1815, 0, []⟩,
    ⟨1815, rawLanesWithFallback 1815 0 #v[0, 0, ((Nat.shiftLeft 1 3588) ||| (Nat.shiftLeft 1 4058)), 0, ((Nat.shiftLeft 1 4058) ||| (Nat.shiftLeft 1 39147)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4058) ||| (Nat.shiftLeft 1 23203)), 0, 0, 0, 0, 0, 0], [⟨(some 8), 3110, 10, false, 1951⟩, ⟨(some 9), 32053, 4, false, 6268⟩], 0x30000000000000000000000000000000000020000180000000⟩,
    0⟩,
  ⟨⟨1820, 0, []⟩,
    ⟨1820, rawLanesWithFallback 1820 0 #v[((Nat.shiftLeft 1 2881) ||| (Nat.shiftLeft 1 24147)), (decodePositions 4 0x1009e1796405dc80b4d), 0, ((Nat.shiftLeft 1 24147)), 0, (decodePositions 10 0x23728409d07d1a0cba407f680d4d01a9201b04027200169), ((Nat.shiftLeft 1 24153) ||| (Nat.shiftLeft 1 32847)), (decodePositions 6 0x349e8484b065d20afb4036080169), 0, 0, ((Nat.shiftLeft 1 2881)), 0, 0, ((Nat.shiftLeft 1 2881) ||| (Nat.shiftLeft 1 24147)), 0, 0, ((Nat.shiftLeft 1 2881) ||| (Nat.shiftLeft 1 24147)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1920, 3, false, 108⟩, ⟨(some 2), 1138, 0, false, 1138⟩, ⟨(some 3), 4041, 10, false, 1197⟩, ⟨(some 4), 4789, 10, false, 1891⟩, ⟨(some 5), 21765, 10, false, 9639⟩, ⟨(some 7), 6789, 14, false, 6117⟩, ⟨(some 8), 3105, 10, false, 2721⟩], 0x2000000014000000100000000840211100008000084010⟩,
    0⟩,
  ⟨⟨1828, 0, []⟩,
    ⟨1828, rawLanesWithFallback 1828 0 #v[((Nat.shiftLeft 1 2952) ||| (Nat.shiftLeft 1 9928)), 0, (decodePositions 4 0xdbf00300005c600b64), 0, 0, (decodePositions 26 0x4c090964812abc255644a8808a180f7561e1301d71838bc06a800cf6009ce0116201f6203a2c06bf80c91018f4030c00513004fc0047c008b4009c00000), 0, ((Nat.shiftLeft 1 2952) ||| (Nat.shiftLeft 1 9928)), ((Nat.shiftLeft 1 2952) ||| (Nat.shiftLeft 1 9928)), 0, (decodePositions 26 0x4c090964812abc255644a8808a18090d011a301b8803540067b00aa10127082214040c807c0c0e3381c2e0280a05000064880c7a0186002898009c00000), 0, 0, 0, 0, (decodePositions 4 0x1181009b1013400259c), 0, 0, (decodePositions 4 0xdbf00300005c600b64), ((Nat.shiftLeft 1 2952) ||| (Nat.shiftLeft 1 9928)), 0, 0, 0, 0], [⟨(some 0), 2039, 0, false, 2039⟩, ⟨(some 1), 16954, 14, true, 1193⟩, ⟨(some 2), 1111, 0, false, 1111⟩, ⟨(some 3), 3996, 9, false, 2604⟩, ⟨(some 4), 4724, 10, false, 2587⟩, ⟨(some 5), 21772, 5, true, 1978⟩, ⟨(some 7), 6730, 14, false, 1312⟩, ⟨(some 8), 3042, 5, true, 1182⟩, ⟨(some 9), 32098, 13, true, 6797⟩], 0xa04000000001000000000001918000280800031300000002000020⟩,
    0⟩,
  ⟨⟨1886, 0, []⟩,
    ⟨1886, rawLanesWithFallback 1886 0 #v[0, 0, (decodePositions 35 0x20df841b9878320eca61c23838418685a0c58c0e6b01b970372306dce0db681b348350f0697c0d2cc1a478323a063780baf81759812ac024840476807e780f5101bbe0357c06a900d2e015b6029d0010f00213), 0, (decodePositions 6 0x1b6d02380046c4084ac07bd80d2e), 0, (decodePositions 6 0x2444036da0470008d8807bd80d52), 0, 0, (decodePositions 4 0x9110084ac06a900d2e), 0, (decodePositions 4 0x911008e0011b10212b), 0, 0, 0, ((Nat.shiftLeft 1 8491) ||| (Nat.shiftLeft 1 9058) ||| (Nat.shiftLeft 1 9088)), 0, (decodePositions 4 0x9110084ac06a900d2e), (decodePositions 4 0x911008e0011b10212b), 0, 0, 0, 0, 0], [⟨none, 1886, 0, false, 1886⟩, ⟨(some 0), 1978, 0, false, 1978⟩, ⟨(some 1), 16998, 9, true, 2587⟩, ⟨(some 2), 1182, 0, false, 1182⟩, ⟨(some 3), 3975, 10, false, 2638⟩, ⟨(some 4), 4751, 0, true, 2361⟩, ⟨(some 8), 3094, 0, false, 3094⟩, ⟨(some 9), 32124, 9, false, 1891⟩], 0x581000000200000000c0c002030000000380060600181c00000⟩,
    0⟩,
  ⟨⟨1891, 0, []⟩,
    ⟨1891, rawLanesWithFallback 1891 0 #v[((Nat.shiftLeft 1 3411) ||| (Nat.shiftLeft 1 18569)), ((Nat.shiftLeft 1 3409) ||| (Nat.shiftLeft 1 3429)), 0, (decodePositions 4 0xf3320840406b180ae3), ((Nat.shiftLeft 1 3409) ||| (Nat.shiftLeft 1 8451)), 0, ((Nat.shiftLeft 1 18562) ||| (Nat.shiftLeft 1 18566)), 0, 0, ((Nat.shiftLeft 1 3409) ||| (Nat.shiftLeft 1 8451)), ((Nat.shiftLeft 1 3411)), 0, ((Nat.shiftLeft 1 13457) ||| (Nat.shiftLeft 1 18562)), 0, (decodePositions 12 0xf0741bdc4268484acd09538121f824200463e0691408e0411b18212a), 0, 0, ((Nat.shiftLeft 1 18562) ||| (Nat.shiftLeft 1 18566)), 0, ((Nat.shiftLeft 1 3411)), 0, ((Nat.shiftLeft 1 3409) ||| (Nat.shiftLeft 1 3429)), 0, ((Nat.shiftLeft 1 13457) ||| (Nat.shiftLeft 1 18562))], [⟨(some 0), 1971, 4, true, 165⟩, ⟨(some 1), 17013, 11, false, 6405⟩, ⟨(some 3), 3971, 10, false, 1138⟩, ⟨(some 6), 27090, 11, false, 12866⟩, ⟨(some 8), 3080, 9, false, 1886⟩, ⟨(some 9), 32135, 3, false, 6113⟩], 0x100000010000040000200000181800010000040400000000100001000c00001006⟩,
    0⟩,
  ⟨⟨1926, 0, []⟩,
    ⟨1926, rawLanesWithFallback 1926 0 #v[0, 0, (decodePositions 8 0x10d4a20d083db18727d06db40984c07bd80d9d), 0, (decodePositions 4 0x106840db6807bd80d9d), 0, (decodePositions 4 0x106840db6807bd80d9d), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4423, 13, false, 1495⟩, ⟨(some 5), 22104, 12, false, 1495⟩], 0x1000002000018000000⟩,
    0⟩,
  ⟨⟨1951, 0, []⟩,
    ⟨1951, rawLanesWithFallback 1951 0 #v[0, 0, 0, ((Nat.shiftLeft 1 33117)), 0, 0, 0, ((Nat.shiftLeft 1 3557) ||| (Nat.shiftLeft 1 33117)), ((Nat.shiftLeft 1 33117)), 0, 0, 0, 0, ((Nat.shiftLeft 1 33117)), ((Nat.shiftLeft 1 33117)), 0, 0, 0, 0, ((Nat.shiftLeft 1 33117)), 0, 0, ((Nat.shiftLeft 1 33117)), 0], [⟨(some 2), 1355, 0, false, 1355⟩, ⟨(some 3), 3752, 9, false, 3446⟩, ⟨(some 4), 4354, 7, true, 33⟩, ⟨(some 5), 22135, 14, true, 7397⟩], 0x20000000800000000000004010000000000000200800000000008000000000⟩,
    0⟩,
  ⟨⟨1978, 0, []⟩,
    ⟨1978, rawLanesWithFallback 1978 0 #v[((Nat.shiftLeft 1 3533) ||| (Nat.shiftLeft 1 9837)), ((Nat.shiftLeft 1 3529) ||| (Nat.shiftLeft 1 3545)), (decodePositions 4 0xe07a0376406e480d09), 0, 0, (decodePositions 21 0x704f0e0781bde426de04d89091de04c94093c010c601bfe0376c06eb00dd501ba40373406e580d0f01a1003194053680a06), ((Nat.shiftLeft 1 9824) ||| (Nat.shiftLeft 1 9838)), ((Nat.shiftLeft 1 3533)), ((Nat.shiftLeft 1 3533)), 0, ((Nat.shiftLeft 1 3533)), (decodePositions 4 0xe07a0376406e480d09), 0, ((Nat.shiftLeft 1 3533)), ((Nat.shiftLeft 1 9837)), (decodePositions 4 0x1175a09c80133702660), 0, ((Nat.shiftLeft 1 3529) ||| (Nat.shiftLeft 1 3545)), (decodePositions 4 0x1175a09c80133702660), ((Nat.shiftLeft 1 3533)), 0, ((Nat.shiftLeft 1 9824) ||| (Nat.shiftLeft 1 9838)), (decodePositions 36 0x118c022eb045d4075e40ebc21be3426b60491d091700e7841ab20350004e4809c8413710266a04cd20999c13318265e04cb4098c41306025f5048d608e04117f021b4042b008454100f81ea103c5a076880ac601588), 0], [⟨none, 1978, 0, false, 1978⟩, ⟨(some 0), 1886, 0, false, 1886⟩, ⟨(some 1), 17105, 11, false, 6113⟩, ⟨(some 2), 1386, 0, false, 1386⟩, ⟨(some 3), 3781, 0, true, 2587⟩, ⟨(some 6), 27172, 8, false, 1978⟩, ⟨(some 8), 3378, 0, false, 3378⟩, ⟨(some 9), 32219, 2, false, 11733⟩], 0x1a38040000200200400001004004000010004000080020200c80000002004010⟩,
    0⟩,
  ⟨⟨1987, 0, []⟩,
    ⟨1987, rawLanesWithFallback 1987 0 #v[0, ((Nat.shiftLeft 1 3433)), ((Nat.shiftLeft 1 2877) ||| (Nat.shiftLeft 1 3433)), (decodePositions 12 0x4d78077040986811eb021bc041b007d580d7b018aa030e4059d80a10), 0, 0, ((Nat.shiftLeft 1 17914) ||| (Nat.shiftLeft 1 18538)), 0, 0, ((Nat.shiftLeft 1 3433) ||| (Nat.shiftLeft 1 17914)), (decodePositions 12 0x9c841378c26a304bcb095c21219823bd8460108a24113ec1c0e033d7), ((Nat.shiftLeft 1 17914) ||| (Nat.shiftLeft 1 18538)), 0, 0, 0, ((Nat.shiftLeft 1 3433)), 0, 0, ((Nat.shiftLeft 1 17914) ||| (Nat.shiftLeft 1 18538)), 0, 0, ((Nat.shiftLeft 1 2877) ||| (Nat.shiftLeft 1 3433)), 0, ((Nat.shiftLeft 1 2877) ||| (Nat.shiftLeft 1 18538))], [⟨none, 1987, 0, false, 1987⟩, ⟨(some 0), 1875, 10, false, 471⟩, ⟨(some 1), 17109, 11, false, 6117⟩, ⟨(some 3), 3776, 6, false, 878⟩, ⟨(some 6), 27191, 3, false, 6401⟩, ⟨(some 8), 3371, 10, true, 2158⟩, ⟨(some 9), 32226, 2, true, 5821⟩], 0xc0000100000020000000100000000000218100300000001000000c0404000800⟩,
    0⟩,
  ⟨⟨1999, 0, []⟩,
    ⟨1999, rawLanesWithFallback 1999 0 #v[0, 0, ((Nat.shiftLeft 1 3532) ||| (Nat.shiftLeft 1 4252)), 0, (decodePositions 4 0x104681c718084e00dcc), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3532) ||| (Nat.shiftLeft 1 29126)), 0, 0], [⟨(some 8), 3446, 0, false, 3446⟩, ⟨(some 9), 32193, 8, false, 8819⟩], 0x3000000000000000000000000000000000000000000000060000180000000⟩,
    0⟩,
  ⟨⟨2039, 0, []⟩,
    ⟨2039, rawLanesWithFallback 2039 0 #v[0, 0, ((Nat.shiftLeft 1 2977)), 0, (decodePositions 4 0x6f6809234121a0103b), 0, 0, 0, 0, ((Nat.shiftLeft 1 2977) ||| (Nat.shiftLeft 1 8299) ||| (Nat.shiftLeft 1 18659)), 0, 0, 0, 0, 0, (decodePositions 4 0x91c609234121a0206b), 0, 0, (decodePositions 4 0x91c609234121a0206b), 0, 0, 0, 0, (decodePositions 4 0x6f6809234121a0103b)], [⟨none, 2039, 0, false, 2039⟩, ⟨(some 0), 1828, 0, false, 1828⟩, ⟨(some 1), 17150, 11, false, 6346⟩, ⟨(some 8), 3431, 0, true, 2121⟩, ⟨(some 9), 32276, 6, true, 6814⟩], 0x40c0000000000181800000c0c00000000000000008000000000020600000400000⟩,
    0⟩,
  ⟨⟨2076, 0, []⟩,
    ⟨2076, rawLanesWithFallback 2076 0 #v[0, (decodePositions 4 0x1a480304005f000b8c), 0, 0, (decodePositions 4 0xdce807ed008d000c00), ((Nat.shiftLeft 1 35548)), (decodePositions 4 0x1181022ba04562089ec), 0, ((Nat.shiftLeft 1 3076)), (decodePositions 4 0x1a480304005f000b8c), ((Nat.shiftLeft 1 35548)), 0, (decodePositions 4 0x1377822b6031bc0259c), 0, 0, 0, 0, (decodePositions 4 0xdce807ed008d000c00), 0, ((Nat.shiftLeft 1 3076)), 0, (decodePositions 4 0x1377822b6031bc0259c), 0, (decodePositions 4 0x1181022ba04562089ec)], [⟨(some 2), 883, 0, false, 883⟩, ⟨(some 4), 4837, 10, false, 883⟩, ⟨(some 5), 22260, 2, true, 5854⟩, ⟨(some 7), 7094, 8, true, 5854⟩], 0x200000200000100002000000000000020000020801000000208002000000004000⟩,
    0⟩,
  ⟨⟨2081, 0, []⟩,
    ⟨2081, rawLanesWithFallback 2081 0 #v[0, ((Nat.shiftLeft 1 3053) ||| (Nat.shiftLeft 1 38361)), 0, 0, ((Nat.shiftLeft 1 3053) ||| (Nat.shiftLeft 1 38593)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13333) ||| (Nat.shiftLeft 1 38593)), 0, ((Nat.shiftLeft 1 13333) ||| (Nat.shiftLeft 1 38361))], [⟨(some 3), 3629, 0, false, 3629⟩, ⟨(some 6), 27257, 11, false, 12329⟩], 0x100000400000000000000000000000000000000000000000000001000000008000⟩,
    0⟩,
  ⟨⟨2103, 0, []⟩,
    ⟨2103, rawLanesWithFallback 2103 0 #v[0, 0, ((Nat.shiftLeft 1 3064) ||| (Nat.shiftLeft 1 3792)), 0, (decodePositions 4 0x1333e17088076800bf8), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23586) ||| (Nat.shiftLeft 1 39327)), 0, 0, 0, 0, 0], [⟨(some 8), 3254, 6, true, 182⟩, ⟨(some 9), 32344, 4, false, 5849⟩], 0x18000000000000000000000000000000000000060000180000000⟩,
    0⟩,
  ⟨⟨2118, 0, []⟩,
    ⟨2118, rawLanesWithFallback 2118 0 #v[0, 0, ((Nat.shiftLeft 1 3004) ||| (Nat.shiftLeft 1 3724)), 0, (decodePositions 4 0x104fe1cd3c074600bbc), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29519) ||| (Nat.shiftLeft 1 33407)), 0, 0, 0, 0, 0], [⟨(some 8), 3327, 0, true, 1355⟩, ⟨(some 9), 32362, 3, true, 6416⟩], 0x18000000000000000000000000000000000000060000180000000⟩,
    0⟩,
  ⟨⟨2121, 0, []⟩,
    ⟨2121, rawLanesWithFallback 2121 0 #v[((Nat.shiftLeft 1 32848)), ((Nat.shiftLeft 1 2885) ||| (Nat.shiftLeft 1 3017)), 0, ((Nat.shiftLeft 1 32848)), 0, (decodePositions 10 0x41c685af105eb20b4c40a8e8109e01c86031f8063c80923), (decodePositions 4 0x100961795005e480b45), ((Nat.shiftLeft 1 32848)), ((Nat.shiftLeft 1 32848)), 0, ((Nat.shiftLeft 1 3005)), 0, 0, ((Nat.shiftLeft 1 3005) ||| (Nat.shiftLeft 1 32848)), 0, 0, 0, 0, 0, 0, (decodePositions 14 0x385c86ef50b5e21629c17ac82f3e05d4a0ba801698825d50213c0390c063f00c79), 0, ((Nat.shiftLeft 1 32848)), 0], [⟨none, 2121, 0, false, 2121⟩, ⟨(some 0), 1740, 6, false, 848⟩, ⟨(some 2), 946, 0, false, 946⟩, ⟨(some 4), 4882, 10, false, 3094⟩, ⟨(some 5), 22287, 10, false, 7911⟩, ⟨(some 7), 7153, 3, false, 471⟩, ⟨(some 8), 3329, 0, true, 1245⟩], 0x4002400000000000000000014000000100000010024211100008000004001⟩,
    0⟩,
  ⟨⟨2143, 0, []⟩,
    ⟨2143, rawLanesWithFallback 2143 0 #v[0, 0, (decodePositions 4 0xe38c0d87412db80eb9), 0, (decodePositions 4 0x1044a0d874075c80c1a), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xe38c0d87412db80eb9), 0, 0, (decodePositions 4 0x10b281e94c38e3025b7), 0, 0], [⟨(some 4), 4807, 15, true, 1182⟩, ⟨(some 5), 22315, 12, false, 2039⟩], 0x200000000800000000000000000000000000000000000002000010000000⟩,
    0⟩,
  ⟨⟨2158, 0, []⟩,
    ⟨2158, rawLanesWithFallback 2158 0 #v[0, 0, ((Nat.shiftLeft 1 3089)), 0, (decodePositions 4 0x6c3a08f6010fb00eb9), (decodePositions 12 0xf3381bd901b6e8362f06c3803b2c075d80d5501a0c033d4060700c0a), 0, 0, 0, (decodePositions 4 0x8d4807d34067a00c11), 0, (decodePositions 4 0x6c3a03ae4067a00c11), 0, 0, 0, (decodePositions 4 0x8d4808f6010fb01f4d), 0, 0, ((Nat.shiftLeft 1 8013)), 0, 0, 0, (decodePositions 12 0xf0701a1802442046a508d4008f7011ec8237c043fc087e80fa581f3b), 0], [⟨none, 2158, 0, false, 2158⟩, ⟨(some 0), 1709, 10, true, 1312⟩, ⟨(some 1), 17182, 14, true, 1312⟩, ⟨(some 8), 3310, 0, true, 946⟩, ⟨(some 9), 32308, 12, true, 12866⟩], 0x18180000000000400000c0c00000000c0c002030000000030320600000400000⟩,
    0⟩,
  ⟨⟨2231, 0, []⟩,
    ⟨2231, rawLanesWithFallback 2231 0 #v[0, 0, (decodePositions 8 0xdbde15d2421f60420d06c660306804ae80783), 0, 0, 0, 0, 0, 0, (decodePositions 4 0xdbde15d241b1980783), 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xdbde15d241b1980783), 0, 0, 0, 0, 0, 0], [⟨(some 4), 2343, 10, false, 2039⟩, ⟨(some 5), 23111, 13, false, 2039⟩], 0x1000000000000000000000200000000000000000018000000⟩,
    0⟩,
  ⟨⟨2232, 0, []⟩,
    ⟨2232, rawLanesWithFallback 2232 0 #v[0, 0, (decodePositions 12 0x135781b6f031760249c029580501009ea00bbc0045800310000900002), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 18 0x4d5e08a4c0db7818bb0124e01efc02b38052b00a1b814330280804f5008ae00bbc0045800430006200094), 0, 0, 0, 0, 0], [⟨none, 2232, 0, false, 2232⟩, ⟨(some 2), 2736, 10, false, 2281⟩, ⟨(some 3), 2760, 0, false, 2760⟩], 0x640000000000000000000000000000000000000000000400000⟩,
    0⟩,
  ⟨⟨2243, 0, []⟩,
    ⟨2243, rawLanesWithFallback 2243 0 #v[0, 0, (decodePositions 4 0x10e920444c071d80511), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x138ac215082d8c02b60), 0, 0, 0, 0, 0], [⟨(some 3), 2771, 10, true, 2638⟩], 0x400000000000000000000000000000000000000000004000000⟩,
    0⟩,
  ⟨⟨2252, 0, []⟩,
    ⟨2252, rawLanesWithFallback 2252 0 #v[((Nat.shiftLeft 1 1441) ||| (Nat.shiftLeft 1 16697)), ((Nat.shiftLeft 1 1443) ||| (Nat.shiftLeft 1 1459)), (decodePositions 4 0x32a2016cc02d180349), (decodePositions 94 0x4d8e09abd124d223fb047d888a4d10c86218d4417d87da10f8021ef1c395586f630dbd81b6f43446068810d0d218bb43008858750aaa21519c26c684d0b098b81243423460464b0866610a702109841ac08208103501d88835b905fd20bd64173482d6105a620b44c168182d000555209d9813b08249d03dfa067240cab8195002b3a052b40a02813d5027380490408ae80f5901cbe0337005de80af1014f20223c03ff807cc00f8201d840387806ac00cc8018d00303805d700b6a016c802d7805ab00b4c0168801a780348005a2008b40086800c50012a0004c000380003), ((Nat.shiftLeft 1 841) ||| (Nat.shiftLeft 1 6481)), ((Nat.shiftLeft 1 16697)), ((Nat.shiftLeft 1 16690) ||| (Nat.shiftLeft 1 16694)), ((Nat.shiftLeft 1 1441) ||| (Nat.shiftLeft 1 16697)), ((Nat.shiftLeft 1 16697)), ((Nat.shiftLeft 1 841) ||| (Nat.shiftLeft 1 6481)), (decodePositions 17 0x413d08274104dc20998412e082540f7d01ef803b9c077300a91015200277102e12050f00a1c005a1), (decodePositions 4 0x826c104c81dcc82a41), ((Nat.shiftLeft 1 10817) ||| (Nat.shiftLeft 1 15257)), ((Nat.shiftLeft 1 1441)), (decodePositions 9 0x413d0825c0f7d01ef80277102e12050f00a1c005a1), (decodePositions 4 0x32a2016cc02d180349), ((Nat.shiftLeft 1 1441) ||| (Nat.shiftLeft 1 16697)), ((Nat.shiftLeft 1 16690) ||| (Nat.shiftLeft 1 16694)), (decodePositions 4 0x826c104c81dcc82a41), (decodePositions 17 0x413d0825c0f7d01ef803dee07bd40ec84155c82771033b205c240a1e014380286c050c802d0802e1), 0, ((Nat.shiftLeft 1 1443) ||| (Nat.shiftLeft 1 1459)), ((Nat.shiftLeft 1 1441)), ((Nat.shiftLeft 1 10817) ||| (Nat.shiftLeft 1 15257))], [⟨none, 2252, 0, false, 2252⟩, ⟨(some 0), 4368, 4, false, 20⟩, ⟨(some 1), 17612, 0, false, 17612⟩, ⟨(some 2), 2756, 10, true, 2587⟩, ⟨(some 3), 2780, 10, false, 1386⟩, ⟨(some 4), 2297, 10, false, 1978⟩, ⟨(some 5), 23132, 7, true, 2587⟩, ⟨(some 7), 5133, 7, false, 1978⟩, ⟨(some 8), 2232, 0, false, 2232⟩, ⟨(some 9), 31292, 1, false, 20108⟩], 0x200200100002404002020021858100100218580800800c01010010efe04001006⟩,
    0⟩,
  ⟨⟨2275, 0, []⟩,
    ⟨2275, rawLanesWithFallback 2275 0 #v[(decodePositions 12 0x135a824a044614086b30f0c21bc2831e8863a2011b40180000308001e), 0, 0, (decodePositions 12 0x11e3023ad44614078610e58a04e0807b880dc5011b40180000308001e), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4347, 7, false, 3629⟩, ⟨(some 1), 17635, 12, false, 2721⟩, ⟨(some 8), 2191, 0, true, 1495⟩, ⟨(some 9), 31315, 12, true, 3767⟩], 0xc0c00000606⟩,
    0⟩,
  ⟨⟨2281, 0, []⟩,
    ⟨2281, rawLanesWithFallback 2281 0 #v[0, 0, (decodePositions 46 0x4ea408fa40f0421d4b83a8e874bc0e7681c8cc38240644f0c1f410a201a7e02f9e05f1a0bde8178982c08052c20a4fc13940218803650061600b268164902c8e0590c0afd8157502a7e04afc068600a710105801e8403bf802a5004f4008140100001d200396006f800b180136), 0, (decodePositions 8 0x13a90190f014f60185802c9a054440109801cd), 0, 0, 0, 0, 0, 0, (decodePositions 6 0x4ea40428804310061600aba81511), (decodePositions 8 0x8510086200b248157502558020b0013d001de), 0, 0, (decodePositions 8 0x13a9010a2010c40185802c9a059240aba81511), 0, (decodePositions 8 0x13a9010a2014f60164d02aea04ab00109801de), (decodePositions 21 0x8b9c0c87810a201ece029ec04e50086200b238164302a7e04ab006860082c00ab800a94013d001de003a40073400e580136), 0, 0, (decodePositions 8 0xc878086200c2c0164902a22020b0013d001cd), 0, 0], [⟨none, 2281, 0, false, 2281⟩, ⟨(some 0), 4461, 10, true, 1978⟩, ⟨(some 1), 17425, 12, true, 1978⟩, ⟨(some 2), 2232, 0, false, 2232⟩, ⟨(some 4), 2760, 0, false, 2760⟩, ⟨(some 5), 23161, 1, false, 5622⟩, ⟨(some 7), 5167, 0, false, 5167⟩, ⟨(some 8), 2587, 0, false, 2587⟩, ⟨(some 9), 31105, 3, false, 2587⟩], 0x38100000058782000c1c00000506c1c0000000000000000306001d3c00000⟩,
    0⟩,
  ⟨⟨2351, 0, []⟩,
    ⟨2351, rawLanesWithFallback 2351 0 #v[0, ((Nat.shiftLeft 1 1851) ||| (Nat.shiftLeft 1 2632)), 0, 0, ((Nat.shiftLeft 1 2632) ||| (Nat.shiftLeft 1 16934)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1851) ||| (Nat.shiftLeft 1 17757)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16934) ||| (Nat.shiftLeft 1 17757)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 4516, 10, true, 202⟩, ⟨(some 1), 17467, 5, true, 6416⟩], 0x200000000000000000000030000000000000600000001000⟩,
    0⟩,
  ⟨⟨2356, 0, []⟩,
    ⟨2356, rawLanesWithFallback 2356 0 #v[0, 0, 0, (decodePositions 12 0x108360e1001ad08273804c8604a94085b00d6c0152201fe0002700031), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 12 0x1399c1bb7430bc058e3070800d6841a90034de0216c01fe0002700031), 0, 0, 0], [⟨(some 0), 4511, 0, true, 2721⟩, ⟨(some 1), 17488, 6, false, 12329⟩, ⟨(some 8), 2615, 10, true, 2361⟩, ⟨(some 9), 31168, 13, false, 6040⟩], 0x60600000000000000000000000000000000000000000000c0c00000000⟩,
    0⟩,
  ⟨⟨2361, 0, []⟩,
    ⟨2361, rawLanesWithFallback 2361 0 #v[0, 0, ((Nat.shiftLeft 1 4279)), 0, 0, 0, (decodePositions 4 0x10bb421068212c80d6d), 0, 0, 0, 0, (decodePositions 4 0x10bb41bb7030bc84259), 0, 0, 0, 0, 0, (decodePositions 4 0x10bb421068212c80d6d), (decodePositions 4 0x10bb41bb7030bc84259), 0, 0, ((Nat.shiftLeft 1 4279) ||| (Nat.shiftLeft 1 24953) ||| (Nat.shiftLeft 1 28380)), 0, 0], [⟨none, 2361, 0, false, 2361⟩, ⟨(some 0), 4500, 10, true, 1820⟩, ⟨(some 1), 17479, 3, true, 7397⟩, ⟨(some 8), 2604, 0, false, 2604⟩, ⟨(some 9), 31159, 8, false, 5217⟩], 0x80000181b0200000000000000c0c000000000018100000000000400000⟩,
    0⟩
]

theorem mdmlmPhaseRows6_3_checked : mdmlmPhaseRows6_3.all (fun row => row.check mdmlmPhaseLayer5) = true := by
  decide +kernel

theorem mdmlmPhaseRows6_3_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows6_3 c).Sound 6 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer5_sound mdmlmPhaseRows6_3_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
