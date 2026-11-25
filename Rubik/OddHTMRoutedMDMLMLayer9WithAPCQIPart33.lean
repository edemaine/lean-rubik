module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_33 : List RawMixedReplayRow := [
  ⟨⟨6875, 0, []⟩,
    ⟨6875, rawLanesWithFallback 6875 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12925)), 0, 0, 0, ((Nat.shiftLeft 1 15065)), ((Nat.shiftLeft 1 13651) ||| (Nat.shiftLeft 1 21398) ||| (Nat.shiftLeft 1 23166)), ((Nat.shiftLeft 1 13043) ||| (Nat.shiftLeft 1 30001)), ((Nat.shiftLeft 1 15065)), 0, ((Nat.shiftLeft 1 11488) ||| (Nat.shiftLeft 1 34617)), ((Nat.shiftLeft 1 15065)), ((Nat.shiftLeft 1 12925)), ((Nat.shiftLeft 1 27823)), 0, 0, (decodePositions 5 0x93dd0ead41d58c1ce003315), 0, 0], [⟨(some 0), 7071, 7, false, 6323⟩, ⟨(some 1), 11195, 11, false, 6879⟩, ⟨(some 2), 6158, 6, true, 1193⟩, ⟨(some 3), 9042, 0, false, 9042⟩, ⟨(some 6), 21845, 9, false, 5824⟩, ⟨(some 7), 26933, 5, true, 6797⟩, ⟨(some 8), 38305, 2, false, 5516⟩, ⟨(some 9), 6892, 8, false, 1475⟩], 0x3800000008000110012000004006830020000000000080000000000000000⟩,
    0⟩,
  ⟨⟨6879, 0, []⟩,
    ⟨6879, rawLanesWithFallback 6879 0 #v[0, 0, ((Nat.shiftLeft 1 23105) ||| (Nat.shiftLeft 1 23492)), 0, ((Nat.shiftLeft 1 34904) ||| (Nat.shiftLeft 1 40037) ||| (Nat.shiftLeft 1 40165)), (decodePositions 9 0x89550f0e01de742cb084bbd02cae0354c028800251), 0, 0, 0, (decodePositions 4 0x11b42181d82e5c05c02), (decodePositions 9 0x9b00133422180c3ae0861e60c1f80595c064100b6a), 0, ((Nat.shiftLeft 1 23105)), (decodePositions 6 0x4dfa090f4117101f544281f835e3), ((Nat.shiftLeft 1 12117) ||| (Nat.shiftLeft 1 23525) ||| (Nat.shiftLeft 1 27201)), (decodePositions 4 0x139ca1b3882e0103a76), (decodePositions 5 0x9225116e41d7042997008cf), 0, ((Nat.shiftLeft 1 13217) ||| (Nat.shiftLeft 1 23105)), 0, (decodePositions 8 0x13314264d04945892880b99214f7c235f00510), 0, 0, (decodePositions 5 0x9855123ec231fc303b033a1)], [⟨(some 0), 7067, 0, false, 7067⟩, ⟨(some 1), 11199, 11, false, 6875⟩, ⟨(some 2), 6163, 0, false, 6163⟩, ⟨(some 7), 26941, 12, false, 7141⟩, ⟨(some 8), 38321, 2, false, 7649⟩, ⟨(some 9), 6897, 9, true, 6183⟩], 0x1c000005060000080060620c8090700200181b060000000020320a00000800000⟩,
    0⟩,
  ⟨⟨6903, 0, []⟩,
    ⟨6903, rawLanesWithFallback 6903 0 #v[((Nat.shiftLeft 1 9268) ||| (Nat.shiftLeft 1 22852) ||| (Nat.shiftLeft 1 23748)), 0, 0, (decodePositions 5 0x8f020b988165101dd402434), 0, (decodePositions 4 0xb988165101dd402434), 0, (decodePositions 5 0x8f020b988165101dd402434), (decodePositions 5 0x8f020b988165101dd402434), 0, (decodePositions 4 0xb988165101dd402434), 0, 0, (decodePositions 4 0xb988165101dd402434), (decodePositions 5 0x8f020b988165101dd402434), 0, (decodePositions 4 0xb988165101dd402434), 0, 0, (decodePositions 4 0xb988165101dd402434), ((Nat.shiftLeft 1 15272) ||| (Nat.shiftLeft 1 36610)), 0, (decodePositions 4 0xb988165101dd402434), 0], [⟨(some 2), 6214, 0, false, 6214⟩, ⟨(some 4), 9726, 14, true, 1242⟩, ⟨(some 5), 1573, 0, true, 859⟩, ⟨(some 7), 26917, 9, true, 7142⟩], 0xa000008210000000480001a014000000420001280d0000940000d000000028⟩,
    0⟩,
  ⟨⟨6923, 0, []⟩,
    ⟨6923, rawLanesWithFallback 6923 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23530)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 7023, 14, true, 6281⟩], 0x1000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6929, 0, []⟩,
    ⟨6929, rawLanesWithFallback 6929 0 #v[((Nat.shiftLeft 1 22019)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22019) ||| (Nat.shiftLeft 1 23603)), 0, ((Nat.shiftLeft 1 22019) ||| (Nat.shiftLeft 1 23603)), 0, 0, 0, ((Nat.shiftLeft 1 22019)), 0, ((Nat.shiftLeft 1 22019) ||| (Nat.shiftLeft 1 23603)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23603)), 0], [⟨(some 2), 6226, 5, false, 1257⟩, ⟨(some 3), 9013, 15, true, 3387⟩, ⟨(some 7), 26968, 14, false, 6448⟩], 0x400000000000000000800002000000000020001080000000000000000000010⟩,
    0⟩,
  ⟨⟨6932, 0, []⟩,
    ⟨6932, rawLanesWithFallback 6932 0 #v[0, ((Nat.shiftLeft 1 10451)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10451)), 0, ((Nat.shiftLeft 1 25052)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3151)), 0, 0, ((Nat.shiftLeft 1 1935) ||| (Nat.shiftLeft 1 27183)), 0, 0, ((Nat.shiftLeft 1 39323)), 0, ((Nat.shiftLeft 1 28734))], [⟨(some 0), 7008, 6, false, 1422⟩, ⟨(some 2), 6234, 5, false, 1165⟩, ⟨(some 6), 21931, 12, true, 995⟩, ⟨(some 9), 6861, 11, true, 5849⟩], 0x800000010000010080000010000000000000000000080000080000000000001000⟩,
    0⟩,
  ⟨⟨6944, 0, []⟩,
    ⟨6944, rawLanesWithFallback 6944 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23618)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23618))], [⟨(some 0), 6997, 12, false, 1847⟩], 0x4000000000000000000000400000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6945, 0, []⟩,
    ⟨6945, rawLanesWithFallback 6945 0 #v[0, (decodePositions 4 0x135580a6c40c6a007f1), 0, ((Nat.shiftLeft 1 39500)), (decodePositions 4 0x135581656c1ac5018d4), 0, (decodePositions 6 0x2d7883fe606b1801b04022880206), 0, 0, ((Nat.shiftLeft 1 10369) ||| (Nat.shiftLeft 1 10673) ||| (Nat.shiftLeft 1 13706)), 0, 0, ((Nat.shiftLeft 1 6356) ||| (Nat.shiftLeft 1 23281)), 0, 0, 0, 0, (decodePositions 5 0x75e20e6b41993c198100451), ((Nat.shiftLeft 1 10369)), ((Nat.shiftLeft 1 23209) ||| (Nat.shiftLeft 1 23407)), 0, ((Nat.shiftLeft 1 10369) ||| (Nat.shiftLeft 1 35057)), 0, ((Nat.shiftLeft 1 1105) ||| (Nat.shiftLeft 1 39596))], [⟨(some 0), 6996, 12, false, 1487⟩, ⟨(some 1), 11265, 11, false, 7007⟩, ⟨(some 2), 6137, 1, true, 905⟩, ⟨(some 3), 9066, 0, false, 9066⟩, ⟨(some 4), 9805, 11, true, 9747⟩, ⟨(some 6), 21938, 10, false, 5821⟩, ⟨(some 8), 38337, 13, false, 6945⟩, ⟨(some 9), 6940, 8, false, 2243⟩], 0x1000003000024009080000000000000600000203000000218002240080000b000⟩,
    0⟩,
  ⟨⟨6949, 0, []⟩,
    ⟨6949, rawLanesWithFallback 6949 0 #v[0, 0, ((Nat.shiftLeft 1 39266)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17453)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38293)), 0, 0], [⟨(some 5), 1672, 0, true, 1144⟩, ⟨(some 7), 26991, 6, true, 7121⟩, ⟨(some 8), 38341, 13, false, 6944⟩], 0x800000000000000000000000000000000000400000000000000080000000⟩,
    0⟩,
  ⟨⟨6950, 0, []⟩,
    ⟨6950, rawLanesWithFallback 6950 0 #v[((Nat.shiftLeft 1 2580) ||| (Nat.shiftLeft 1 27667)), ((Nat.shiftLeft 1 7737)), ((Nat.shiftLeft 1 34511)), 0, ((Nat.shiftLeft 1 7737)), ((Nat.shiftLeft 1 8398)), 0, 0, ((Nat.shiftLeft 1 3515)), ((Nat.shiftLeft 1 7737) ||| (Nat.shiftLeft 1 27357)), 0, 0, ((Nat.shiftLeft 1 7737)), 0, 0, (decodePositions 7 0x2744846148619e069200c95411820196b), ((Nat.shiftLeft 1 25070)), 0, 0, 0, ((Nat.shiftLeft 1 4263) ||| (Nat.shiftLeft 1 4308)), ((Nat.shiftLeft 1 7737)), 0, ((Nat.shiftLeft 1 7737))], [⟨(some 0), 6994, 7, true, 5441⟩, ⟨(some 1), 11270, 6, true, 5441⟩, ⟨(some 2), 6142, 1, true, 883⟩, ⟨(some 3), 9055, 0, false, 9055⟩, ⟨(some 6), 21952, 10, false, 6615⟩, ⟨(some 7), 26988, 14, false, 5854⟩, ⟨(some 8), 38342, 3, false, 6955⟩], 0x10000040820000000001040c00000100000000800020000010000800000808010⟩,
    0⟩,
  ⟨⟨6955, 0, []⟩,
    ⟨6955, rawLanesWithFallback 6955 0 #v[((Nat.shiftLeft 1 8992) ||| (Nat.shiftLeft 1 14588)), 0, ((Nat.shiftLeft 1 4648) ||| (Nat.shiftLeft 1 29776)), 0, ((Nat.shiftLeft 1 23143) ||| (Nat.shiftLeft 1 36409)), (decodePositions 9 0x94291230a22fc82d2505a1c0acdc126d4119000de2), ((Nat.shiftLeft 1 8385) ||| (Nat.shiftLeft 1 23143)), (decodePositions 5 0x7b730eec219ebc2a1e823c6), (decodePositions 7 0x250a4445f05c880b438126d41e4a02320), ((Nat.shiftLeft 1 36409)), 0, 0, 0, ((Nat.shiftLeft 1 3097) ||| (Nat.shiftLeft 1 3554)), ((Nat.shiftLeft 1 10814) ||| (Nat.shiftLeft 1 39298)), ((Nat.shiftLeft 1 29776) ||| (Nat.shiftLeft 1 36409)), (decodePositions 5 0x7b730dafc19fb433d780dbb), 0, ((Nat.shiftLeft 1 36409)), 0, (decodePositions 5 0x8ec00dafc0e3f01a8c02320), 0, (decodePositions 4 0x1117c19ec02e440377e), ((Nat.shiftLeft 1 28769) ||| (Nat.shiftLeft 1 34149))], [⟨(some 0), 6987, 0, false, 6987⟩, ⟨(some 1), 11275, 9, false, 6987⟩, ⟨(some 2), 6128, 15, false, 299⟩, ⟨(some 3), 9064, 10, true, 6987⟩, ⟨(some 4), 9813, 10, true, 7169⟩, ⟨(some 5), 1661, 4, false, 299⟩, ⟨(some 7), 26999, 6, true, 7169⟩, ⟨(some 8), 38347, 9, false, 6950⟩, ⟨(some 9), 6950, 0, false, 6950⟩], 0x11808006240008000030642000a000000000010060649840b0120800004000440⟩,
    0⟩,
  ⟨⟨6987, 0, []⟩,
    ⟨6987, rawLanesWithFallback 6987 0 #v[(decodePositions 7 0x265b4363685f580b81816f7826438462d), ((Nat.shiftLeft 1 23699)), ((Nat.shiftLeft 1 22182) ||| (Nat.shiftLeft 1 23699)), (decodePositions 12 0x131f0258084aad09093120f620340369985c500b5a01517805250057c), (decodePositions 8 0x1399e2638c405a87fbf0915a0c8f0152382172), 0, 0, ((Nat.shiftLeft 1 12915) ||| (Nat.shiftLeft 1 23632)), 0, ((Nat.shiftLeft 1 34980)), (decodePositions 7 0x270284cba0960212ab4203402bc48057c), ((Nat.shiftLeft 1 22182)), 0, 0, (decodePositions 14 0x4cba0996d12c042578c46d28895c0fde41e9a43bf28570a0a8bc13e180df980de1), 0, ((Nat.shiftLeft 1 27271)), 0, ((Nat.shiftLeft 1 34980)), (decodePositions 11 0x265b44c688960212bc61e9a43bf285a4e0adba150800df980849), ((Nat.shiftLeft 1 11093) ||| (Nat.shiftLeft 1 27319)), 0, 0, (decodePositions 8 0x1016a1fefc22d8836f60647808c0410dd00192)], [⟨(some 0), 6955, 0, false, 6955⟩, ⟨(some 1), 11307, 5, false, 6955⟩, ⟨(some 2), 6405, 0, false, 6405⟩, ⟨(some 4), 9406, 7, true, 165⟩, ⟨(some 5), 1971, 4, true, 165⟩, ⟨(some 7), 27177, 5, false, 6405⟩, ⟨(some 8), 38684, 2, false, 9055⟩, ⟨(some 9), 6615, 0, false, 6615⟩], 0x6140000020280c0800040000181800000200818100008040000062ac0c50010206⟩,
    0⟩
]

private theorem apcqiReplayRows9_33_checked : apcqiReplayRows9_33.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_33_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_33 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_33_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
