module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_16 : List RawMixedReplayRow := [
  ⟨⟨1838, 0, []⟩,
    ⟨1838, rawLanesWithFallback 1838 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 40047)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 40047)), 0], [⟨(some 2), 1122, 0, false, 1122⟩, ⟨(some 4), 4715, 10, false, 1175⟩], 0x20000000000000000000000000000000000000200000000000000000000000⟩,
    0⟩,
  ⟨⟨1845, 0, []⟩,
    ⟨1845, rawLanesWithFallback 1845 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21327)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32108, 13, true, 7124⟩], 0x80000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1847, 0, []⟩,
    ⟨1847, rawLanesWithFallback 1847 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1154)), 0, 0, 0, 0], [⟨(some 8), 3035, 10, false, 2723⟩], 0x4000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1857, 0, []⟩,
    ⟨1857, rawLanesWithFallback 1857 0 #v[(decodePositions 4 0x81c2065380b62804e2), 0, 0, ((Nat.shiftLeft 1 1250)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2045)), ((Nat.shiftLeft 1 13520)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8635)), 0, 0, ((Nat.shiftLeft 1 2045)), 0], [⟨(some 2), 1162, 0, false, 1162⟩, ⟨(some 3), 4073, 10, false, 2577⟩, ⟨(some 4), 4698, 5, false, 1344⟩], 0x20000000100000000000002010000000000000000000000000004000000010⟩,
    0⟩,
  ⟨⟨1867, 0, []⟩,
    ⟨1867, rawLanesWithFallback 1867 0 #v[((Nat.shiftLeft 1 19619)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 1164, 0, false, 1164⟩], 0x8⟩,
    0⟩,
  ⟨⟨1886, 0, []⟩,
    ⟨1886, rawLanesWithFallback 1886 0 #v[((Nat.shiftLeft 1 2777) ||| (Nat.shiftLeft 1 12860)), (decodePositions 5 0x81e30e03e1bf38175800d2a), ((Nat.shiftLeft 1 9006)), 0, ((Nat.shiftLeft 1 33251) ||| (Nat.shiftLeft 1 33255)), ((Nat.shiftLeft 1 534) ||| (Nat.shiftLeft 1 31339) ||| (Nat.shiftLeft 1 34370)), ((Nat.shiftLeft 1 11952)), ((Nat.shiftLeft 1 8231) ||| (Nat.shiftLeft 1 8896)), (decodePositions 6 0x3c95031c001e9003108056c80a59), ((Nat.shiftLeft 1 33251) ||| (Nat.shiftLeft 1 34272)), 0, ((Nat.shiftLeft 1 25799) ||| (Nat.shiftLeft 1 28622)), (decodePositions 4 0xe79411d30212580dbc), (decodePositions 6 0x40f588171075160e6581792822fc), 0, (decodePositions 4 0x130b2127600c5200d33), ((Nat.shiftLeft 1 17807)), ((Nat.shiftLeft 1 3370) ||| (Nat.shiftLeft 1 28622) ||| (Nat.shiftLeft 1 33251)), (decodePositions 4 0xe79411d30212580dbc), 0, ((Nat.shiftLeft 1 2761) ||| (Nat.shiftLeft 1 3932)), ((Nat.shiftLeft 1 33255)), (decodePositions 4 0xe4820bc9410be015c7), ((Nat.shiftLeft 1 16971) ||| (Nat.shiftLeft 1 18252))], [⟨(some 0), 1978, 0, false, 1978⟩, ⟨(some 1), 16998, 9, true, 2587⟩, ⟨(some 2), 1182, 0, false, 1182⟩, ⟨(some 3), 3975, 10, false, 2638⟩, ⟨(some 4), 4751, 0, true, 2361⟩, ⟨(some 6), 27074, 4, true, 2158⟩, ⟨(some 8), 3094, 0, false, 3094⟩, ⟨(some 9), 32124, 9, false, 1891⟩], 0x408018022020018101300480c0000b604804000034864040100b00400001007404⟩,
    0⟩,
  ⟨⟨1891, 0, []⟩,
    ⟨1891, rawLanesWithFallback 1891 0 #v[0, ((Nat.shiftLeft 1 12867)), 0, (decodePositions 19 0x25df84271879a90e5361b3a834e586777097c2128e42440841ea070280a5c0107000f4801b1c03400063280910), ((Nat.shiftLeft 1 3410) ||| (Nat.shiftLeft 1 3770)), (decodePositions 9 0x83720e3ec1c358343304a98084ea0ffec1b9103668), ((Nat.shiftLeft 1 3410) ||| (Nat.shiftLeft 1 12867)), (decodePositions 6 0x22de83ffb052fc078a4063280214), (decodePositions 7 0x20dc8351d069c209530116f41ffd82952), ((Nat.shiftLeft 1 18208)), ((Nat.shiftLeft 1 16994) ||| (Nat.shiftLeft 1 28530)), ((Nat.shiftLeft 1 18908)), ((Nat.shiftLeft 1 3410)), 0, (decodePositions 4 0x109b41a1ac06ae80cf0), ((Nat.shiftLeft 1 3770)), (decodePositions 4 0xde0c128e4175900cae), ((Nat.shiftLeft 1 555) ||| (Nat.shiftLeft 1 12867)), ((Nat.shiftLeft 1 18908)), ((Nat.shiftLeft 1 26410)), 0, ((Nat.shiftLeft 1 12867)), 0, ((Nat.shiftLeft 1 8331) ||| (Nat.shiftLeft 1 11295))], [⟨(some 0), 1971, 4, true, 165⟩, ⟨(some 1), 17013, 11, false, 6405⟩, ⟨(some 2), 1197, 0, false, 1197⟩, ⟨(some 3), 3971, 10, false, 1138⟩, ⟨(some 4), 4740, 10, false, 1820⟩, ⟨(some 5), 21812, 4, true, 9286⟩, ⟨(some 6), 27090, 11, false, 12866⟩, ⟨(some 7), 6814, 0, false, 6814⟩, ⟨(some 8), 3080, 9, false, 1886⟩, ⟨(some 9), 32135, 3, false, 6113⟩], 0x108000400000090000a106400818000028010090060648c20b03202c7c00008000⟩,
    0⟩,
  ⟨⟨1917, 0, []⟩,
    ⟨1917, rawLanesWithFallback 1917 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3464)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1945, 0, false, 1945⟩], 0x80000000000000000⟩,
    0⟩,
  ⟨⟨1926, 0, []⟩,
    ⟨1926, rawLanesWithFallback 1926 0 #v[0, 0, ((Nat.shiftLeft 1 3897) ||| (Nat.shiftLeft 1 8352)), 0, ((Nat.shiftLeft 1 3897)), 0, 0, ((Nat.shiftLeft 1 3497)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3497)), ((Nat.shiftLeft 1 3497)), ((Nat.shiftLeft 1 9315)), 0, 0, ((Nat.shiftLeft 1 9088)), 0, 0, 0, 0, 0], [⟨(some 0), 1817, 0, false, 1817⟩, ⟨(some 2), 1422, 0, false, 1422⟩, ⟨(some 4), 4423, 13, false, 1495⟩, ⟨(some 5), 22104, 12, false, 1495⟩, ⟨(some 7), 7008, 6, false, 1422⟩], 0x200000000402080000000000000000100000002000018000000⟩,
    0⟩,
  ⟨⟨1931, 0, []⟩,
    ⟨1931, rawLanesWithFallback 1931 0 #v[0, 0, ((Nat.shiftLeft 1 4852)), 0, ((Nat.shiftLeft 1 34724)), ((Nat.shiftLeft 1 34727)), ((Nat.shiftLeft 1 28656) ||| (Nat.shiftLeft 1 34827)), ((Nat.shiftLeft 1 2726)), ((Nat.shiftLeft 1 3533)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5619)), 0, ((Nat.shiftLeft 1 3533) ||| (Nat.shiftLeft 1 9753)), 0, ((Nat.shiftLeft 1 4852)), 0, 0, ((Nat.shiftLeft 1 34684) ||| (Nat.shiftLeft 1 35125)), 0, 0], [⟨(some 0), 1815, 0, false, 1815⟩, ⟨(some 1), 17123, 13, true, 5939⟩, ⟨(some 2), 1427, 0, false, 1427⟩, ⟨(some 7), 7013, 4, true, 933⟩, ⟨(some 9), 32170, 3, true, 5824⟩], 0x810000000080040800001000000000000004000110088000800000800000⟩,
    0⟩,
  ⟨⟨1945, 0, []⟩,
    ⟨1945, rawLanesWithFallback 1945 0 #v[0, 0, ((Nat.shiftLeft 1 4704) ||| (Nat.shiftLeft 1 7180)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9352)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1917, 0, false, 1917⟩, ⟨(some 3), 3756, 3, false, 2275⟩], 0x8000000000000000000004800000⟩,
    0⟩,
  ⟨⟨1951, 0, []⟩,
    ⟨1951, rawLanesWithFallback 1951 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13565)), ((Nat.shiftLeft 1 1393)), 0, 0, 0, ((Nat.shiftLeft 1 33041)), 0, ((Nat.shiftLeft 1 28070)), 0, ((Nat.shiftLeft 1 36657)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36657)), ((Nat.shiftLeft 1 28667)), 0, 0, 0], [⟨(some 0), 1912, 10, false, 1815⟩, ⟨(some 1), 17073, 11, false, 6239⟩, ⟨(some 2), 1355, 0, false, 1355⟩, ⟨(some 3), 3752, 9, false, 3446⟩, ⟨(some 5), 22135, 14, true, 7397⟩], 0x400200000000000010000008000010000000001000100000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_16_checked : apcqiReplayRows9_16.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_16_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_16 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_16_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
