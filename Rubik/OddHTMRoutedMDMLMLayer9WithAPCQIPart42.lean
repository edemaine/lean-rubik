module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_42 : List RawMixedReplayRow := [
  ⟨⟨17612, 0, []⟩,
    ⟨17612, rawLanesWithFallback 17612 0 #v[0, ((Nat.shiftLeft 1 18659) ||| (Nat.shiftLeft 1 19950)), 0, 0, 0, ((Nat.shiftLeft 1 5160)), ((Nat.shiftLeft 1 19950)), 0, ((Nat.shiftLeft 1 11663)), (decodePositions 12 0x13626249b047fd87d110e41214a38199302ea3055460a66c10eb816cb), 0, ((Nat.shiftLeft 1 20957)), 0, ((Nat.shiftLeft 1 11663)), 0, 0, 0, ((Nat.shiftLeft 1 18659) ||| (Nat.shiftLeft 1 19950)), 0, 0, 0, ((Nat.shiftLeft 1 19950)), ((Nat.shiftLeft 1 5160)), 0], [⟨(some 0), 20088, 5, false, 2252⟩, ⟨(some 1), 2252, 0, false, 2252⟩, ⟨(some 2), 12599, 9, false, 6405⟩, ⟨(some 4), 37721, 1, false, 6405⟩, ⟨(some 7), 17013, 11, false, 6405⟩, ⟨(some 8), 28032, 0, false, 28032⟩, ⟨(some 9), 15860, 0, false, 15860⟩], 0x1000040000000009000000000001000040003030020000220000000000090000⟩,
    0⟩,
  ⟨⟨17730, 0, []⟩,
    ⟨17730, rawLanesWithFallback 17730 0 #v[0, 0, 0, ((Nat.shiftLeft 1 11790)), 0, 0, ((Nat.shiftLeft 1 5653)), ((Nat.shiftLeft 1 2110) ||| (Nat.shiftLeft 1 2143) ||| (Nat.shiftLeft 1 28497)), ((Nat.shiftLeft 1 11894)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2136) ||| (Nat.shiftLeft 1 2143) ||| (Nat.shiftLeft 1 6937)), ((Nat.shiftLeft 1 18572)), 0, 0, 0, ((Nat.shiftLeft 1 6977)), ((Nat.shiftLeft 1 16745) ||| (Nat.shiftLeft 1 17129)), 0], [⟨(some 0), 19970, 4, true, 884⟩, ⟨(some 2), 12716, 15, false, 6416⟩, ⟨(some 3), 32770, 15, false, 1436⟩, ⟨(some 4), 37861, 1, false, 9286⟩, ⟨(some 5), 18451, 2, false, 9286⟩, ⟨(some 6), 15332, 11, false, 1436⟩, ⟨(some 7), 16894, 11, false, 6416⟩], 0x240100000000008002200000000000000000000400800200000004000000000⟩,
    0⟩,
  ⟨⟨17731, 0, []⟩,
    ⟨17731, rawLanesWithFallback 17731 0 #v[0, ((Nat.shiftLeft 1 30491)), ((Nat.shiftLeft 1 13311)), ((Nat.shiftLeft 1 17931)), 0, 0, ((Nat.shiftLeft 1 27556)), 0, 0, 0, 0, ((Nat.shiftLeft 1 18245) ||| (Nat.shiftLeft 1 37814)), 0, 0, ((Nat.shiftLeft 1 9680)), ((Nat.shiftLeft 1 1695) ||| (Nat.shiftLeft 1 3112) ||| (Nat.shiftLeft 1 17268)), 0, 0, ((Nat.shiftLeft 1 22743)), ((Nat.shiftLeft 1 5201) ||| (Nat.shiftLeft 1 22457)), 0, 0, 0, ((Nat.shiftLeft 1 17268))], [⟨(some 0), 19971, 4, true, 3767⟩, ⟨(some 1), 2615, 10, true, 2361⟩, ⟨(some 3), 32771, 15, true, 1845⟩, ⟨(some 6), 15333, 11, false, 1437⟩, ⟨(some 8), 27555, 13, false, 7882⟩], 0x1000000000000c2000000002400800000408000000000000080000000480001000⟩,
    0⟩,
  ⟨⟨17882, 0, []⟩,
    ⟨17882, rawLanesWithFallback 17882 0 #v[0, ((Nat.shiftLeft 1 19281)), 0, (decodePositions 4 0x9eac0edf40bf4803ef), 0, ((Nat.shiftLeft 1 3777) ||| (Nat.shiftLeft 1 10978)), 0, 0, ((Nat.shiftLeft 1 3777)), ((Nat.shiftLeft 1 28831)), (decodePositions 4 0xf04613d5818a502de5), 0, 0, ((Nat.shiftLeft 1 5294) ||| (Nat.shiftLeft 1 10978) ||| (Nat.shiftLeft 1 22943)), ((Nat.shiftLeft 1 1007) ||| (Nat.shiftLeft 1 30755) ||| (Nat.shiftLeft 1 31517)), 0, 0, ((Nat.shiftLeft 1 19281)), 0, ((Nat.shiftLeft 1 26777) ||| (Nat.shiftLeft 1 39684)), 0, 0, ((Nat.shiftLeft 1 5294)), ((Nat.shiftLeft 1 4855) ||| (Nat.shiftLeft 1 28831))], [⟨(some 0), 19698, 12, false, 1386⟩, ⟨(some 1), 2780, 10, false, 1386⟩, ⟨(some 2), 12365, 9, false, 5854⟩, ⟨(some 3), 32474, 9, false, 1050⟩, ⟨(some 4), 38018, 14, true, 9294⟩, ⟨(some 5), 18626, 10, true, 9294⟩, ⟨(some 6), 15770, 8, false, 1050⟩, ⟨(some 7), 17168, 8, false, 5854⟩, ⟨(some 8), 27668, 1, false, 16532⟩], 0xc80000000300000080000000c102000000300010040000000200007000040000⟩,
    0⟩,
  ⟨⟨17930, 0, []⟩,
    ⟨17930, rawLanesWithFallback 17930 0 #v[0, 0, 0, (decodePositions 4 0x1287c20d6433f9057cf), 0, (decodePositions 4 0x1287c20d6433f9057cf), 0, ((Nat.shiftLeft 1 22479) ||| (Nat.shiftLeft 1 33625) ||| (Nat.shiftLeft 1 37950)), (decodePositions 4 0x1287c20d6433f9057cf), 0, (decodePositions 5 0x943e109f620d6433f9057cf), 0, 0, (decodePositions 5 0x943e109f620d6433f9057cf), (decodePositions 4 0x1287c20d6433f9057cf), 0, ((Nat.shiftLeft 1 22479) ||| (Nat.shiftLeft 1 33625) ||| (Nat.shiftLeft 1 37950)), 0, 0, (decodePositions 5 0x943e109f620d6433f9057cf), ((Nat.shiftLeft 1 33625) ||| (Nat.shiftLeft 1 37950)), 0, (decodePositions 5 0x943e109f620d6433f9057cf), 0], [⟨(some 2), 12413, 1, true, 7142⟩, ⟨(some 4), 37971, 6, false, 6214⟩, ⟨(some 5), 18656, 10, true, 7142⟩, ⟨(some 7), 17192, 8, false, 6214⟩], 0x4a000008250000000080004a0940000004a0000280900001400025000000000⟩,
    0⟩,
  ⟨⟨19030, 0, []⟩,
    ⟨19030, rawLanesWithFallback 19030 0 #v[0, ((Nat.shiftLeft 1 38065) ||| (Nat.shiftLeft 1 38288)), 0, 0, ((Nat.shiftLeft 1 3514) ||| (Nat.shiftLeft 1 38065)), 0, ((Nat.shiftLeft 1 16708) ||| (Nat.shiftLeft 1 38814)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17738) ||| (Nat.shiftLeft 1 38065)), 0, 0, ((Nat.shiftLeft 1 38814)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 18677, 8, true, 3569⟩, ⟨(some 1), 3909, 10, true, 873⟩, ⟨(some 9), 16631, 13, true, 873⟩], 0x800000400000000000000000100040200000201000⟩,
    0⟩,
  ⟨⟨19244, 0, []⟩,
    ⟨19244, rawLanesWithFallback 19244 0 #v[0, 0, 0, (decodePositions 6 0x375085ba50afbe12dc0225683d0c), 0, 0, 0, 0, (decodePositions 4 0x112bc1209823f20130e), 0, (decodePositions 4 0x96ec12c8824130130e), 0, 0, (decodePositions 7 0x143dc275004e8b09c8c1388023f203f1f), 0, 0, 0, 0, ((Nat.shiftLeft 1 14488)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4407) ||| (Nat.shiftLeft 1 9247) ||| (Nat.shiftLeft 1 30855))], [⟨(some 0), 18456, 5, true, 2996⟩, ⟨(some 1), 3644, 0, true, 2996⟩, ⟨(some 8), 29440, 4, false, 28048⟩, ⟨(some 9), 16703, 1, false, 5889⟩], 0xc000000000008000000000000303000001000004040000000000080c00000000⟩,
    0⟩,
  ⟨⟨19361, 0, []⟩,
    ⟨19361, rawLanesWithFallback 19361 0 #v[0, (decodePositions 6 0x2aed04b1b09006112ec0e74011b1), ((Nat.shiftLeft 1 7946)), ((Nat.shiftLeft 1 14480) ||| (Nat.shiftLeft 1 15442)), ((Nat.shiftLeft 1 19527)), ((Nat.shiftLeft 1 30123)), (decodePositions 6 0x2f5f84ea6096361200c0f8e81cf6), 0, ((Nat.shiftLeft 1 2333) ||| (Nat.shiftLeft 1 13075)), 0, ((Nat.shiftLeft 1 7407)), (decodePositions 5 0x552e09d4c133180f8e80ee9), ((Nat.shiftLeft 1 19654) ||| (Nat.shiftLeft 1 20370)), ((Nat.shiftLeft 1 4413) ||| (Nat.shiftLeft 1 13075)), ((Nat.shiftLeft 1 4407)), (decodePositions 6 0x2a9704ea60998c07c7409ac80ee9), 0, (decodePositions 8 0x12b9012c80258e8227b03fa007f340e6681a98), ((Nat.shiftLeft 1 4523) ||| (Nat.shiftLeft 1 7373) ||| (Nat.shiftLeft 1 7946)), ((Nat.shiftLeft 1 23967)), 0, (decodePositions 6 0x259004b1d044f607f400fe681f1d), ((Nat.shiftLeft 1 13359) ||| (Nat.shiftLeft 1 30123)), ((Nat.shiftLeft 1 15085) ||| (Nat.shiftLeft 1 18949))], [⟨(some 0), 18342, 14, false, 1375⟩, ⟨(some 1), 4244, 10, false, 1375⟩, ⟨(some 2), 14564, 1, true, 7124⟩, ⟨(some 3), 31709, 7, true, 1120⟩, ⟨(some 6), 19396, 4, true, 1120⟩, ⟨(some 8), 29325, 8, false, 19361⟩, ⟨(some 9), 17279, 9, false, 5961⟩], 0xc810480001010184800013404201202134200004020002410020002000848000⟩,
    0⟩,
  ⟨⟨19367, 0, []⟩,
    ⟨19367, rawLanesWithFallback 19367 0 #v[0, ((Nat.shiftLeft 1 8864) ||| (Nat.shiftLeft 1 35132)), 0, 0, ((Nat.shiftLeft 1 18928) ||| (Nat.shiftLeft 1 20294)), ((Nat.shiftLeft 1 14874)), ((Nat.shiftLeft 1 11067) ||| (Nat.shiftLeft 1 15181) ||| (Nat.shiftLeft 1 18928)), 0, 0, ((Nat.shiftLeft 1 10042)), 0, ((Nat.shiftLeft 1 16306) ||| (Nat.shiftLeft 1 35132)), 0, 0, 0, ((Nat.shiftLeft 1 11341) ||| (Nat.shiftLeft 1 16306)), 0, ((Nat.shiftLeft 1 15149) ||| (Nat.shiftLeft 1 25258)), 0, 0, 0, ((Nat.shiftLeft 1 12397) ||| (Nat.shiftLeft 1 22442) ||| (Nat.shiftLeft 1 35132)), 0, ((Nat.shiftLeft 1 7098) ||| (Nat.shiftLeft 1 15149) ||| (Nat.shiftLeft 1 36557))], [⟨(some 0), 18340, 14, false, 791⟩, ⟨(some 1), 4238, 10, false, 2816⟩, ⟨(some 2), 14558, 1, true, 6797⟩, ⟨(some 3), 31724, 7, true, 1358⟩, ⟨(some 4), 36509, 7, false, 9747⟩, ⟨(some 5), 19390, 3, false, 9747⟩, ⟨(some 6), 19410, 3, true, 1358⟩, ⟨(some 7), 19341, 2, true, 6797⟩, ⟨(some 8), 29316, 9, false, 2816⟩, ⟨(some 9), 17258, 8, false, 791⟩], 0x288000050000000001400002400000000104000010000012008021000000005000⟩,
    0⟩,
  ⟨⟨19682, 0, []⟩,
    ⟨19682, rawLanesWithFallback 19682 0 #v[0, 0, 0, ((Nat.shiftLeft 1 937)), 0, ((Nat.shiftLeft 1 35502) ||| (Nat.shiftLeft 1 37430)), 0, 0, ((Nat.shiftLeft 1 1549) ||| (Nat.shiftLeft 1 3335)), 0, 0, 0, 0, ((Nat.shiftLeft 1 12955) ||| (Nat.shiftLeft 1 18907) ||| (Nat.shiftLeft 1 37430)), ((Nat.shiftLeft 1 937) ||| (Nat.shiftLeft 1 3114) ||| (Nat.shiftLeft 1 20414)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3114) ||| (Nat.shiftLeft 1 19453)), 0, 0, ((Nat.shiftLeft 1 21590) ||| (Nat.shiftLeft 1 34390)), 0], [⟨(some 0), 17898, 12, true, 1386⟩, ⟨(some 1), 4580, 10, true, 1386⟩, ⟨(some 8), 25490, 9, true, 1386⟩, ⟨(some 9), 19514, 8, true, 1386⟩], 0x101000000c000000000000180302000000000000040000000300080000000000⟩,
    0⟩,
  ⟨⟨19833, 0, []⟩,
    ⟨19833, rawLanesWithFallback 19833 0 #v[0, 0, ((Nat.shiftLeft 1 10123)), ((Nat.shiftLeft 1 10744) ||| (Nat.shiftLeft 1 21084) ||| (Nat.shiftLeft 1 31115)), ((Nat.shiftLeft 1 8682) ||| (Nat.shiftLeft 1 12643) ||| (Nat.shiftLeft 1 18817)), (decodePositions 6 0x3fd087cd40b9c214970292a02958), ((Nat.shiftLeft 1 15508) ||| (Nat.shiftLeft 1 32392)), 0, (decodePositions 6 0x3fd087cd40b9c21495014fc00276), ((Nat.shiftLeft 1 1715)), (decodePositions 4 0xa4b80a56003cc00276), (decodePositions 6 0x3fcc07f500fd100cf3818b181487), ((Nat.shiftLeft 1 12643) ||| (Nat.shiftLeft 1 16951)), (decodePositions 5 0x8e100b9c21495014fc00276), ((Nat.shiftLeft 1 21084)), (decodePositions 10 0x3fcc07f500679c0c58c11df82241043d407978091780512), 0, ((Nat.shiftLeft 1 32392)), ((Nat.shiftLeft 1 1298) ||| (Nat.shiftLeft 1 13834)), ((Nat.shiftLeft 1 21084)), 0, ((Nat.shiftLeft 1 19126)), ((Nat.shiftLeft 1 630) ||| (Nat.shiftLeft 1 10744) ||| (Nat.shiftLeft 1 36368)), (decodePositions 5 0x8bb5093020f59c10f501e5e)], [⟨(some 0), 17868, 12, false, 2587⟩, ⟨(some 1), 4724, 10, false, 2587⟩, ⟨(some 2), 11920, 0, false, 11920⟩, ⟨(some 3), 31367, 8, false, 19833⟩, ⟨(some 6), 19677, 9, false, 11705⟩, ⟨(some 7), 19682, 0, false, 19682⟩, ⟨(some 8), 25347, 11, false, 2587⟩], 0x110810400002006000400023c4018201821c418041060000608300820800800000⟩,
    0⟩,
  ⟨⟨20108, 0, []⟩,
    ⟨20108, rawLanesWithFallback 20108 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 2051)), 0, ((Nat.shiftLeft 1 6189) ||| (Nat.shiftLeft 1 32987)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2051) ||| (Nat.shiftLeft 1 7034) ||| (Nat.shiftLeft 1 9142)), ((Nat.shiftLeft 1 6189)), 0, 0, ((Nat.shiftLeft 1 6189) ||| (Nat.shiftLeft 1 32987)), 0, ((Nat.shiftLeft 1 2051) ||| (Nat.shiftLeft 1 32987)), 0, 0, 0, ((Nat.shiftLeft 1 6189)), 0, ((Nat.shiftLeft 1 17546))], [⟨(some 0), 17592, 6, false, 2252⟩, ⟨(some 1), 4388, 7, false, 2252⟩, ⟨(some 2), 11705, 0, false, 11705⟩, ⟨(some 4), 39417, 9, false, 19833⟩, ⟨(some 5), 19677, 9, false, 11705⟩, ⟨(some 7), 19833, 0, false, 19833⟩, ⟨(some 8), 25820, 1, false, 2252⟩], 0x80000020000000002400001800000004444000000000004100002000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_42_checked : apcqiReplayRows9_42.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_42_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_42 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_42_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
