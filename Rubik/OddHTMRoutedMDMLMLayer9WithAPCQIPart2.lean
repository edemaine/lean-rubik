module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_2 : List RawMixedReplayRow := [
  ⟨⟨165, 0, []⟩,
    ⟨165, rawLanesWithFallback 165 0 #v[((Nat.shiftLeft 1 6913) ||| (Nat.shiftLeft 1 15571) ||| (Nat.shiftLeft 1 32817)), ((Nat.shiftLeft 1 11935)), 0, 0, ((Nat.shiftLeft 1 6195) ||| (Nat.shiftLeft 1 38352)), ((Nat.shiftLeft 1 11605)), 0, (decodePositions 6 0x1fbd03cd30577e0a5cc147181bf2), ((Nat.shiftLeft 1 11727) ||| (Nat.shiftLeft 1 15912)), ((Nat.shiftLeft 1 797) ||| (Nat.shiftLeft 1 36322)), (decodePositions 4 0x84d60fd341f1402d55), 0, ((Nat.shiftLeft 1 32815)), 0, (decodePositions 5 0x62cd07e9a0f8a016aa8212d), 0, ((Nat.shiftLeft 1 26118)), ((Nat.shiftLeft 1 6301) ||| (Nat.shiftLeft 1 6394) ||| (Nat.shiftLeft 1 26128)), 0, ((Nat.shiftLeft 1 15912) ||| (Nat.shiftLeft 1 28273)), ((Nat.shiftLeft 1 16250) ||| (Nat.shiftLeft 1 25293)), ((Nat.shiftLeft 1 797) ||| (Nat.shiftLeft 1 26797) ||| (Nat.shiftLeft 1 32746)), 0, ((Nat.shiftLeft 1 6394) ||| (Nat.shiftLeft 1 38352))], [⟨(some 1), 16005, 6, false, 13979⟩, ⟨(some 2), 28, 0, false, 28⟩, ⟨(some 3), 519, 0, true, 299⟩, ⟨(some 4), 640, 11, false, 448⟩, ⟨(some 5), 22508, 11, false, 8204⟩, ⟨(some 6), 27525, 13, false, 7169⟩, ⟨(some 8), 4724, 10, false, 2587⟩, ⟨(some 9), 30381, 2, true, 1978⟩], 0x1100004c0808100010a0040018600002000086006060110000100180000004001c⟩,
    0⟩,
  ⟨⟨175, 0, []⟩,
    ⟨175, rawLanesWithFallback 175 0 #v[0, 0, ((Nat.shiftLeft 1 599) ||| (Nat.shiftLeft 1 12133)), ((Nat.shiftLeft 1 14359)), 0, ((Nat.shiftLeft 1 602)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 363)), ((Nat.shiftLeft 1 14359)), ((Nat.shiftLeft 1 11895)), 0, 0, 0, ((Nat.shiftLeft 1 7799)), ((Nat.shiftLeft 1 362)), ((Nat.shiftLeft 1 11895)), ((Nat.shiftLeft 1 12133)), ((Nat.shiftLeft 1 14359)), 0], [⟨(some 2), 62, 0, false, 62⟩, ⟨(some 3), 550, 11, false, 344⟩, ⟨(some 6), 27535, 5, false, 5385⟩, ⟨(some 8), 4687, 10, false, 1122⟩], 0x404000802080000000000040040080000000000000000040000020a0000000⟩,
    0⟩,
  ⟨⟨182, 0, []⟩,
    ⟨182, rawLanesWithFallback 182 0 #v[0, 0, 0, ((Nat.shiftLeft 1 11895)), 0, 0, ((Nat.shiftLeft 1 14116)), 0, 0, ((Nat.shiftLeft 1 5453)), ((Nat.shiftLeft 1 39255)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39262)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3002))], [⟨(some 0), 202, 0, false, 202⟩, ⟨(some 1), 16022, 6, false, 1259⟩, ⟨(some 3), 535, 11, false, 343⟩], 0x4000000000000000200000000000000000040010000000100000002000000000⟩,
    0⟩,
  ⟨⟨202, 0, []⟩,
    ⟨202, rawLanesWithFallback 202 0 #v[((Nat.shiftLeft 1 3436)), ((Nat.shiftLeft 1 36409)), 0, 0, ((Nat.shiftLeft 1 37129)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19834) ||| (Nat.shiftLeft 1 28085)), 0, 0, 0, ((Nat.shiftLeft 1 1133)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28085) ||| (Nat.shiftLeft 1 34990)), 0], [⟨(some 0), 182, 0, false, 182⟩, ⟨(some 1), 16042, 3, true, 5849⟩, ⟨(some 2), 106, 0, true, 70⟩, ⟨(some 3), 489, 11, true, 33⟩, ⟨(some 4), 705, 11, false, 215⟩, ⟨(some 7), 8116, 8, false, 1951⟩, ⟨(some 8), 4769, 0, true, 3405⟩], 0x20000000000010000000000090000000000000000000000000400000001010⟩,
    0⟩,
  ⟨⟨215, 0, []⟩,
    ⟨215, rawLanesWithFallback 215 0 #v[((Nat.shiftLeft 1 196) ||| (Nat.shiftLeft 1 4011) ||| (Nat.shiftLeft 1 4168)), 0, 0, ((Nat.shiftLeft 1 30648)), ((Nat.shiftLeft 1 19419)), 0, 0, 0, ((Nat.shiftLeft 1 26113)), 0, ((Nat.shiftLeft 1 19134)), 0, 0, ((Nat.shiftLeft 1 19134)), ((Nat.shiftLeft 1 6409) ||| (Nat.shiftLeft 1 26113)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6409)), ((Nat.shiftLeft 1 29621)), 0, ((Nat.shiftLeft 1 26113)), 0], [⟨(some 2), 119, 0, true, 33⟩, ⟨(some 3), 494, 11, true, 70⟩, ⟨(some 4), 710, 11, false, 202⟩, ⟨(some 5), 22531, 3, false, 1355⟩, ⟨(some 7), 8131, 11, true, 7397⟩, ⟨(some 8), 4774, 10, false, 2614⟩], 0x4000100010000000000000a080000000020001000000000004001000000210⟩,
    0⟩,
  ⟨⟨217, 0, []⟩,
    ⟨217, rawLanesWithFallback 217 0 #v[(decodePositions 13 0x99990f676097900e28014e6023ec035740661809c700ab6012c8020180033), ((Nat.shiftLeft 1 3395)), 0, (decodePositions 6 0x4a4581806019860271c0386004b2), ((Nat.shiftLeft 1 2313) ||| (Nat.shiftLeft 1 3986)), 0, ((Nat.shiftLeft 1 3986) ||| (Nat.shiftLeft 1 12526) ||| (Nat.shiftLeft 1 29674)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10319) ||| (Nat.shiftLeft 1 15537)), (decodePositions 5 0x9bd20974e0c2440f52808e1), (decodePositions 6 0x4a4581d88019860271c0386004b2), 0, ((Nat.shiftLeft 1 8577)), ((Nat.shiftLeft 1 32161)), 0, 0, ((Nat.shiftLeft 1 9299) ||| (Nat.shiftLeft 1 9828) ||| (Nat.shiftLeft 1 39999)), ((Nat.shiftLeft 1 2313) ||| (Nat.shiftLeft 1 10319) ||| (Nat.shiftLeft 1 31877)), ((Nat.shiftLeft 1 1804)), ((Nat.shiftLeft 1 2313) ||| (Nat.shiftLeft 1 10319))], [⟨(some 0), 165, 0, false, 165⟩, ⟨(some 1), 16057, 3, false, 165⟩, ⟨(some 2), 0, 0, false, 0⟩, ⟨(some 3), 553, 8, false, 217⟩, ⟨(some 4), 672, 0, false, 672⟩, ⟨(some 5), 22543, 8, false, 8479⟩, ⟨(some 7), 8143, 0, false, 8143⟩, ⟨(some 8), 4781, 4, false, 165⟩, ⟨(some 9), 30475, 2, false, 165⟩], 0x8404023012800000020008000c18830200000000000000018000420a040010061e⟩,
    0⟩,
  ⟨⟨231, 0, []⟩,
    ⟨231, rawLanesWithFallback 231 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35715)), 0], [⟨(some 6), 27591, 7, true, 6927⟩], 0x200000000000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨288, 0, []⟩,
    ⟨288, rawLanesWithFallback 288 0 #v[(decodePositions 11 0x1f274374583d49077c20cec013410242a04386070940ab9003a9), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10811)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10811)), 0, 0, 0, ((Nat.shiftLeft 1 10811)), (decodePositions 10 0x467d074960e6081ba2c30e203d49043d40692c0aa1003a9), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16154))], [⟨(some 0), 692, 0, true, 308⟩, ⟨(some 1), 16128, 5, true, 308⟩, ⟨(some 4), 299, 0, false, 299⟩, ⟨(some 8), 4560, 10, false, 738⟩, ⟨(some 9), 30288, 2, false, 738⟩], 0x4000000000000000062640000000000400000000000000100000000000000606⟩,
    0⟩,
  ⟨⟨299, 0, []⟩,
    ⟨299, rawLanesWithFallback 299 0 #v[0, 0, 0, ((Nat.shiftLeft 1 13752) ||| (Nat.shiftLeft 1 25744)), ((Nat.shiftLeft 1 819)), 0, 0, ((Nat.shiftLeft 1 25904)), 0, ((Nat.shiftLeft 1 4060)), ((Nat.shiftLeft 1 7554)), ((Nat.shiftLeft 1 14500)), ((Nat.shiftLeft 1 40022)), ((Nat.shiftLeft 1 4982) ||| (Nat.shiftLeft 1 7554) ||| (Nat.shiftLeft 1 20568)), ((Nat.shiftLeft 1 13752)), 0, ((Nat.shiftLeft 1 39940)), (decodePositions 4 0x12ca425478340280fdc), 0, ((Nat.shiftLeft 1 4128) ||| (Nat.shiftLeft 1 25904)), ((Nat.shiftLeft 1 4975)), 0, (decodePositions 4 0xca6014160239501376), 0], [⟨(some 0), 687, 11, true, 471⟩, ⟨(some 1), 16139, 10, true, 6117⟩, ⟨(some 2), 288, 0, false, 288⟩, ⟨(some 3), 303, 11, false, 299⟩, ⟨(some 4), 308, 0, false, 308⟩, ⟨(some 5), 22709, 0, true, 6987⟩, ⟨(some 6), 27659, 5, true, 7169⟩, ⟨(some 7), 8309, 2, false, 6955⟩, ⟨(some 8), 4571, 10, true, 946⟩, ⟨(some 9), 30299, 2, true, 1138⟩], 0x408000204040000f00800008180010008800400000040000004081000000000⟩,
    0⟩,
  ⟨⟨304, 0, []⟩,
    ⟨304, rawLanesWithFallback 304 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35691)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 679, 0, true, 583⟩], 0x2000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨308, 0, []⟩,
    ⟨308, rawLanesWithFallback 308 0 #v[((Nat.shiftLeft 1 15483) ||| (Nat.shiftLeft 1 21867)), (decodePositions 6 0x41a3863260c5720dc84182902876), ((Nat.shiftLeft 1 2722)), ((Nat.shiftLeft 1 255) ||| (Nat.shiftLeft 1 25953)), ((Nat.shiftLeft 1 32539)), 0, ((Nat.shiftLeft 1 16675) ||| (Nat.shiftLeft 1 29445)), (decodePositions 9 0x922b0afac155ac1e3d82ba1055ca066240b6b815fc), 0, ((Nat.shiftLeft 1 16675)), ((Nat.shiftLeft 1 31050) ||| (Nat.shiftLeft 1 36422)), ((Nat.shiftLeft 1 2722)), ((Nat.shiftLeft 1 16675)), 0, (decodePositions 7 0x22dcc32b08641408f94110901e1201a26), 0, (decodePositions 6 0x4619069b50c554068980d0e816d7), ((Nat.shiftLeft 1 5866) ||| (Nat.shiftLeft 1 14113) ||| (Nat.shiftLeft 1 25273)), 0, ((Nat.shiftLeft 1 17412)), (decodePositions 7 0x18aa8234103d720781c088440afe015f9), 0, 0, ((Nat.shiftLeft 1 32539))], [⟨(some 0), 672, 0, false, 672⟩, ⟨(some 2), 299, 0, false, 299⟩, ⟨(some 3), 288, 0, false, 288⟩, ⟨(some 4), 303, 11, false, 299⟩, ⟨(some 5), 22725, 0, true, 7169⟩, ⟨(some 6), 27668, 1, false, 16532⟩, ⟨(some 7), 8325, 11, true, 7169⟩, ⟨(some 8), 4580, 10, true, 1386⟩, ⟨(some 9), 30308, 2, true, 1386⟩], 0x400000001c040000300038001800004000208000400038100800200c0004300010⟩,
    0⟩,
  ⟨⟨316, 0, []⟩,
    ⟨316, rawLanesWithFallback 316 0 #v[0, ((Nat.shiftLeft 1 14614) ||| (Nat.shiftLeft 1 29005)), ((Nat.shiftLeft 1 14466)), 0, ((Nat.shiftLeft 1 15388)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19592)), 0, 0, ((Nat.shiftLeft 1 35120)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6766)), 0, 0, 0, ((Nat.shiftLeft 1 4490) ||| (Nat.shiftLeft 1 30940)), 0, ((Nat.shiftLeft 1 17375) ||| (Nat.shiftLeft 1 25612) ||| (Nat.shiftLeft 1 37416))], [⟨(some 0), 671, 11, false, 321⟩, ⟨(some 1), 16156, 3, false, 12308⟩, ⟨(some 8), 4637, 10, false, 791⟩, ⟨(some 9), 30316, 13, false, 964⟩], 0x80c003000000000020000000000000400000002000000000000000400100001000⟩,
    0⟩
]

private theorem apcqiReplayRows9_2_checked : apcqiReplayRows9_2.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_2_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_2 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_2_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
