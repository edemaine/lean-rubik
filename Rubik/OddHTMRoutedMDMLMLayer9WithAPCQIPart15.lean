module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_15 : List RawMixedReplayRow := [
  ⟨⟨1509, 0, []⟩,
    ⟨1509, rawLanesWithFallback 1509 0 #v[((Nat.shiftLeft 1 3009)), ((Nat.shiftLeft 1 16097) ||| (Nat.shiftLeft 1 27399)), 0, ((Nat.shiftLeft 1 25611)), 0, ((Nat.shiftLeft 1 765) ||| (Nat.shiftLeft 1 2301)), 0, ((Nat.shiftLeft 1 10611)), 0, ((Nat.shiftLeft 1 8761)), ((Nat.shiftLeft 1 26277)), 0, ((Nat.shiftLeft 1 27399)), 0, 0, 0, ((Nat.shiftLeft 1 18652)), 0, 0, ((Nat.shiftLeft 1 26277)), 0, 0, 0, 0], [⟨(some 0), 1513, 10, true, 91⟩, ⟨(some 2), 1259, 0, false, 1259⟩, ⟨(some 3), 4267, 10, false, 1436⟩, ⟨(some 4), 4500, 10, true, 1820⟩, ⟨(some 5), 21620, 13, true, 1820⟩], 0x800000002000000000020000040040000800001000000400024010⟩,
    0⟩,
  ⟨⟨1520, 0, []⟩,
    ⟨1520, rawLanesWithFallback 1520 0 #v[0, 0, ((Nat.shiftLeft 1 3619) ||| (Nat.shiftLeft 1 4323)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2882)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4208, 10, true, 2070⟩, ⟨(some 8), 2968, 7, false, 1467⟩], 0x200000000000080000000⟩,
    0⟩,
  ⟨⟨1528, 0, []⟩,
    ⟨1528, rawLanesWithFallback 1528 0 #v[0, ((Nat.shiftLeft 1 3088) ||| (Nat.shiftLeft 1 3512)), (decodePositions 4 0x12ad61d9a4134d00e5a), ((Nat.shiftLeft 1 63) ||| (Nat.shiftLeft 1 83) ||| (Nat.shiftLeft 1 5556)), ((Nat.shiftLeft 1 8277)), (decodePositions 11 0x25d184ba28953110844117f41a5802f5a054f803a6c002980010), 0, 0, 0, ((Nat.shiftLeft 1 8277) ||| (Nat.shiftLeft 1 14257)), ((Nat.shiftLeft 1 24208)), (decodePositions 5 0x766e0ecd20dec406dc0031c), ((Nat.shiftLeft 1 3088) ||| (Nat.shiftLeft 1 5605) ||| (Nat.shiftLeft 1 35532)), (decodePositions 5 0x818d084b00e0801a79815b1), 0, ((Nat.shiftLeft 1 8277) ||| (Nat.shiftLeft 1 11364) ||| (Nat.shiftLeft 1 14257)), 0, ((Nat.shiftLeft 1 2602) ||| (Nat.shiftLeft 1 3512)), (decodePositions 5 0x956b115980815407ca80d96), (decodePositions 4 0xdfd809a3c07da005f8), 0, 0, ((Nat.shiftLeft 1 8815) ||| (Nat.shiftLeft 1 28652)), ((Nat.shiftLeft 1 3088) ||| (Nat.shiftLeft 1 14257) ||| (Nat.shiftLeft 1 35532))], [⟨(some 0), 1495, 0, false, 1495⟩, ⟨(some 1), 16768, 0, true, 6040⟩, ⟨(some 2), 1312, 0, false, 1312⟩, ⟨(some 3), 4216, 15, false, 1828⟩, ⟨(some 4), 4461, 10, true, 1978⟩, ⟨(some 5), 21677, 13, true, 1978⟩, ⟨(some 6), 26716, 8, false, 1828⟩, ⟨(some 7), 6562, 7, false, 1312⟩, ⟨(some 8), 2971, 7, false, 1495⟩, ⟨(some 9), 32008, 7, true, 6040⟩], 0x250220000006208630000043000112120850009040000000011d20048078204000⟩,
    0⟩,
  ⟨⟨1529, 0, []⟩,
    ⟨1529, rawLanesWithFallback 1529 0 #v[((Nat.shiftLeft 1 817)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4217, 1, false, 2541⟩], 0x10⟩,
    0⟩,
  ⟨⟨1547, 0, []⟩,
    ⟨1547, rawLanesWithFallback 1547 0 #v[((Nat.shiftLeft 1 30604)), ((Nat.shiftLeft 1 3624) ||| (Nat.shiftLeft 1 26806) ||| (Nat.shiftLeft 1 37572)), 0, ((Nat.shiftLeft 1 24548) ||| (Nat.shiftLeft 1 29474)), ((Nat.shiftLeft 1 37572)), 0, ((Nat.shiftLeft 1 37572)), 0, 0, ((Nat.shiftLeft 1 26806)), 0, 0, ((Nat.shiftLeft 1 13549) ||| (Nat.shiftLeft 1 26806)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3624) ||| (Nat.shiftLeft 1 26806)), 0, 0, 0, ((Nat.shiftLeft 1 11861) ||| (Nat.shiftLeft 1 17149)), 0, 0], [⟨(some 1), 16787, 0, true, 6183⟩, ⟨(some 2), 1208, 6, false, 182⟩, ⟨(some 4), 4523, 10, true, 2121⟩, ⟨(some 5), 21719, 13, true, 2121⟩, ⟨(some 7), 6577, 3, false, 182⟩, ⟨(some 8), 2939, 7, false, 1479⟩], 0x1800000000012000000000000024000000100000004000010008000124004⟩,
    0⟩,
  ⟨⟨1815, 0, []⟩,
    ⟨1815, rawLanesWithFallback 1815 0 #v[0, ((Nat.shiftLeft 1 23750) ||| (Nat.shiftLeft 1 39296)), ((Nat.shiftLeft 1 17235)), 0, 0, 0, ((Nat.shiftLeft 1 38925) ||| (Nat.shiftLeft 1 39296)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23750)), 0, 0, 0, 0, 0], [⟨(some 0), 1931, 0, false, 1931⟩, ⟨(some 8), 3110, 10, false, 1951⟩, ⟨(some 9), 32053, 4, false, 6268⟩], 0x10000000000000000000000000000000008080000000080201000⟩,
    0⟩,
  ⟨⟨1817, 0, []⟩,
    ⟨1817, rawLanesWithFallback 1817 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3962)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 16985, 11, false, 5921⟩], 0x200000000000000⟩,
    0⟩,
  ⟨⟨1820, 0, []⟩,
    ⟨1820, rawLanesWithFallback 1820 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 13035)), 0, ((Nat.shiftLeft 1 2335)), ((Nat.shiftLeft 1 3145) ||| (Nat.shiftLeft 1 28971)), ((Nat.shiftLeft 1 29101)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16457)), 0, 0, ((Nat.shiftLeft 1 4256) ||| (Nat.shiftLeft 1 16025))], [⟨(some 0), 1920, 3, false, 108⟩, ⟨(some 3), 4041, 10, false, 1197⟩, ⟨(some 4), 4789, 10, false, 1891⟩, ⟨(some 5), 21765, 10, false, 9639⟩, ⟨(some 8), 3105, 10, false, 2721⟩], 0x440000000020000000000000000000000000000000200800400002000000000000⟩,
    0⟩,
  ⟨⟨1825, 0, []⟩,
    ⟨1825, rawLanesWithFallback 1825 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23731)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 1112, 0, false, 1112⟩], 0x100000000000000000000⟩,
    0⟩,
  ⟨⟨1828, 0, []⟩,
    ⟨1828, rawLanesWithFallback 1828 0 #v[0, 0, ((Nat.shiftLeft 1 3572) ||| (Nat.shiftLeft 1 5304) ||| (Nat.shiftLeft 1 33160)), 0, ((Nat.shiftLeft 1 3235)), (decodePositions 5 0x81d10ffc61bb201c2800917), ((Nat.shiftLeft 1 5845)), 0, 0, 0, ((Nat.shiftLeft 1 32505) ||| (Nat.shiftLeft 1 35601)), 0, 0, ((Nat.shiftLeft 1 5711)), (decodePositions 5 0x97ba12e9c202603d9706ec8), ((Nat.shiftLeft 1 26454)), 0, 0, ((Nat.shiftLeft 1 5304)), 0, 0, ((Nat.shiftLeft 1 5304) ||| (Nat.shiftLeft 1 7334) ||| (Nat.shiftLeft 1 19773)), (decodePositions 6 0x48e188b110dd901a84026958164f), 0], [⟨(some 0), 2039, 0, false, 2039⟩, ⟨(some 1), 16954, 14, true, 1193⟩, ⟨(some 2), 1111, 0, false, 1111⟩, ⟨(some 3), 3996, 9, false, 2604⟩, ⟨(some 4), 4724, 10, false, 2587⟩, ⟨(some 5), 21772, 5, true, 1978⟩, ⟨(some 6), 27004, 8, false, 1528⟩, ⟨(some 7), 6730, 14, false, 1312⟩, ⟨(some 8), 3042, 5, true, 1182⟩, ⟨(some 9), 32098, 13, true, 6797⟩], 0xa39820000000200000001044100000000c00000000001001e40000006800000⟩,
    0⟩,
  ⟨⟨1829, 0, []⟩,
    ⟨1829, rawLanesWithFallback 1829 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32951)), 0, 0, 0, 0], [⟨(some 9), 32099, 13, true, 6923⟩], 0x8000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1837, 0, []⟩,
    ⟨1837, rawLanesWithFallback 1837 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3517)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32103, 4, false, 6281⟩], 0x200000000000000000000000000000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_15_checked : apcqiReplayRows9_15.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_15_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_15 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_15_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
