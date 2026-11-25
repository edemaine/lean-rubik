module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_35 : List RawMixedReplayRow := [
  ⟨⟨7160, 0, []⟩,
    ⟨7160, rawLanesWithFallback 7160 0 #v[0, ((Nat.shiftLeft 1 496)), ((Nat.shiftLeft 1 28077)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24178) ||| (Nat.shiftLeft 1 30376) ||| (Nat.shiftLeft 1 31349)), 0, ((Nat.shiftLeft 1 23597) ||| (Nat.shiftLeft 1 30376)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23573)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25975) ||| (Nat.shiftLeft 1 39294)), ((Nat.shiftLeft 1 23573) ||| (Nat.shiftLeft 1 30376)), ((Nat.shiftLeft 1 30256))], [⟨(some 0), 6781, 0, false, 6781⟩, ⟨(some 1), 11480, 11, false, 7174⟩, ⟨(some 2), 5987, 1, true, 5967⟩, ⟨(some 3), 8648, 13, false, 157⟩, ⟨(some 8), 38608, 2, false, 7888⟩], 0x80110000000000000004000000000000000180001c0000000000000004001000⟩,
    0⟩,
  ⟨⟨7167, 0, []⟩,
    ⟨7167, rawLanesWithFallback 7167 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24148)), 0], [⟨(some 8), 38615, 7, true, 7427⟩], 0x800000000000000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨7169, 0, []⟩,
    ⟨7169, rawLanesWithFallback 7169 0 #v[(decodePositions 5 0x8f110b6f016c7c243881fe5), ((Nat.shiftLeft 1 23066) ||| (Nat.shiftLeft 1 23242) ||| (Nat.shiftLeft 1 27611)), 0, (decodePositions 4 0xb5540ba080ff381fe5), 0, 0, 0, ((Nat.shiftLeft 1 12293)), 0, ((Nat.shiftLeft 1 21863)), 0, 0, ((Nat.shiftLeft 1 21151)), 0, ((Nat.shiftLeft 1 23210)), ((Nat.shiftLeft 1 26064)), ((Nat.shiftLeft 1 9603) ||| (Nat.shiftLeft 1 28346)), ((Nat.shiftLeft 1 13009)), ((Nat.shiftLeft 1 23242)), 0, ((Nat.shiftLeft 1 23214)), ((Nat.shiftLeft 1 23066) ||| (Nat.shiftLeft 1 23242)), 0, 0], [⟨(some 0), 6774, 5, true, 299⟩, ⟨(some 1), 11489, 11, false, 7169⟩, ⟨(some 3), 8657, 13, false, 165⟩, ⟨(some 6), 22283, 4, true, 6405⟩, ⟨(some 8), 38610, 2, false, 9294⟩, ⟨(some 9), 7094, 8, true, 5854⟩], 0x1400020000400120202001000002000000010000080000000080c00009606⟩,
    0⟩,
  ⟨⟨7174, 0, []⟩,
    ⟨7174, rawLanesWithFallback 7174 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8777)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3559)), 0, 0, 0, ((Nat.shiftLeft 1 23362)), 0, ((Nat.shiftLeft 1 13374)), 0, 0], [⟨(some 0), 6773, 0, false, 6773⟩, ⟨(some 1), 11494, 11, false, 7160⟩, ⟨(some 8), 38599, 6, false, 7772⟩], 0x1000000040000000040000000000000010000000000000000000000000000⟩,
    0⟩,
  ⟨⟨7384, 0, []⟩,
    ⟨7384, rawLanesWithFallback 7384 0 #v[((Nat.shiftLeft 1 21219)), 0, 0, ((Nat.shiftLeft 1 9781)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20205) ||| (Nat.shiftLeft 1 33801)), 0, ((Nat.shiftLeft 1 20205)), ((Nat.shiftLeft 1 20205)), 0, ((Nat.shiftLeft 1 9781)), ((Nat.shiftLeft 1 33801)), ((Nat.shiftLeft 1 9781) ||| (Nat.shiftLeft 1 19581)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20445)), 0], [⟨(some 1), 12305, 10, false, 11609⟩, ⟨(some 2), 7267, 7, false, 1268⟩, ⟨(some 4), 7869, 6, false, 6095⟩, ⟨(some 5), 3064, 10, false, 1931⟩, ⟨(some 6), 20321, 11, true, 933⟩, ⟨(some 8), 37815, 1, true, 2699⟩], 0x200000000000000006040008000004008001020000000000000008000000008⟩,
    0⟩,
  ⟨⟨7389, 0, []⟩,
    ⟨7389, rawLanesWithFallback 7389 0 #v[((Nat.shiftLeft 1 29007)), ((Nat.shiftLeft 1 8331) ||| (Nat.shiftLeft 1 18131)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7661) ||| (Nat.shiftLeft 1 18131)), 0, 0, ((Nat.shiftLeft 1 21288)), 0, 0, ((Nat.shiftLeft 1 39835)), 0, ((Nat.shiftLeft 1 16256)), ((Nat.shiftLeft 1 7661)), 0, 0, 0, ((Nat.shiftLeft 1 29007)), ((Nat.shiftLeft 1 22016))], [⟨(some 0), 9553, 8, false, 321⟩, ⟨(some 1), 12308, 0, false, 12308⟩, ⟨(some 8), 37803, 15, false, 2816⟩, ⟨(some 9), 5946, 5, true, 791⟩], 0x4010000000000080200040000000400000001010000000000000000000300004⟩,
    0⟩,
  ⟨⟨7397, 0, []⟩,
    ⟨7397, rawLanesWithFallback 7397 0 #v[((Nat.shiftLeft 1 21355)), ((Nat.shiftLeft 1 10127) ||| (Nat.shiftLeft 1 20587) ||| (Nat.shiftLeft 1 23031)), 0, ((Nat.shiftLeft 1 24910)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24899)), 0, ((Nat.shiftLeft 1 22987)), 0, ((Nat.shiftLeft 1 20580) ||| (Nat.shiftLeft 1 23032)), ((Nat.shiftLeft 1 13350) ||| (Nat.shiftLeft 1 23031)), 0, ((Nat.shiftLeft 1 21320)), ((Nat.shiftLeft 1 29112)), 0, 0, 0], [⟨(some 0), 9550, 5, false, 2721⟩, ⟨(some 1), 12329, 0, false, 12329⟩, ⟨(some 2), 7301, 13, false, 3094⟩, ⟨(some 3), 7682, 6, true, 343⟩, ⟨(some 4), 7898, 10, true, 7729⟩, ⟨(some 7), 28283, 11, false, 7911⟩], 0x20040001410400002000100000000000000000000000001000014010⟩,
    0⟩,
  ⟨⟨7399, 0, []⟩,
    ⟨7399, rawLanesWithFallback 7399 0 #v[0, ((Nat.shiftLeft 1 32199) ||| (Nat.shiftLeft 1 36420)), 0, (decodePositions 8 0x139d02548048ab07e7f09d300345005af80148), 0, 0, ((Nat.shiftLeft 1 14871) ||| (Nat.shiftLeft 1 18385) ||| (Nat.shiftLeft 1 32199)), 0, ((Nat.shiftLeft 1 20134) ||| (Nat.shiftLeft 1 38176) ||| (Nat.shiftLeft 1 40168)), 0, (decodePositions 10 0x45bb87cae0cd8a168fc2bb58552309d10114340e388119f), ((Nat.shiftLeft 1 2225) ||| (Nat.shiftLeft 1 15060)), ((Nat.shiftLeft 1 2225) ||| (Nat.shiftLeft 1 14871) ||| (Nat.shiftLeft 1 32199)), (decodePositions 8 0x138b621a383f5985de80b19a15738281780d14), 0, ((Nat.shiftLeft 1 2225) ||| (Nat.shiftLeft 1 22883)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9544, 1, true, 7408⟩, ⟨(some 1), 12321, 3, true, 7408⟩, ⟨(some 8), 37888, 2, false, 28048⟩, ⟨(some 9), 5889, 0, false, 5889⟩], 0xc003030060040180060000101800000c0000003000⟩,
    0⟩,
  ⟨⟨7408, 0, []⟩,
    ⟨7408, rawLanesWithFallback 7408 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17603) ||| (Nat.shiftLeft 1 19519)), 0, ((Nat.shiftLeft 1 36695)), ((Nat.shiftLeft 1 2722) ||| (Nat.shiftLeft 1 39774)), 0, 0, 0, 0, ((Nat.shiftLeft 1 34553))], [⟨(some 0), 9535, 0, false, 9535⟩, ⟨(some 1), 12316, 0, false, 12316⟩, ⟨(some 8), 37879, 6, false, 7412⟩, ⟨(some 9), 5884, 5, false, 1449⟩], 0x4000000000008100100080000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨7412, 0, []⟩,
    ⟨7412, rawLanesWithFallback 7412 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 2987) ||| (Nat.shiftLeft 1 22967)), 0, ((Nat.shiftLeft 1 20537)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22721)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20537)), ((Nat.shiftLeft 1 13447)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19531) ||| (Nat.shiftLeft 1 39940))], [⟨(some 0), 9528, 4, false, 2996⟩, ⟨(some 1), 12335, 6, false, 7408⟩, ⟨(some 8), 37872, 1, false, 29424⟩, ⟨(some 9), 5903, 0, false, 5903⟩], 0x400000000000010010000000000000004000000000000008000040200000000000⟩,
    0⟩,
  ⟨⟨7625, 0, []⟩,
    ⟨7625, rawLanesWithFallback 7625 0 #v[0, ((Nat.shiftLeft 1 30551)), ((Nat.shiftLeft 1 35323)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26796)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39998)), 0, 0, 0, 0, 0, 0], [⟨(some 4), 7569, 15, true, 3407⟩, ⟨(some 8), 37574, 13, false, 5491⟩], 0x10000000000000000000000000200000000000000080100000⟩,
    0⟩,
  ⟨⟨7628, 0, []⟩,
    ⟨7628, rawLanesWithFallback 7628 0 #v[0, (decodePositions 4 0xdb2e152180d0080eb6), ((Nat.shiftLeft 1 11505) ||| (Nat.shiftLeft 1 31660)), ((Nat.shiftLeft 1 10995)), ((Nat.shiftLeft 1 21502) ||| (Nat.shiftLeft 1 22143) ||| (Nat.shiftLeft 1 31660)), 0, 0, ((Nat.shiftLeft 1 10995) ||| (Nat.shiftLeft 1 12893)), 0, ((Nat.shiftLeft 1 29056)), ((Nat.shiftLeft 1 22851)), 0, 0, ((Nat.shiftLeft 1 10995) ||| (Nat.shiftLeft 1 22851)), ((Nat.shiftLeft 1 22851)), ((Nat.shiftLeft 1 22839) ||| (Nat.shiftLeft 1 29056)), (decodePositions 4 0xb2860f86c071900d14), ((Nat.shiftLeft 1 18697)), ((Nat.shiftLeft 1 10983)), ((Nat.shiftLeft 1 10995)), ((Nat.shiftLeft 1 10995) ||| (Nat.shiftLeft 1 11562)), ((Nat.shiftLeft 1 530) ||| (Nat.shiftLeft 1 10983) ||| (Nat.shiftLeft 1 33625)), 0, ((Nat.shiftLeft 1 10983) ||| (Nat.shiftLeft 1 29056) ||| (Nat.shiftLeft 1 39753))], [⟨(some 0), 9912, 3, true, 343⟩, ⟨(some 1), 12644, 6, false, 6814⟩, ⟨(some 2), 7649, 0, false, 7649⟩, ⟨(some 3), 7666, 14, true, 1353⟩, ⟨(some 4), 7573, 15, true, 3389⟩, ⟨(some 5), 3308, 0, true, 932⟩, ⟨(some 7), 28365, 11, false, 7389⟩, ⟨(some 8), 37562, 13, false, 5490⟩, ⟨(some 9), 6163, 0, false, 6163⟩], 0x4040001300c2000400220c80440004000000100010004800000000820002013000⟩,
    0⟩
]

private theorem apcqiReplayRows9_35_checked : apcqiReplayRows9_35.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_35_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_35 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_35_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
