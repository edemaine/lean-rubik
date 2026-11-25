module

public import Rubik.OddHTMRoutedMDMLMLayer4
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows5_0 : List RawMixedReplayRow := [
  ⟨⟨0, 0, []⟩,
    ⟨0, rawLanesWithFallback 0 0 #v[((Nat.shiftLeft 1 0)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 0, 0, false, 0⟩], 0x1⟩,
    0⟩,
  ⟨⟨11, 0, []⟩,
    ⟨11, rawLanesWithFallback 11 0 #v[((Nat.shiftLeft 1 577) ||| (Nat.shiftLeft 1 34561)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 683, 0, true, 471⟩], 0x10⟩,
    0⟩,
  ⟨⟨20, 0, []⟩,
    ⟨20, rawLanesWithFallback 20 0 #v[((Nat.shiftLeft 1 121) ||| (Nat.shiftLeft 1 5041)), (decodePositions 15 0x20c443fe4872910bd92101a4202883fa907e620b40413b382760028520169c02d000006), 0, 0, ((Nat.shiftLeft 1 1)), 0, ((Nat.shiftLeft 1 1) ||| (Nat.shiftLeft 1 15857) ||| (Nat.shiftLeft 1 15861)), ((Nat.shiftLeft 1 121) ||| (Nat.shiftLeft 1 5041)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15846) ||| (Nat.shiftLeft 1 15857) ||| (Nat.shiftLeft 1 15861)), 0, 0, 0, ((Nat.shiftLeft 1 15846) ||| (Nat.shiftLeft 1 15857) ||| (Nat.shiftLeft 1 15861)), 0, 0], [⟨(some 1), 15860, 0, false, 15860⟩, ⟨(some 2), 569, 0, true, 165⟩, ⟨(some 3), 692, 0, true, 308⟩, ⟨(some 4), 233, 11, true, 165⟩, ⟨(some 5), 22341, 13, true, 165⟩, ⟨(some 7), 7941, 1, true, 165⟩, ⟨(some 8), 4388, 7, false, 2252⟩], 0x800000000102000000000000200000000000002085000008000001b6010⟩,
    0⟩,
  ⟨⟨28, 0, []⟩,
    ⟨28, rawLanesWithFallback 28 0 #v[0, ((Nat.shiftLeft 1 72) ||| (Nat.shiftLeft 1 30194) ||| (Nat.shiftLeft 1 31610)), 0, 0, ((Nat.shiftLeft 1 72) ||| (Nat.shiftLeft 1 29612) ||| (Nat.shiftLeft 1 32468)), 0, ((Nat.shiftLeft 1 72)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 72)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 28, 0, false, 28⟩, ⟨(some 0), 119, 0, true, 33⟩, ⟨(some 2), 519, 0, true, 299⟩, ⟨(some 3), 640, 11, false, 448⟩, ⟨(some 4), 165, 0, false, 165⟩, ⟨(some 5), 22378, 7, false, 165⟩, ⟨(some 8), 4354, 7, true, 33⟩], 0x10000000000000000200024100000011800⟩,
    0⟩,
  ⟨⟨33, 0, []⟩,
    ⟨33, rawLanesWithFallback 33 0 #v[((Nat.shiftLeft 1 73) ||| (Nat.shiftLeft 1 31611)), 0, 0, 0, 0, ((Nat.shiftLeft 1 73)), 0, 0, ((Nat.shiftLeft 1 31611)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31611)), 0], [⟨none, 33, 0, false, 33⟩, ⟨(some 3), 631, 11, true, 343⟩, ⟨(some 5), 22371, 7, false, 3094⟩], 0x40000000000000000000000000000000000000400000000080000000000001⟩,
    0⟩,
  ⟨⟨70, 0, []⟩,
    ⟨70, rawLanesWithFallback 70 0 #v[((Nat.shiftLeft 1 51) ||| (Nat.shiftLeft 1 18792)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18792)), 0, 0, ((Nat.shiftLeft 1 51)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 535, 11, false, 343⟩, ⟨(some 7), 7962, 14, false, 343⟩], 0x80000000020000000000000000000000000008⟩,
    0⟩,
  ⟨⟨108, 0, []⟩,
    ⟨108, rawLanesWithFallback 108 0 #v[0, (decodePositions 4 0x11d6822740396200060), ((Nat.shiftLeft 1 96) ||| (Nat.shiftLeft 1 35280)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 33, 0, false, 33⟩, ⟨(some 1), 15948, 3, false, 1820⟩], 0x1803000⟩,
    0⟩,
  ⟨⟨150, 0, []⟩,
    ⟨150, rawLanesWithFallback 150 0 #v[(decodePositions 4 0xeca418ae807bd00d22), 0, 0, 0, 0, ((Nat.shiftLeft 1 434)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33122)), 0, 0, 0, 0, ((Nat.shiftLeft 1 434)), 0, 0, ((Nat.shiftLeft 1 33122)), 0], [⟨(some 0), 233, 11, true, 165⟩, ⟨(some 1), 15990, 9, true, 165⟩, ⟨(some 2), 33, 0, false, 33⟩, ⟨(some 4), 631, 11, true, 343⟩, ⟨(some 8), 4704, 10, false, 3978⟩, ⟨(some 9), 30366, 2, false, 3378⟩], 0x80000000040000000000001000000000000000000000000400000000000600⟩,
    0⟩,
  ⟨⟨165, 0, []⟩,
    ⟨165, rawLanesWithFallback 165 0 #v[((Nat.shiftLeft 1 433) ||| (Nat.shiftLeft 1 5475)), ((Nat.shiftLeft 1 5473) ||| (Nat.shiftLeft 1 28921) ||| (Nat.shiftLeft 1 33123)), 0, 0, 0, 0, ((Nat.shiftLeft 1 435)), ((Nat.shiftLeft 1 433) ||| (Nat.shiftLeft 1 5475)), 0, 0, 0, 0, ((Nat.shiftLeft 1 435)), 0, 0, 0, 0, (decodePositions 5 0x405e080060fe781fcd03f3a), 0, 0, 0, 0, 0, 0], [⟨none, 165, 0, false, 165⟩, ⟨(some 1), 16005, 6, false, 13979⟩, ⟨(some 3), 519, 0, true, 299⟩, ⟨(some 4), 640, 11, false, 448⟩, ⟨(some 6), 27525, 13, false, 7169⟩, ⟨(some 8), 4724, 10, false, 2587⟩], 0x10200000000000020000000000001000400000000000002810⟩,
    0⟩,
  ⟨⟨182, 0, []⟩,
    ⟨182, rawLanesWithFallback 182 0 #v[((Nat.shiftLeft 1 362) ||| (Nat.shiftLeft 1 39315)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39315)), 0, 0, 0, ((Nat.shiftLeft 1 362)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 535, 11, false, 343⟩, ⟨(some 6), 27542, 9, true, 2121⟩], 0x20000000000040000000000000000000000000010⟩,
    0⟩,
  ⟨⟨202, 0, []⟩,
    ⟨202, rawLanesWithFallback 202 0 #v[((Nat.shiftLeft 1 413) ||| (Nat.shiftLeft 1 34995)), 0, 0, ((Nat.shiftLeft 1 34995)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 413)), 0, 0, 0, 0], [⟨(some 3), 489, 11, true, 33⟩, ⟨(some 6), 27562, 7, true, 7397⟩], 0x200000000000000000000000000000000000000000010000000010⟩,
    0⟩,
  ⟨⟨215, 0, []⟩,
    ⟨215, rawLanesWithFallback 215 0 #v[((Nat.shiftLeft 1 409) ||| (Nat.shiftLeft 1 19276)), 0, 0, ((Nat.shiftLeft 1 409)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 409)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 119, 0, true, 33⟩, ⟨(some 7), 8131, 11, true, 7397⟩], 0x80000000000000000000000000001000000008⟩,
    0⟩,
  ⟨⟨217, 0, []⟩,
    ⟨217, rawLanesWithFallback 217 0 #v[((Nat.shiftLeft 1 516) ||| (Nat.shiftLeft 1 38164)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 460)), ((Nat.shiftLeft 1 460)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 460)), 0], [⟨(some 0), 165, 0, false, 165⟩, ⟨(some 1), 16057, 3, false, 165⟩, ⟨(some 7), 8143, 0, false, 8143⟩, ⟨(some 8), 4781, 4, false, 165⟩], 0x400000000000000000000001080000000000000000000000000000000000202⟩,
    0⟩,
  ⟨⟨288, 0, []⟩,
    ⟨288, rawLanesWithFallback 288 0 #v[((Nat.shiftLeft 1 722) ||| (Nat.shiftLeft 1 15122)), ((Nat.shiftLeft 1 2) ||| (Nat.shiftLeft 1 5162)), ((Nat.shiftLeft 1 2)), 0, ((Nat.shiftLeft 1 2)), 0, ((Nat.shiftLeft 1 2) ||| (Nat.shiftLeft 1 5162)), ((Nat.shiftLeft 1 122) ||| (Nat.shiftLeft 1 5042)), 0, 0, 0, ((Nat.shiftLeft 1 11538)), ((Nat.shiftLeft 1 2)), 0, 0, ((Nat.shiftLeft 1 11538)), (decodePositions 8 0x7cd40f99c1f3182d8a05b0e0b60c155d019da), ((Nat.shiftLeft 1 11531) ||| (Nat.shiftLeft 1 11535) ||| (Nat.shiftLeft 1 11538)), ((Nat.shiftLeft 1 2)), 0, 0, ((Nat.shiftLeft 1 11531) ||| (Nat.shiftLeft 1 11535) ||| (Nat.shiftLeft 1 11538)), 0, 0], [⟨none, 288, 0, false, 288⟩, ⟨(some 0), 692, 0, true, 308⟩, ⟨(some 1), 16128, 5, true, 308⟩, ⟨(some 2), 303, 11, false, 299⟩, ⟨(some 3), 308, 0, false, 308⟩, ⟨(some 4), 299, 0, false, 299⟩, ⟨(some 6), 27648, 5, false, 308⟩, ⟨(some 8), 4560, 10, false, 738⟩], 0x4000000080008206400000000084000000000000c00c0002000080001a00⟩,
    0⟩,
  ⟨⟨299, 0, []⟩,
    ⟨299, rawLanesWithFallback 299 0 #v[((Nat.shiftLeft 1 650)), ((Nat.shiftLeft 1 5690) ||| (Nat.shiftLeft 1 29642)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 650) ||| (Nat.shiftLeft 1 5499)), 0, 0, 0, 0, ((Nat.shiftLeft 1 459)), ((Nat.shiftLeft 1 650)), 0, 0, 0, (decodePositions 4 0x101361d4ac3a9307522), 0, 0, 0, 0, ((Nat.shiftLeft 1 5499)), 0], [⟨none, 299, 0, false, 299⟩, ⟨(some 0), 687, 11, true, 471⟩, ⟨(some 3), 303, 11, false, 299⟩, ⟨(some 4), 308, 0, false, 308⟩, ⟨(some 7), 8309, 2, false, 6955⟩, ⟨(some 8), 4571, 10, true, 946⟩], 0x400000000000011000000000080010000000000000400000000000000011001⟩,
    0⟩,
  ⟨⟨308, 0, []⟩,
    ⟨308, rawLanesWithFallback 308 0 #v[((Nat.shiftLeft 1 3) ||| (Nat.shiftLeft 1 5163)), ((Nat.shiftLeft 1 5043) ||| (Nat.shiftLeft 1 29233) ||| (Nat.shiftLeft 1 33649)), 0, 0, ((Nat.shiftLeft 1 123)), 0, 0, ((Nat.shiftLeft 1 3) ||| (Nat.shiftLeft 1 5163)), 0, 0, 0, 0, ((Nat.shiftLeft 1 123)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29233) ||| (Nat.shiftLeft 1 33649)), 0, 0, 0, 0, 0, 0], [⟨none, 308, 0, false, 308⟩, ⟨(some 1), 16148, 0, false, 16148⟩, ⟨(some 2), 299, 0, false, 299⟩, ⟨(some 4), 303, 11, false, 299⟩], 0x200000000000020000000000000020000000800000002801⟩,
    0⟩,
  ⟨⟨321, 0, []⟩,
    ⟨321, rawLanesWithFallback 321 0 #v[((Nat.shiftLeft 1 698) ||| (Nat.shiftLeft 1 32236)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32236)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32236)), 0], [⟨(some 2), 343, 0, false, 343⟩, ⟨(some 7), 8355, 4, true, 2121⟩], 0x400000000000000000000002000000000000000000000000000000000000008⟩,
    0⟩,
  ⟨⟨343, 0, []⟩,
    ⟨343, rawLanesWithFallback 343 0 #v[((Nat.shiftLeft 1 219) ||| (Nat.shiftLeft 1 33701)), 0, 0, ((Nat.shiftLeft 1 219)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33701)), 0, 0, 0, 0, ((Nat.shiftLeft 1 219)), 0, 0, 0, 0], [⟨none, 343, 0, false, 343⟩, ⟨(some 0), 640, 11, false, 448⟩], 0x40000000000000400000000000000000000000000000400000001⟩,
    0⟩,
  ⟨⟨352, 0, []⟩,
    ⟨352, rawLanesWithFallback 352 0 #v[0, (decodePositions 4 0x135642449041d2000da), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33700) ||| (Nat.shiftLeft 1 37156)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 631, 11, true, 343⟩, ⟨(some 1), 16192, 15, false, 6814⟩], 0xc00000000000000000000000000000000000003000⟩,
    0⟩,
  ⟨⟨448, 0, []⟩,
    ⟨448, rawLanesWithFallback 448 0 #v[((Nat.shiftLeft 1 552) ||| (Nat.shiftLeft 1 5596)), ((Nat.shiftLeft 1 14330) ||| (Nat.shiftLeft 1 30098)), 0, 0, 0, 0, ((Nat.shiftLeft 1 556)), 0, 0, (decodePositions 4 0xeb241d14039d4037fa), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 552) ||| (Nat.shiftLeft 1 5596)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 535, 11, false, 343⟩, ⟨(some 2), 467, 11, true, 299⟩, ⟨(some 4), 429, 11, false, 165⟩, ⟨(some 5), 22649, 0, true, 6405⟩, ⟨(some 7), 8249, 2, false, 7169⟩], 0x10000000000000000000210000000200000000000011008⟩,
    0⟩,
  ⟨⟨471, 0, []⟩,
    ⟨471, rawLanesWithFallback 471 0 #v[0, (decodePositions 4 0x130b825f8c0afa00243), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 580) ||| (Nat.shiftLeft 1 39003)), ((Nat.shiftLeft 1 39003)), 0, 0, 0, 0, ((Nat.shiftLeft 1 580)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 515, 11, false, 471⟩, ⟨(some 1), 16311, 15, false, 6117⟩, ⟨(some 2), 383, 11, false, 33⟩, ⟨(some 4), 439, 0, true, 343⟩, ⟨(some 6), 27831, 12, false, 7911⟩], 0x4000000000000201000000000000000003000⟩,
    0⟩,
  ⟨⟨672, 0, []⟩,
    ⟨672, rawLanesWithFallback 672 0 #v[((Nat.shiftLeft 1 132) ||| (Nat.shiftLeft 1 5044)), ((Nat.shiftLeft 1 4)), 0, 0, ((Nat.shiftLeft 1 120) ||| (Nat.shiftLeft 1 136)), 0, ((Nat.shiftLeft 1 4)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 120) ||| (Nat.shiftLeft 1 136)), 0, 0, 0, ((Nat.shiftLeft 1 124)), 0, 0, 0, (decodePositions 8 0x7cde0f9901f3082d8f05b080b60409e3813b9), 0, 0, 0], [⟨(some 0), 308, 0, false, 308⟩, ⟨(some 6), 28032, 0, false, 28032⟩, ⟨(some 8), 4994, 4, false, 308⟩], 0x2820000000008000000000200000000000000000080020000000001202⟩,
    0⟩,
  ⟨⟨738, 0, []⟩,
    ⟨738, rawLanesWithFallback 738 0 #v[0, ((Nat.shiftLeft 1 723) ||| (Nat.shiftLeft 1 733)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15130) ||| (Nat.shiftLeft 1 15142)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 738, 0, false, 738⟩], 0x40000000000000800⟩,
    0⟩,
  ⟨⟨747, 0, []⟩,
    ⟨747, rawLanesWithFallback 747 0 #v[0, 0, 0, ((Nat.shiftLeft 1 792)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26599)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 792) ||| (Nat.shiftLeft 1 26599)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1606, 0, true, 1138⟩, ⟨(some 5), 21177, 9, true, 6117⟩], 0x4000000000000000080000000000000000004000000000⟩,
    0⟩,
  ⟨⟨848, 0, []⟩,
    ⟨848, rawLanesWithFallback 848 0 #v[0, 0, ((Nat.shiftLeft 1 1092) ||| (Nat.shiftLeft 1 1204)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 1197, 0, false, 1197⟩, ⟨(some 9), 32552, 6, false, 2121⟩], 0x180000000⟩,
    0⟩,
  ⟨⟨878, 0, []⟩,
    ⟨878, rawLanesWithFallback 878 0 #v[0, 0, ((Nat.shiftLeft 1 1154) ||| (Nat.shiftLeft 1 33482)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15467) ||| (Nat.shiftLeft 1 37547)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 946, 0, false, 946⟩, ⟨(some 1), 15278, 9, false, 1138⟩], 0xc00000000000000000000000000000000001800000⟩,
    0⟩,
  ⟨⟨883, 0, []⟩,
    ⟨883, rawLanesWithFallback 883 0 #v[((Nat.shiftLeft 1 1155) ||| (Nat.shiftLeft 1 15466)), (decodePositions 4 0xae401384024a8045f), 0, ((Nat.shiftLeft 1 1155)), 0, ((Nat.shiftLeft 1 1155)), (decodePositions 4 0x7b0c0f56c1e3883c42), 0, ((Nat.shiftLeft 1 15466)), 0, ((Nat.shiftLeft 1 15466)), 0, 0, ((Nat.shiftLeft 1 1155)), ((Nat.shiftLeft 1 15466)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1155)), 0, 0, ((Nat.shiftLeft 1 15466)), 0], [⟨none, 883, 0, false, 883⟩, ⟨(some 0), 939, 10, true, 299⟩, ⟨(some 1), 15283, 12, true, 299⟩, ⟨(some 3), 4837, 10, false, 883⟩, ⟨(some 6), 26059, 1, true, 5854⟩, ⟨(some 8), 1111, 0, false, 1111⟩, ⟨(some 9), 32539, 3, false, 1111⟩], 0x200000000040000000000000440000000010000100018100800000200301006⟩,
    0⟩,
  ⟨⟨946, 0, []⟩,
    ⟨946, rawLanesWithFallback 946 0 #v[((Nat.shiftLeft 1 1181) ||| (Nat.shiftLeft 1 32480)), ((Nat.shiftLeft 1 1193) ||| (Nat.shiftLeft 1 1369)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23790) ||| (Nat.shiftLeft 1 32493)), 0, ((Nat.shiftLeft 1 32480)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1181)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3609, 13, false, 33⟩, ⟨(some 3), 4882, 10, false, 3094⟩, ⟨(some 6), 26142, 14, false, 3094⟩, ⟨(some 8), 1138, 0, false, 1138⟩, ⟨(some 9), 32622, 1, true, 7729⟩], 0x40000000000000100018000000000000300008⟩,
    0⟩,
  ⟨⟨1016, 0, []⟩,
    ⟨1016, rawLanesWithFallback 1016 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1179)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26168)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1751, 10, true, 1197⟩, ⟨(some 5), 21296, 9, true, 1197⟩], 0x400000000000004000000000⟩,
    0⟩,
  ⟨⟨1039, 0, []⟩,
    ⟨1039, rawLanesWithFallback 1039 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1371)), 0, 0, ((Nat.shiftLeft 1 1371)), 0, 0, 0, 0, ((Nat.shiftLeft 1 32963)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32963)), 0], [⟨(some 3), 4571, 10, true, 946⟩, ⟨(some 6), 25999, 4, false, 7729⟩], 0x200000000000000000000000008000000000000800000000800000000000000⟩,
    0⟩,
  ⟨⟨1048, 0, []⟩,
    ⟨1048, rawLanesWithFallback 1048 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1179)), 0, 0, ((Nat.shiftLeft 1 1179)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24035)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24035)), 0], [⟨(some 3), 4575, 10, true, 1138⟩, ⟨(some 6), 26008, 8, true, 12866⟩], 0x200000000000000000000000008000000000000800000000800000000000000⟩,
    0⟩,
  ⟨⟨1050, 0, []⟩,
    ⟨1050, rawLanesWithFallback 1050 0 #v[0, (decodePositions 4 0x6ba00d5c01a500349), 0, (decodePositions 8 0x556e0aaa8151981953006b600d58016f802d2), (decodePositions 4 0x555605bec02d1802d3), ((Nat.shiftLeft 1 843) ||| (Nat.shiftLeft 1 15250)), (decodePositions 4 0x77340ee641dc983b8e), 0, ((Nat.shiftLeft 1 843) ||| (Nat.shiftLeft 1 15250)), (decodePositions 4 0x555605bec02d1802d3), ((Nat.shiftLeft 1 843) ||| (Nat.shiftLeft 1 15250)), 0, (decodePositions 4 0x82640ec6813b5019d2), ((Nat.shiftLeft 1 843) ||| (Nat.shiftLeft 1 15250)), (decodePositions 8 0x77360ee581d9103b1b05474067680ce98195a), 0, 0, (decodePositions 4 0x77340ee641dc983b8e), 0, ((Nat.shiftLeft 1 843) ||| (Nat.shiftLeft 1 15250)), 0, (decodePositions 4 0x6ba00d5c01a500349), ((Nat.shiftLeft 1 843) ||| (Nat.shiftLeft 1 15250)), (decodePositions 4 0x82640ec6813b5019d2)], [⟨(some 0), 1370, 4, true, 308⟩, ⟨(some 1), 15450, 2, true, 308⟩, ⟨(some 3), 4560, 10, false, 738⟩, ⟨(some 6), 26010, 8, false, 17882⟩, ⟨(some 8), 1034, 0, false, 1034⟩, ⟨(some 9), 32490, 3, false, 1034⟩], 0x1002430100002400302000001818480100000504009000181048010c0c00301000⟩,
    0⟩
]

theorem mdmlmPhaseRows5_0_checked : mdmlmPhaseRows5_0.all (fun row => row.check mdmlmPhaseLayer4) = true := by
  decide +kernel

theorem mdmlmPhaseRows5_0_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows5_0 c).Sound 5 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer4_sound mdmlmPhaseRows5_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
