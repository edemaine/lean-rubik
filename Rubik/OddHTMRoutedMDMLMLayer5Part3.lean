module

public import Rubik.OddHTMRoutedMDMLMLayer4
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows5_3 : List RawMixedReplayRow := [
  ⟨⟨6117, 0, []⟩,
    ⟨6117, rawLanesWithFallback 6117 0 #v[((Nat.shiftLeft 1 21196) ||| (Nat.shiftLeft 1 26380)), 0, 0, ((Nat.shiftLeft 1 21196)), 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x11e501ebe0338c052c8), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26380)), 0, 0, 0, 0], [⟨(some 2), 8884, 15, false, 1820⟩, ⟨(some 4), 6814, 0, false, 6814⟩, ⟨(some 6), 20996, 10, false, 8929⟩, ⟨(some 8), 36273, 8, false, 6117⟩, ⟨(some 9), 7318, 14, false, 471⟩], 0x100000000000000000600000000000000000000000004000000080⟩,
    0⟩,
  ⟨⟨6177, 0, []⟩,
    ⟨6177, rawLanesWithFallback 6177 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21396) ||| (Nat.shiftLeft 1 26572)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9833, 11, true, 6117⟩], 0x1000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6179, 0, []⟩,
    ⟨6179, rawLanesWithFallback 6179 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5623)), 0, ((Nat.shiftLeft 1 5623) ||| (Nat.shiftLeft 1 21396)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5623)), 0], [⟨(some 2), 9080, 6, true, 1197⟩, ⟨(some 7), 26189, 5, true, 6814⟩], 0x400000000000000010000002000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6268, 0, []⟩,
    ⟨6268, rawLanesWithFallback 6268 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21196)), 0, 0, ((Nat.shiftLeft 1 5722)), 0], [⟨(some 2), 9286, 0, false, 9286⟩, ⟨(some 7), 26458, 7, false, 9286⟩], 0x400000000100000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6310, 0, []⟩,
    ⟨6310, rawLanesWithFallback 6310 0 #v[0, 0, 0, ((Nat.shiftLeft 1 21171)), 0, ((Nat.shiftLeft 1 19402)), 0, 0, ((Nat.shiftLeft 1 21171)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19402)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 6542, 6, false, 1291⟩, ⟨(some 5), 1291, 0, false, 1291⟩], 0x10000000000000000200000001000008000000000⟩,
    0⟩,
  ⟨⟨6346, 0, []⟩,
    ⟨6346, rawLanesWithFallback 6346 0 #v[0, 0, 0, ((Nat.shiftLeft 1 32362)), 0, ((Nat.shiftLeft 1 21221)), 0, 0, ((Nat.shiftLeft 1 21221)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32362)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9250, 1, false, 2587⟩, ⟨(some 3), 9489, 13, false, 5217⟩, ⟨(some 4), 6562, 7, false, 1312⟩, ⟨(some 7), 26500, 4, false, 2587⟩], 0x2000000000000001000000000800004000000000⟩,
    0⟩,
  ⟨⟨6401, 0, []⟩,
    ⟨6401, rawLanesWithFallback 6401 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22493) ||| (Nat.shiftLeft 1 39800)), 0, 0, ((Nat.shiftLeft 1 20943) ||| (Nat.shiftLeft 1 36087)), 0, 0, 0, 0, 0], [⟨(some 8), 36040, 8, false, 12866⟩, ⟨(some 9), 7898, 10, true, 7729⟩], 0x180000000c0000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6405, 0, []⟩,
    ⟨6405, rawLanesWithFallback 6405 0 #v[((Nat.shiftLeft 1 21076) ||| (Nat.shiftLeft 1 21084)), ((Nat.shiftLeft 1 21088)), 0, 0, (decodePositions 4 0x11ab019860293005250), 0, ((Nat.shiftLeft 1 21088)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21088)), 0, 0, 0, ((Nat.shiftLeft 1 21076) ||| (Nat.shiftLeft 1 21084)), 0, 0, 0, 0, 0, 0, (decodePositions 5 0x7be10b0de140042517831b9)], [⟨none, 6405, 0, false, 6405⟩, ⟨(some 3), 9406, 7, true, 165⟩, ⟨(some 4), 6987, 0, false, 6987⟩, ⟨(some 5), 1370, 4, true, 308⟩, ⟨(some 6), 21585, 8, false, 6405⟩, ⟨(some 8), 36044, 4, false, 8929⟩], 0x182000000000000000004000000000001000000000000000800025100000000840⟩,
    0⟩,
  ⟨⟨6416, 0, []⟩,
    ⟨6416, rawLanesWithFallback 6416 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26044)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21548) ||| (Nat.shiftLeft 1 26044)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21548)), 0], [⟨(some 3), 9420, 7, true, 1820⟩, ⟨(some 6), 21507, 10, false, 9286⟩], 0x200000000000000001000000000000000000000000000000800000000000000⟩,
    0⟩,
  ⟨⟨6446, 0, []⟩,
    ⟨6446, rawLanesWithFallback 6446 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5075) ||| (Nat.shiftLeft 1 20291)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6058, 14, false, 1197⟩, ⟨(some 1), 10775, 11, false, 2121⟩], 0xc00000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6611, 0, []⟩,
    ⟨6611, rawLanesWithFallback 6611 0 #v[0, 0, 0, ((Nat.shiftLeft 1 34855)), 0, ((Nat.shiftLeft 1 23623)), 0, 0, ((Nat.shiftLeft 1 23623)), 0, ((Nat.shiftLeft 1 23623)), 0, 0, ((Nat.shiftLeft 1 34855)), ((Nat.shiftLeft 1 34855)), 0, 0, (decodePositions 4 0x1320c220842e5305c41), 0, ((Nat.shiftLeft 1 23623)), 0, (decodePositions 4 0x1110222098369085c46), ((Nat.shiftLeft 1 34855)), 0], [⟨(some 0), 6615, 0, false, 6615⟩, ⟨(some 1), 10931, 8, false, 6615⟩, ⟨(some 2), 5840, 6, true, 1312⟩, ⟨(some 3), 9224, 6, false, 5441⟩, ⟨(some 4), 9968, 15, true, 1312⟩, ⟨(some 6), 22013, 4, false, 5441⟩, ⟨(some 8), 38875, 2, true, 5441⟩, ⟨(some 9), 6994, 7, true, 5441⟩], 0x23010000200030200000004010000000200000080000001000010000000000⟩,
    0⟩,
  ⟨⟨6615, 0, []⟩,
    ⟨6615, rawLanesWithFallback 6615 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39175)), 0, 0, 0, 0, ((Nat.shiftLeft 1 39175)), 0, 0, 0, 0], [⟨(some 2), 5854, 0, false, 5854⟩, ⟨(some 4), 9982, 14, true, 1291⟩], 0x400000000000002000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6620, 0, []⟩,
    ⟨6620, rawLanesWithFallback 6620 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5335) ||| (Nat.shiftLeft 1 23167)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9233, 6, true, 6117⟩], 0x200000000000000000000⟩,
    0⟩,
  ⟨⟨6797, 0, []⟩,
    ⟨6797, rawLanesWithFallback 6797 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xc17e13f341ce083858), 0, 0, 0, 0, 0, (decodePositions 4 0x73820e1601a1482a50), 0, 0], [⟨(some 2), 6113, 0, false, 6113⟩, ⟨(some 7), 27083, 12, false, 11733⟩], 0x800000000000000001000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6814, 0, []⟩,
    ⟨6814, rawLanesWithFallback 6814 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18124)), 0, 0, 0, 0, ((Nat.shiftLeft 1 18124)), 0, 0, 0, 0], [⟨(some 3), 8884, 15, false, 1820⟩, ⟨(some 5), 1891, 0, false, 1891⟩], 0x200000000000010000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨6950, 0, []⟩,
    ⟨6950, rawLanesWithFallback 6950 0 #v[((Nat.shiftLeft 1 23626) ||| (Nat.shiftLeft 1 39267)), 0, (decodePositions 4 0x132ea265a42e2885c49), 0, 0, ((Nat.shiftLeft 1 23626) ||| (Nat.shiftLeft 1 39267)), 0, ((Nat.shiftLeft 1 23626)), 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x132c8265842e2305c44), ((Nat.shiftLeft 1 23626) ||| (Nat.shiftLeft 1 39267)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39267)), 0], [⟨(some 0), 6994, 7, true, 5441⟩, ⟨(some 1), 11270, 6, true, 5441⟩, ⟨(some 2), 6142, 1, true, 883⟩, ⟨(some 3), 9055, 0, false, 9055⟩, ⟨(some 4), 9798, 8, true, 9294⟩, ⟨(some 6), 21952, 10, false, 6615⟩, ⟨(some 8), 38342, 3, false, 6955⟩, ⟨(some 9), 6955, 0, false, 6955⟩], 0x200000000000000600c0c00000000000000000001000011000000181800010⟩,
    0⟩,
  ⟨⟨6955, 0, []⟩,
    ⟨6955, rawLanesWithFallback 6955 0 #v[((Nat.shiftLeft 1 23621) ||| (Nat.shiftLeft 1 23624)), ((Nat.shiftLeft 1 23627)), 0, 0, ((Nat.shiftLeft 1 23627)), 0, ((Nat.shiftLeft 1 23627)), ((Nat.shiftLeft 1 23621) ||| (Nat.shiftLeft 1 23624)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23627)), 0, 0, 0, ((Nat.shiftLeft 1 23621) ||| (Nat.shiftLeft 1 23624)), 0, 0, 0, 0, 0, 0, 0], [⟨none, 6955, 0, false, 6955⟩, ⟨(some 0), 6987, 0, false, 6987⟩, ⟨(some 1), 11275, 9, false, 6987⟩, ⟨(some 4), 9813, 10, true, 7169⟩], 0x20000000000010000000000000c0040000100000000806⟩,
    0⟩,
  ⟨⟨6987, 0, []⟩,
    ⟨6987, rawLanesWithFallback 6987 0 #v[((Nat.shiftLeft 1 23717) ||| (Nat.shiftLeft 1 23720)), 0, 0, ((Nat.shiftLeft 1 23720)), ((Nat.shiftLeft 1 18700) ||| (Nat.shiftLeft 1 22644) ||| (Nat.shiftLeft 1 39179)), 0, 0, ((Nat.shiftLeft 1 23717) ||| (Nat.shiftLeft 1 23720)), 0, 0, ((Nat.shiftLeft 1 23717)), 0, ((Nat.shiftLeft 1 23723)), 0, ((Nat.shiftLeft 1 23717)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23720)), 0, 0, 0, (decodePositions 5 0x88820da6417288280403508)], [⟨(some 0), 6955, 0, false, 6955⟩, ⟨(some 1), 11307, 5, false, 6955⟩, ⟨(some 2), 6405, 0, false, 6405⟩, ⟨(some 4), 9406, 7, true, 165⟩, ⟨(some 5), 1971, 4, true, 165⟩, ⟨(some 7), 27177, 5, false, 6405⟩, ⟨(some 8), 38684, 2, false, 9055⟩], 0x2140000000000400000000000010000080000100000000c0000026000400000006⟩,
    0⟩,
  ⟨⟨7029, 0, []⟩,
    ⟨7029, rawLanesWithFallback 7029 0 #v[0, 0, 0, ((Nat.shiftLeft 1 23049)), 0, ((Nat.shiftLeft 1 18652)), 0, ((Nat.shiftLeft 1 18652) ||| (Nat.shiftLeft 1 23049)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18652) ||| (Nat.shiftLeft 1 23049)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 9420, 7, true, 1820⟩, ⟨(some 5), 1940, 0, true, 1820⟩], 0x2000000000000000000000000800001000008000000000⟩,
    0⟩,
  ⟨⟨7136, 0, []⟩,
    ⟨7136, rawLanesWithFallback 7136 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21010) ||| (Nat.shiftLeft 1 23569)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20427) ||| (Nat.shiftLeft 1 23569))], [⟨(some 0), 6805, 12, false, 2121⟩, ⟨(some 1), 11456, 11, false, 6814⟩], 0xc000000000000000200000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨7169, 0, []⟩,
    ⟨7169, rawLanesWithFallback 7169 0 #v[((Nat.shiftLeft 1 23051) ||| (Nat.shiftLeft 1 23165)), ((Nat.shiftLeft 1 389) ||| (Nat.shiftLeft 1 23045)), 0, ((Nat.shiftLeft 1 23051)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23171)), 0, ((Nat.shiftLeft 1 23165)), 0, 0, 0, 0, 0, 0, (decodePositions 4 0x1346c226b4360405b8d), 0, 0], [⟨(some 0), 6774, 5, true, 299⟩, ⟨(some 1), 11489, 11, false, 7169⟩, ⟨(some 2), 5996, 0, false, 5996⟩, ⟨(some 3), 8657, 13, false, 165⟩, ⟨(some 6), 22283, 4, true, 6405⟩, ⟨(some 8), 38610, 2, false, 9294⟩], 0x1400000000000000000001000008000000000000000000000000400009006⟩,
    0⟩,
  ⟨⟨7397, 0, []⟩,
    ⟨7397, rawLanesWithFallback 7397 0 #v[((Nat.shiftLeft 1 22600) ||| (Nat.shiftLeft 1 24907)), 0, 0, ((Nat.shiftLeft 1 24907)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22600)), 0, ((Nat.shiftLeft 1 22600) ||| (Nat.shiftLeft 1 24907)), 0, 0, ((Nat.shiftLeft 1 22600)), 0, 0, 0, 0], [⟨none, 7397, 0, false, 7397⟩, ⟨(some 2), 7301, 13, false, 3094⟩, ⟨(some 3), 7682, 6, true, 343⟩, ⟨(some 4), 7898, 10, true, 7729⟩, ⟨(some 7), 28283, 11, false, 7911⟩], 0x400000010000002000000000000000000000000000000200000010⟩,
    0⟩,
  ⟨⟨7628, 0, []⟩,
    ⟨7628, rawLanesWithFallback 7628 0 #v[0, (decodePositions 4 0xe41215cfc2b3c8009f), ((Nat.shiftLeft 1 22137) ||| (Nat.shiftLeft 1 29193)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9912, 3, true, 343⟩, ⟨(some 1), 12644, 6, false, 6814⟩], 0x1803000⟩,
    0⟩,
  ⟨⟨7633, 0, []⟩,
    ⟨7633, rawLanesWithFallback 7633 0 #v[((Nat.shiftLeft 1 22983) ||| (Nat.shiftLeft 1 23603)), 0, 0, ((Nat.shiftLeft 1 23603)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22983)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 7608, 9, false, 343⟩, ⟨(some 5), 3313, 10, false, 343⟩], 0x400000000000004000000020⟩,
    0⟩,
  ⟨⟨7647, 0, []⟩,
    ⟨7647, rawLanesWithFallback 7647 0 #v[((Nat.shiftLeft 1 22876) ||| (Nat.shiftLeft 1 28788)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 7574, 6, true, 471⟩], 0x10⟩,
    0⟩,
  ⟨⟨7659, 0, []⟩,
    ⟨7659, rawLanesWithFallback 7659 0 #v[((Nat.shiftLeft 1 21472) ||| (Nat.shiftLeft 1 22455)), 0, 0, ((Nat.shiftLeft 1 21472)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22455)), 0, 0, 0, 0], [⟨(some 3), 7608, 9, false, 343⟩, ⟨(some 6), 20505, 11, true, 2121⟩], 0x1000000000000000000000000000000000000000000002000000010⟩,
    0⟩,
  ⟨⟨7729, 0, []⟩,
    ⟨7729, rawLanesWithFallback 7729 0 #v[((Nat.shiftLeft 1 22317) ||| (Nat.shiftLeft 1 22961)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22961)), 0, 0, ((Nat.shiftLeft 1 22954) ||| (Nat.shiftLeft 1 22958)), 0, ((Nat.shiftLeft 1 22317)), 0, ((Nat.shiftLeft 1 22299) ||| (Nat.shiftLeft 1 22315)), 0, 0], [⟨(some 0), 9813, 10, true, 7169⟩, ⟨(some 1), 12777, 14, true, 7169⟩], 0x10000040000200000001000000000000000000000000000000000000006⟩,
    0⟩,
  ⟨⟨7751, 0, []⟩,
    ⟨7751, rawLanesWithFallback 7751 0 #v[0, 0, 0, ((Nat.shiftLeft 1 22443)), 0, ((Nat.shiftLeft 1 17176)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 7263, 7, true, 2121⟩, ⟨(some 5), 3431, 0, true, 2121⟩], 0x1000008000000000⟩,
    0⟩,
  ⟨⟨7756, 0, []⟩,
    ⟨7756, rawLanesWithFallback 7756 0 #v[0, 0, 0, ((Nat.shiftLeft 1 24693)), 0, ((Nat.shiftLeft 1 22985)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 7875, 10, true, 7397⟩, ⟨(some 7), 28642, 13, true, 7397⟩], 0x8000001000000000⟩,
    0⟩,
  ⟨⟨7882, 0, []⟩,
    ⟨7882, rawLanesWithFallback 7882 0 #v[0, 0, ((Nat.shiftLeft 1 22049) ||| (Nat.shiftLeft 1 33641)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9662, 11, true, 9286⟩, ⟨(some 1), 12919, 12, false, 7397⟩], 0x1800000⟩,
    0⟩,
  ⟨⟨7907, 0, []⟩,
    ⟨7907, rawLanesWithFallback 7907 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x136ca213882c0b057f5), 0, 0, 0, ((Nat.shiftLeft 1 27118)), 0, 0], [⟨none, 7907, 0, false, 7907⟩, ⟨(some 1), 12875, 8, false, 7911⟩, ⟨(some 8), 37705, 3, true, 2587⟩, ⟨(some 9), 6390, 5, true, 2587⟩], 0x8000000030200000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨7911, 0, []⟩,
    ⟨7911, rawLanesWithFallback 7911 0 #v[((Nat.shiftLeft 1 22516) ||| (Nat.shiftLeft 1 39780)), 0, 0, ((Nat.shiftLeft 1 22516)), 0, ((Nat.shiftLeft 1 39780)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22516)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39780)), (decodePositions 12 0x1241e247c8450b87dd20fb821a7bc34e1055c20ab4213c44092f80a59), 0, 0, 0], [⟨(some 0), 9635, 8, false, 7907⟩, ⟨(some 1), 12879, 4, false, 11733⟩, ⟨(some 2), 7414, 13, false, 7397⟩, ⟨(some 3), 7318, 14, false, 471⟩, ⟨(some 4), 7695, 15, false, 2121⟩, ⟨(some 8), 37721, 1, false, 6405⟩, ⟨(some 9), 6405, 0, false, 6405⟩], 0x6060400000000000000200000000000000000000010000001000000010⟩,
    0⟩
]

theorem mdmlmPhaseRows5_3_checked : mdmlmPhaseRows5_3.all (fun row => row.check mdmlmPhaseLayer4) = true := by
  decide +kernel

theorem mdmlmPhaseRows5_3_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows5_3 c).Sound 5 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer4_sound mdmlmPhaseRows5_3_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
