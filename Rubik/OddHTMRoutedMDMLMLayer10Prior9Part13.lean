module

public import Rubik.OddHTMRoutedMDMLMLayer10Prior8
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmForCoverRows9_13 : List RawMixedReplayRow := [
  ⟨⟨5255, 0, []⟩,
    ⟨5255, rawLanesWithFallback 5255 0 #v[0, 0, (decodePositions 9 0x94950ff721f150332485c3109fb0126d0217380a5f), (decodePositions 7 0x2197c425b8474108cae0cc8c18f002f6f), (decodePositions 5 0x6cc80a41e0c7f014e782314), 0, ((Nat.shiftLeft 1 23601) ||| (Nat.shiftLeft 1 31828)), 0, 0, (decodePositions 6 0x4a4a86cc80bc8a0caa414e7822d7), 0, (decodePositions 9 0x7c540bc8a160c02b2e052cc094b8126d00ee180a5f), (decodePositions 4 0xb98614ef02480842a0), ((Nat.shiftLeft 1 13666)), ((Nat.shiftLeft 1 21251)), (decodePositions 7 0x199242f4585e540b862124041b7f830f1), 0, 0, (decodePositions 9 0x8b6f0cc9218a4c2e61852cc0a41e124041e14029cf), (decodePositions 6 0x4a3d894760c7d01808c21b782446), 0, (decodePositions 5 0x6b320c5261634c217383533), 0, (decodePositions 8 0x1292a1f1502f4585e540a5981240418fe01f57)], [⟨(some 0), 5212, 5, true, 1495⟩, ⟨(some 1), 11615, 3, false, 6040⟩, ⟨(some 3), 5534, 6, true, 344⟩, ⟨(some 6), 23251, 12, true, 5385⟩, ⟨(some 8), 40054, 3, false, 7882⟩, ⟨(some 9), 8852, 13, false, 5924⟩], 0x50c00103000c082180000002d0000101010c000400000000180001680485800000⟩,
    0⟩,
  ⟨⟨5337, 0, []⟩,
    ⟨5337, rawLanesWithFallback 5337 0 #v[0, ((Nat.shiftLeft 1 2163) ||| (Nat.shiftLeft 1 26553)), ((Nat.shiftLeft 1 20163) ||| (Nat.shiftLeft 1 27986)), 0, ((Nat.shiftLeft 1 24770) ||| (Nat.shiftLeft 1 34177)), 0, 0, 0, 0, (decodePositions 7 0x2297442c0885690f64618308279d02ffb), 0, ((Nat.shiftLeft 1 34177)), ((Nat.shiftLeft 1 20307) ||| (Nat.shiftLeft 1 22443)), 0, 0, ((Nat.shiftLeft 1 35421)), 0, 0, ((Nat.shiftLeft 1 26334)), 0, 0, 0, 0, 0], [⟨(some 0), 5724, 3, true, 2118⟩, ⟨(some 1), 11811, 10, true, 5829⟩, ⟨(some 3), 5340, 6, false, 824⟩, ⟨(some 6), 23427, 9, true, 6356⟩, ⟨(some 8), 39849, 1, true, 2577⟩, ⟨(some 9), 8697, 7, false, 3407⟩], 0x100000000400000010100003410000000000041000004300000⟩,
    0⟩,
  ⟨⟨5356, 0, []⟩,
    ⟨5356, rawLanesWithFallback 5356 0 #v[0, 0, ((Nat.shiftLeft 1 958)), 0, 0, 0, 0, ((Nat.shiftLeft 1 13973)), 0, ((Nat.shiftLeft 1 896) ||| (Nat.shiftLeft 1 958)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33275)), ((Nat.shiftLeft 1 957)), 0, 0, 0, ((Nat.shiftLeft 1 10518)), 0, 0, 0], [⟨(some 2), 5392, 0, false, 5392⟩, ⟨(some 3), 5302, 5, true, 985⟩, ⟨(some 4), 5307, 0, true, 5189⟩, ⟨(some 8), 39917, 6, false, 7436⟩, ⟨(some 9), 8716, 13, false, 868⟩], 0x200000000001040000000000000003000000100000000000100000000⟩,
    0⟩,
  ⟨⟨5359, 0, []⟩,
    ⟨5359, rawLanesWithFallback 5359 0 #v[0, 0, 0, ((Nat.shiftLeft 1 18630) ||| (Nat.shiftLeft 1 23345) ||| (Nat.shiftLeft 1 32963)), 0, ((Nat.shiftLeft 1 23345)), 0, (decodePositions 5 0x5dd30a75814b08246303010), ((Nat.shiftLeft 1 32963)), 0, (decodePositions 5 0x80c30bba616cc424630055b), 0, 0, ((Nat.shiftLeft 1 1371)), ((Nat.shiftLeft 1 1371) ||| (Nat.shiftLeft 1 18630) ||| (Nat.shiftLeft 1 33111)), 0, (decodePositions 5 0x80c30bba61231818080055b), 0, ((Nat.shiftLeft 1 3125) ||| (Nat.shiftLeft 1 30909) ||| (Nat.shiftLeft 1 33686)), 0, 0, 0, (decodePositions 4 0xb66214eb02961048c6), 0], [⟨(some 1), 11841, 12, false, 6929⟩, ⟨(some 2), 5385, 0, false, 5385⟩, ⟨(some 3), 5291, 15, true, 2026⟩, ⟨(some 4), 5310, 5, false, 175⟩, ⟨(some 7), 25633, 11, true, 1945⟩, ⟨(some 8), 39927, 0, true, 9035⟩], 0x2000000000c1000100000420080000000a0000082000000800005000000000⟩,
    0⟩,
  ⟨⟨5361, 0, []⟩,
    ⟨5361, rawLanesWithFallback 5361 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28064)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16828)), 0, 0, ((Nat.shiftLeft 1 16828)), 0, 0], [⟨(some 3), 5288, 6, false, 344⟩, ⟨(some 8), 39925, 12, false, 3569⟩], 0x1000000008000000000000000000000040000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5368, 0, []⟩,
    ⟨5368, rawLanesWithFallback 5368 0 #v[((Nat.shiftLeft 1 21321)), 0, 0, ((Nat.shiftLeft 1 21321)), 0, ((Nat.shiftLeft 1 21321)), 0, 0, 0, ((Nat.shiftLeft 1 14734)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32952)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21321)), 0, 0, 0], [⟨(some 2), 5380, 14, true, 824⟩, ⟨(some 4), 5325, 11, false, 5229⟩, ⟨(some 7), 25649, 11, true, 1917⟩, ⟨(some 8), 39923, 14, false, 6273⟩], 0x1000000000000040000000000000000800000000000400001000000020⟩,
    0⟩,
  ⟨⟨5372, 0, []⟩,
    ⟨5372, rawLanesWithFallback 5372 0 #v[((Nat.shiftLeft 1 27060)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 5282, 6, false, 338⟩], 0x10⟩,
    0⟩,
  ⟨⟨5378, 0, []⟩,
    ⟨5378, rawLanesWithFallback 5378 0 #v[0, ((Nat.shiftLeft 1 11665)), 0, (decodePositions 4 0x10f2a1867c2dd982d75), ((Nat.shiftLeft 1 15898)), (decodePositions 14 0x494e890be1080a1fecc3d28054e109020106701fac83df90761c0810c0ef580ce1), 0, 0, (decodePositions 4 0x12d86189140b978095f), 0, 0, 0, 0, (decodePositions 11 0x203803f7f873080aed21454c281784c6706fda09f500e2e01c33), (decodePositions 25 0x9bf612c442578c47ff88e270f4a01c96030bc05f480be3c1793428d50425c083080fd641f3f03a4c05aea0a1fc0e27816d4025b404244047e0011b), 0, 0, ((Nat.shiftLeft 1 5999)), ((Nat.shiftLeft 1 5999)), (decodePositions 21 0x962b1299021ed441d687eff0dbbe17b9c28378502f09f380eaf41bf6832be0567e0774c0e97814f1019c2023ac045380097), 0, 0, 0, 0], [⟨(some 0), 5682, 14, true, 1182⟩, ⟨(some 1), 11876, 6, true, 6797⟩, ⟨(some 7), 25664, 11, true, 1978⟩, ⟨(some 8), 39939, 0, true, 6797⟩, ⟨(some 9), 8738, 8, true, 1182⟩], 0xe0c01002000001c19030000000000020200000303400c0400100000⟩,
    0⟩,
  ⟨⟨5383, 0, []⟩,
    ⟨5383, rawLanesWithFallback 5383 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21420)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 25657, 4, true, 1945⟩], 0x2000000000000000000000⟩,
    0⟩,
  ⟨⟨5385, 0, []⟩,
    ⟨5385, rawLanesWithFallback 5385 0 #v[0, ((Nat.shiftLeft 1 17697) ||| (Nat.shiftLeft 1 21003) ||| (Nat.shiftLeft 1 38148)), ((Nat.shiftLeft 1 11563) ||| (Nat.shiftLeft 1 20281) ||| (Nat.shiftLeft 1 20301)), 0, 0, ((Nat.shiftLeft 1 21867)), 0, 0, 0, ((Nat.shiftLeft 1 24571)), 0, 0, (decodePositions 5 0x55770a5d61102c1f3d80873), 0, ((Nat.shiftLeft 1 32511)), ((Nat.shiftLeft 1 11563) ||| (Nat.shiftLeft 1 21227)), 0, ((Nat.shiftLeft 1 17419) ||| (Nat.shiftLeft 1 21460)), 0, 0, 0, ((Nat.shiftLeft 1 28927) ||| (Nat.shiftLeft 1 30806) ||| (Nat.shiftLeft 1 39742)), 0, 0], [⟨(some 0), 5676, 3, false, 2118⟩, ⟨(some 1), 11864, 15, false, 5829⟩, ⟨(some 4), 5359, 0, false, 5359⟩, ⟨(some 8), 39956, 0, true, 7124⟩, ⟨(some 9), 8745, 7, false, 2747⟩], 0x1200000000210000c0000800620000002000000000010000000080901000⟩,
    0⟩,
  ⟨⟨5390, 0, []⟩,
    ⟨5390, rawLanesWithFallback 5390 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 2618)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34350)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 5309, 0, true, 5187⟩, ⟨(some 8), 39951, 0, true, 6923⟩], 0x40000000000000020000000000000⟩,
    0⟩,
  ⟨⟨5392, 0, []⟩,
    ⟨5392, rawLanesWithFallback 5392 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 22285)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22285)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 5302, 5, true, 985⟩], 0x1000000000000000000000000000000800000000000⟩,
    0⟩,
  ⟨⟨5399, 0, []⟩,
    ⟨5399, rawLanesWithFallback 5399 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27946)), 0, ((Nat.shiftLeft 1 27946)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27946)), 0], [⟨(some 2), 5282, 6, false, 338⟩, ⟨(some 4), 5372, 0, false, 5372⟩], 0x80000000000000000000000000000000000000000100001000000000000000⟩,
    0⟩,
  ⟨⟨5425, 0, []⟩,
    ⟨5425, rawLanesWithFallback 5425 0 #v[0, 0, 0, ((Nat.shiftLeft 1 3010)), ((Nat.shiftLeft 1 11997) ||| (Nat.shiftLeft 1 26853)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18545) ||| (Nat.shiftLeft 1 26853)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26853)), 0, 0, 0, ((Nat.shiftLeft 1 18545)), 0, 0], [⟨(some 0), 5637, 0, true, 5441⟩, ⟨(some 1), 11911, 5, true, 5441⟩, ⟨(some 4), 5446, 5, true, 1111⟩], 0x20000000000100000000000006000000000000000000000204000000000⟩,
    0⟩,
  ⟨⟨5441, 0, []⟩,
    ⟨5441, rawLanesWithFallback 5441 0 #v[((Nat.shiftLeft 1 12928) ||| (Nat.shiftLeft 1 38544)), 0, 0, (decodePositions 9 0x991d1116e2205842af083880e52a172542e4005705), 0, ((Nat.shiftLeft 1 22771)), 0, ((Nat.shiftLeft 1 21190) ||| (Nat.shiftLeft 1 23140)), 0, 0, ((Nat.shiftLeft 1 7075) ||| (Nat.shiftLeft 1 27571) ||| (Nat.shiftLeft 1 38186)), 0, 0, (decodePositions 7 0x1d760309d84ba006164055dc0a3481031), (decodePositions 9 0x90950da0816fb02da7050cf08a560f4ac19c5820eb), 0, (decodePositions 5 0x92261131a1acb026e901eab), 0, 0, (decodePositions 4 0xb92a172002cc183c9c), (decodePositions 7 0x26c1c4ca88855a0d7660ca000f5580a17), 0, 0, 0], [⟨(some 0), 5622, 0, false, 5622⟩, ⟨(some 1), 11920, 0, false, 11920⟩, ⟨(some 2), 5446, 5, true, 1111⟩, ⟨(some 4), 5432, 9, true, 1111⟩, ⟨(some 7), 25504, 11, true, 1312⟩, ⟨(some 8), 39760, 2, true, 6987⟩, ⟨(some 9), 9064, 10, true, 6987⟩], 0x600c0000060600149803000000028000000080000200040c00000002⟩,
    0⟩,
  ⟨⟨5444, 0, []⟩,
    ⟨5444, rawLanesWithFallback 5444 0 #v[((Nat.shiftLeft 1 20691)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 5428, 5, true, 1825⟩], 0x8⟩,
    0⟩,
  ⟨⟨5487, 0, []⟩,
    ⟨5487, rawLanesWithFallback 5487 0 #v[0, 0, ((Nat.shiftLeft 1 37970)), 0, 0, ((Nat.shiftLeft 1 29224)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5579, 11, false, 5391⟩, ⟨(some 4), 5470, 5, true, 871⟩], 0x1000000000800000⟩,
    0⟩,
  ⟨⟨5488, 0, []⟩,
    ⟨5488, rawLanesWithFallback 5488 0 #v[0, ((Nat.shiftLeft 1 25054)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23357)), 0, 0, 0, 0, 0], [⟨(some 0), 5575, 11, false, 5383⟩, ⟨(some 6), 23369, 2, false, 7163⟩], 0x2000000000000000000000000000000000000000000000001000⟩,
    0⟩,
  ⟨⟨5490, 0, []⟩,
    ⟨5490, rawLanesWithFallback 5490 0 #v[0, ((Nat.shiftLeft 1 16715) ||| (Nat.shiftLeft 1 18513) ||| (Nat.shiftLeft 1 24845)), (decodePositions 6 0x3cdf8610d08fb60e5dc1a8d81d8f), (decodePositions 14 0x4137880a70e5c21c850390385d850b7ee162a829dd835800663808ebc0d2780927), ((Nat.shiftLeft 1 2535) ||| (Nat.shiftLeft 1 18245)), (decodePositions 7 0x1595c2a8684aad0919c11f5c05af80a17), 0, ((Nat.shiftLeft 1 13084) ||| (Nat.shiftLeft 1 21394)), (decodePositions 12 0x128d6177e82e070548a0a7301382825c6837a506b000b858077b80e95), ((Nat.shiftLeft 1 8896) ||| (Nat.shiftLeft 1 19348) ||| (Nat.shiftLeft 1 32319)), 0, (decodePositions 5 0x6bb108fb611d14116001d8f), ((Nat.shiftLeft 1 2155) ||| (Nat.shiftLeft 1 19555) ||| (Nat.shiftLeft 1 21965)), (decodePositions 23 0x275e04c368946b1235c21568372806d7e0d6581a4f42bf404eb80971a12aa024258429f0775e0d6000d9f811c7022dc03a5405ef80093), (decodePositions 13 0x9d781180e1b94035b4861cb0b81c1382825c6848eb0882a0b60c0555006aa), (decodePositions 4 0xddd21ae902c900351b), ((Nat.shiftLeft 1 13084)), 0, (decodePositions 6 0x35d88610d0b24011d141b5b8351b), (decodePositions 20 0x12b96251ac49f2880c2100a01d61439a28711a0e22a1b9402bf404df80954a11e8c238003e7a07cc6085cc078d007da), ((Nat.shiftLeft 1 13084)), 0, 0, ((Nat.shiftLeft 1 18245) ||| (Nat.shiftLeft 1 19555) ||| (Nat.shiftLeft 1 23579))], [⟨(some 0), 5570, 6, false, 1182⟩, ⟨(some 1), 11972, 12, false, 6797⟩, ⟨(some 2), 5516, 0, false, 5516⟩, ⟨(some 3), 5410, 5, false, 985⟩, ⟨(some 6), 23374, 12, true, 6082⟩, ⟨(some 7), 25534, 11, false, 2816⟩, ⟨(some 8), 39812, 13, false, 7628⟩, ⟨(some 9), 9094, 3, false, 6446⟩], 0x10800000010c0c8580000850981b0301000c002016062100000300481da1101000⟩,
    0⟩,
  ⟨⟨5491, 0, []⟩,
    ⟨5491, rawLanesWithFallback 5491 0 #v[((Nat.shiftLeft 1 23074)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23074)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23074)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23609)), 0], [⟨(some 0), 5571, 4, true, 3043⟩, ⟨(some 1), 11973, 12, false, 6923⟩], 0x10000000000000000000000001000000000000020000000000000000000002⟩,
    0⟩,
  ⟨⟨5508, 0, []⟩,
    ⟨5508, rawLanesWithFallback 5508 0 #v[((Nat.shiftLeft 1 12470)), 0, 0, ((Nat.shiftLeft 1 12470)), 0, ((Nat.shiftLeft 1 12470)), 0, 0, ((Nat.shiftLeft 1 12470)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 5421, 1, true, 2301⟩, ⟨(some 7), 25550, 2, true, 2301⟩], 0x1000000000400001000000008⟩,
    0⟩,
  ⟨⟨5516, 0, []⟩,
    ⟨5516, rawLanesWithFallback 5516 0 #v[(decodePositions 4 0x1008c1e8e821f380a3b), 0, (decodePositions 19 0x2648849f588d910fb301f5dc36a7861ae0c260178b42e418592b08bac0c87418bf0300f03ce801084020080383), (decodePositions 23 0x26f844d30899c7130e21ff043d138757e0de221b22433e7066440c80016b782b428568108b72100dc07f280b2600b1e014fc023200191), (decodePositions 21 0x992212896250544a05893eb120fa236443ecc07a780da9e1b3d4309805e2d0b14e14e941b8b0321d062fc0c1fc180781c8b), (decodePositions 21 0x9a61130ec1f97c36d185c210ad021595029da8508d09c181187c21f3833e1045cc0481c07d000df60164c02b00051d8053f), 0, (decodePositions 18 0x4df089a6113312264fc4b0687a220d91e19abc3237863970b73214d3c27f983d5706b300ced0115201b49), 0, (decodePositions 14 0x4c910944b1282a2364434fd8673d0b906164ac29b404f5f0643a0ad54021080383), 0, (decodePositions 10 0x4a0a893eb11c2623644388d067450cade1720c2c53853a5), (decodePositions 14 0x4c910944b1282a241f4367a869fb0c2601720c2d87853d50a7300c60c0f3a00593), (decodePositions 21 0x9a7910eb01ffa43d11075430cd5e16b782d3f8540b0a7ce14bbc2961043e70801c0f55c150a020c702ba80535c063a003f7), 0, (decodePositions 13 0x99221282a2502c38da061ab0c260172582e3c05a310a74a14e6007f380421), 0, 0, (decodePositions 20 0x132442536c4a0588d350e3681c468367a861300bc5a172582cc0058a70abfe14e9429b4050a708b8a0ad540754808ae), (decodePositions 12 0x116cc1fdd03baa0758a0dae61875c2e008508d06df203658051d803f7), 0, 0, 0, (decodePositions 15 0x25054469a880ce0e3681b53c32b7861300b92c157fc29d283183056aa03aa4020080383)], [⟨(some 0), 5544, 9, false, 2905⟩, ⟨(some 1), 11985, 4, false, 6875⟩, ⟨(some 2), 5410, 5, false, 985⟩, ⟨(some 4), 5490, 0, false, 5490⟩, ⟨(some 5), 2517, 0, true, 1241⟩, ⟨(some 7), 25557, 2, true, 2577⟩, ⟨(some 8), 39825, 3, true, 6183⟩, ⟨(some 9), 9117, 15, false, 7649⟩], 0x64c00000000c0c13800000e040031372ec9400113000c8c0031220e4c991800224⟩,
    0⟩,
  ⟨⟨5622, 0, []⟩,
    ⟨5622, rawLanesWithFallback 5622 0 #v[0, 0, ((Nat.shiftLeft 1 14262) ||| (Nat.shiftLeft 1 30486)), 0, 0, ((Nat.shiftLeft 1 24688)), 0, 0, ((Nat.shiftLeft 1 12653) ||| (Nat.shiftLeft 1 22765)), ((Nat.shiftLeft 1 37713)), 0, ((Nat.shiftLeft 1 14262)), ((Nat.shiftLeft 1 7548)), ((Nat.shiftLeft 1 29064)), ((Nat.shiftLeft 1 2397)), 0, 0, 0, ((Nat.shiftLeft 1 11977)), ((Nat.shiftLeft 1 3785) ||| (Nat.shiftLeft 1 18590) ||| (Nat.shiftLeft 1 19107)), 0, ((Nat.shiftLeft 1 1824) ||| (Nat.shiftLeft 1 30486)), ((Nat.shiftLeft 1 21411)), ((Nat.shiftLeft 1 1824) ||| (Nat.shiftLeft 1 30486) ||| (Nat.shiftLeft 1 37713))], [⟨(some 0), 5441, 0, false, 5441⟩, ⟨(some 1), 12103, 3, false, 5441⟩, ⟨(some 2), 5646, 1, false, 2281⟩, ⟨(some 4), 5118, 9, false, 2281⟩, ⟨(some 5), 2736, 10, false, 2281⟩, ⟨(some 7), 25776, 2, false, 2281⟩, ⟨(some 8), 40198, 7, false, 5441⟩, ⟨(some 9), 9224, 6, false, 5441⟩], 0x68000814000c080200000000000a00002040001002040000020000000018000000⟩,
    0⟩,
  ⟨⟨5807, 0, []⟩,
    ⟨5807, rawLanesWithFallback 5807 0 #v[((Nat.shiftLeft 1 15474)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15474)), 0, 0, 0], [⟨(some 3), 10004, 15, true, 6307⟩], 0x100000000000000000000000000000000000000000000000000000010⟩,
    0⟩
]

theorem mdmlmForCoverRows9_13_checked : mdmlmForCoverRows9_13.all (fun row => row.check mdmlmPhaseLayer8ForCover) = true := by
  decide +kernel

theorem mdmlmForCoverRows9_13_sound : ∀ c, (savedRawMixedLayer mdmlmForCoverRows9_13 c).Sound 9 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer8ForCover_sound mdmlmForCoverRows9_13_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
