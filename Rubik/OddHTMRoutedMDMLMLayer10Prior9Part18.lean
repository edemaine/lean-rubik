module

public import Rubik.OddHTMRoutedMDMLMLayer10Prior8
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmForCoverRows9_18 : List RawMixedReplayRow := [
  ⟨⟨7007, 0, []⟩,
    ⟨7007, rawLanesWithFallback 7007 0 #v[0, ((Nat.shiftLeft 1 17632) ||| (Nat.shiftLeft 1 28632)), (decodePositions 5 0x72b00b7500d1600e870075c), 0, ((Nat.shiftLeft 1 17632)), 0, ((Nat.shiftLeft 1 1884) ||| (Nat.shiftLeft 1 23032)), 0, 0, 0, 0, ((Nat.shiftLeft 1 13400) ||| (Nat.shiftLeft 1 23021) ||| (Nat.shiftLeft 1 23464)), ((Nat.shiftLeft 1 32049)), 0, 0, ((Nat.shiftLeft 1 2133) ||| (Nat.shiftLeft 1 6439) ||| (Nat.shiftLeft 1 39096)), 0, 0, (decodePositions 4 0x13170108c020f0017d5), 0, 0, ((Nat.shiftLeft 1 2972)), 0, ((Nat.shiftLeft 1 23464))], [⟨(some 0), 6940, 8, false, 2243⟩, ⟨(some 1), 11327, 11, false, 6945⟩, ⟨(some 3), 8786, 9, false, 1375⟩, ⟨(some 8), 38675, 2, false, 7647⟩, ⟨(some 9), 6620, 0, false, 6620⟩], 0x800000010000010400000042000000004024000000000000480000400005003000⟩,
    0⟩,
  ⟨⟨7019, 0, []⟩,
    ⟨7019, rawLanesWithFallback 7019 0 #v[((Nat.shiftLeft 1 14306)), 0, 0, ((Nat.shiftLeft 1 14306)), 0, 0, 0, ((Nat.shiftLeft 1 14306)), 0, 0, ((Nat.shiftLeft 1 14306)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14306)), 0, 0, ((Nat.shiftLeft 1 4240) ||| (Nat.shiftLeft 1 14306)), 0, 0, ((Nat.shiftLeft 1 14306)), 0], [⟨(some 2), 6427, 0, false, 6427⟩, ⟨(some 3), 8820, 6, false, 1117⟩, ⟨(some 6), 22115, 8, false, 6929⟩, ⟨(some 7), 27149, 7, false, 6448⟩], 0x20000001100000001000000000000000020000000100000000001000000100⟩,
    0⟩,
  ⟨⟨7029, 0, []⟩,
    ⟨7029, rawLanesWithFallback 7029 0 #v[((Nat.shiftLeft 1 13420)), ((Nat.shiftLeft 1 1308)), ((Nat.shiftLeft 1 18512)), (decodePositions 5 0x83670fd9a16dd41a5f80dba), ((Nat.shiftLeft 1 23479)), (decodePositions 14 0x4b11883ff106ce1e7cc35c106b7b0bf641237822ff83f7706d680acf806ef00dc3), ((Nat.shiftLeft 1 23698)), (decodePositions 14 0x39b586c450d2ae1a43830a085c810b6ea16ae8246f036b406d620ce68145281f82), 0, ((Nat.shiftLeft 1 32761) ||| (Nat.shiftLeft 1 39192)), 0, 0, (decodePositions 4 0x1323020fe019fb802eb), 0, 0, 0, (decodePositions 20 0x12f8e20fa840cf0788f0b6ea169a02558848de090be11f9c23cf84776089641020420290398a01eda0354c063280b23), ((Nat.shiftLeft 1 18512) ||| (Nat.shiftLeft 1 23698)), 0, 0, 0, ((Nat.shiftLeft 1 1033) ||| (Nat.shiftLeft 1 9806) ||| (Nat.shiftLeft 1 20740)), 0, 0], [⟨(some 0), 6913, 4, false, 3389⟩, ⟨(some 1), 11349, 2, true, 5939⟩, ⟨(some 2), 6416, 0, false, 6416⟩, ⟨(some 4), 9420, 7, true, 1820⟩, ⟨(some 5), 1940, 0, true, 1820⟩, ⟨(some 7), 27164, 7, false, 6416⟩, ⟨(some 8), 38648, 1, false, 3389⟩, ⟨(some 9), 6671, 5, true, 5939⟩], 0x2400000000002226000000002280000018000048c0101202088801020008⟩,
    0⟩,
  ⟨⟨7048, 0, []⟩,
    ⟨7048, rawLanesWithFallback 7048 0 #v[0, 0, 0, ((Nat.shiftLeft 1 4259) ||| (Nat.shiftLeft 1 6445)), 0, 0, 0, ((Nat.shiftLeft 1 1265)), 0, 0, ((Nat.shiftLeft 1 4259)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1265) ||| (Nat.shiftLeft 1 6445)), 0], [⟨(some 4), 9381, 13, false, 185⟩, ⟨(some 5), 1997, 10, false, 185⟩], 0x100000000000000000000000000000000080000000400000000004000000000⟩,
    0⟩,
  ⟨⟨7049, 0, []⟩,
    ⟨7049, rawLanesWithFallback 7049 0 #v[0, ((Nat.shiftLeft 1 22973)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 38730, 12, false, 5383⟩], 0x100000⟩,
    0⟩,
  ⟨⟨7067, 0, []⟩,
    ⟨7067, rawLanesWithFallback 7067 0 #v[0, ((Nat.shiftLeft 1 11455) ||| (Nat.shiftLeft 1 34082) ||| (Nat.shiftLeft 1 35156)), (decodePositions 6 0x446d887e80f19e102140678808d3), ((Nat.shiftLeft 1 18462)), ((Nat.shiftLeft 1 18589) ||| (Nat.shiftLeft 1 28495)), 0, (decodePositions 4 0x10fd015e0429c783a35), 0, 0, (decodePositions 4 0xb696161400678808d3), ((Nat.shiftLeft 1 11373)), ((Nat.shiftLeft 1 30657) ||| (Nat.shiftLeft 1 37801)), (decodePositions 4 0x111b621fa03e7d8538f), 0, 0, ((Nat.shiftLeft 1 18595)), 0, ((Nat.shiftLeft 1 2116) ||| (Nat.shiftLeft 1 18589)), ((Nat.shiftLeft 1 11455) ||| (Nat.shiftLeft 1 16512) ||| (Nat.shiftLeft 1 34082)), 0, 0, ((Nat.shiftLeft 1 11355) ||| (Nat.shiftLeft 1 14901) ||| (Nat.shiftLeft 1 30927)), 0, (decodePositions 4 0x112a8217183c678538f)], [⟨(some 0), 6879, 0, false, 6879⟩, ⟨(some 1), 11387, 15, false, 6323⟩, ⟨(some 2), 6371, 1, true, 927⟩, ⟨(some 3), 8768, 9, false, 2143⟩, ⟨(some 4), 9443, 7, false, 2039⟩, ⟨(some 5), 2039, 0, false, 2039⟩, ⟨(some 6), 22177, 12, false, 2143⟩, ⟨(some 7), 27221, 4, true, 927⟩, ⟨(some 9), 6705, 8, false, 6323⟩], 0x888000100000001c01000000800000116800080a1000000230000400201e210000⟩,
    0⟩,
  ⟨⟨7119, 0, []⟩,
    ⟨7119, rawLanesWithFallback 7119 0 #v[0, 0, ((Nat.shiftLeft 1 23240)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23238)), 0, ((Nat.shiftLeft 1 23372)), 0, 0, ((Nat.shiftLeft 1 13168) ||| (Nat.shiftLeft 1 23240)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21919)), 0, 0, ((Nat.shiftLeft 1 11959) ||| (Nat.shiftLeft 1 23479)), 0, 0], [⟨(some 0), 6827, 14, false, 6351⟩, ⟨(some 4), 9880, 14, true, 6211⟩, ⟨(some 5), 2103, 0, false, 2103⟩, ⟨(some 6), 22213, 12, false, 1815⟩], 0x400000000080000000000000022000000010001000000000000010000000⟩,
    0⟩,
  ⟨⟨7120, 0, []⟩,
    ⟨7120, rawLanesWithFallback 7120 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39535)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 38557, 15, true, 8909⟩], 0x800000000000000000000000000000⟩,
    0⟩,
  ⟨⟨7121, 0, []⟩,
    ⟨7121, rawLanesWithFallback 7121 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19383)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20630)), 0, 0, ((Nat.shiftLeft 1 23945)), ((Nat.shiftLeft 1 20630)), 0, ((Nat.shiftLeft 1 23945)), 0], [⟨(some 2), 5924, 0, false, 5924⟩, ⟨(some 4), 9878, 14, true, 6164⟩, ⟨(some 8), 38556, 2, false, 9028⟩, ⟨(some 9), 7199, 8, true, 5967⟩], 0x1000000208000000000800000000000000000002000000000000000000000000⟩,
    0⟩,
  ⟨⟨7124, 0, []⟩,
    ⟨7124, rawLanesWithFallback 7124 0 #v[((Nat.shiftLeft 1 13157)), 0, ((Nat.shiftLeft 1 14279) ||| (Nat.shiftLeft 1 31137) ||| (Nat.shiftLeft 1 37769)), 0, 0, ((Nat.shiftLeft 1 12627) ||| (Nat.shiftLeft 1 35189)), ((Nat.shiftLeft 1 863)), ((Nat.shiftLeft 1 25956)), ((Nat.shiftLeft 1 2457)), 0, 0, ((Nat.shiftLeft 1 4531)), 0, ((Nat.shiftLeft 1 36149)), 0, 0, ((Nat.shiftLeft 1 25956)), ((Nat.shiftLeft 1 863)), 0, ((Nat.shiftLeft 1 13159) ||| (Nat.shiftLeft 1 21103)), ((Nat.shiftLeft 1 13157)), 0, ((Nat.shiftLeft 1 13399) ||| (Nat.shiftLeft 1 28464)), 0], [⟨(some 0), 6816, 14, true, 754⟩, ⟨(some 2), 5921, 0, false, 5921⟩, ⟨(some 3), 8687, 13, false, 3767⟩, ⟨(some 6), 22221, 4, true, 6040⟩, ⟨(some 9), 7181, 8, true, 927⟩], 0x1020000800240004001000000001000020000000101002000c00000120000010⟩,
    0⟩,
  ⟨⟨7136, 0, []⟩,
    ⟨7136, rawLanesWithFallback 7136 0 #v[0, (decodePositions 12 0xba44170c42e0a05a680b42213f7027ed84ec307e840dbd0054d80237), (decodePositions 5 0x66490b86816030290804d0d), (decodePositions 4 0xf79c1773c29f002eef), (decodePositions 6 0x32e1063550b19814f7027a6849a2), ((Nat.shiftLeft 1 23218)), 0, ((Nat.shiftLeft 1 23218)), 0, (decodePositions 6 0x385285d220b82816b2424c7036f4), (decodePositions 4 0x130141ef382d0c85641), ((Nat.shiftLeft 1 14068) ||| (Nat.shiftLeft 1 23170) ||| (Nat.shiftLeft 1 23572)), ((Nat.shiftLeft 1 21008)), ((Nat.shiftLeft 1 23218)), 0, 0, 0, (decodePositions 8 0xb422143e0287004fdb0931c11110183100237), ((Nat.shiftLeft 1 21468) ||| (Nat.shiftLeft 1 22017)), (decodePositions 5 0x999e110c617b2c2c65856b3), 0, (decodePositions 5 0x997e0c3ae1850429ee04ce3), 0, (decodePositions 11 0x1c2942f3a05a820a420143e028700506809e6a12250054d80237)], [⟨(some 0), 6805, 12, false, 2121⟩, ⟨(some 1), 11456, 11, false, 6814⟩, ⟨(some 2), 5939, 0, false, 5939⟩, ⟨(some 4), 9909, 6, false, 6183⟩, ⟨(some 5), 2042, 4, false, 316⟩, ⟨(some 8), 38541, 1, false, 1241⟩, ⟨(some 9), 7141, 0, false, 7141⟩], 0x49c00320000c09801170000000002020004c810210000400002022440c88b13000⟩,
    0⟩,
  ⟨⟨7141, 0, []⟩,
    ⟨7141, rawLanesWithFallback 7141 0 #v[0, ((Nat.shiftLeft 1 8147) ||| (Nat.shiftLeft 1 35667)), ((Nat.shiftLeft 1 2939)), ((Nat.shiftLeft 1 9512)), ((Nat.shiftLeft 1 8147) ||| (Nat.shiftLeft 1 23196)), (decodePositions 18 0x4caf898b312790243a44695063290bc46170982e0b85b5d0ae7412ac0214702cfb057740ae9c0fcf80cbb), (decodePositions 5 0x8b70116a607f4c0d6600723), (decodePositions 27 0x270f84d618998b1327c25d8c4281882720fe661cc6036b906d6b0be46176682e1c05bf10b72815ce8238102c22058160aea8113001fd503f3e0359405ea0035b), 0, ((Nat.shiftLeft 1 6860) ||| (Nat.shiftLeft 1 37119)), ((Nat.shiftLeft 1 19405)), ((Nat.shiftLeft 1 33409) ||| (Nat.shiftLeft 1 38325)), ((Nat.shiftLeft 1 8147) ||| (Nat.shiftLeft 1 23196) ||| (Nat.shiftLeft 1 23643)), (decodePositions 26 0x4d5f0998b12d0e256a043ea07c170e6301b5ac3499860560bada173002dfc05bf10acc413f30244302bfb046a0084280d9f8149901a7802f1804b180921), 0, ((Nat.shiftLeft 1 23643)), (decodePositions 33 0x9c3e1386026f604c3989418116a42211843ea0869f0d9f41812c2f9185d9a0b980171682d4805a6f0a71a12f34209e82c0b057740ab8813ad8235003f500332c065d80bfa017ce02f7001ad80343), ((Nat.shiftLeft 1 6170) ||| (Nat.shiftLeft 1 8147)), ((Nat.shiftLeft 1 11277) ||| (Nat.shiftLeft 1 35667) ||| (Nat.shiftLeft 1 35696)), 0, (decodePositions 12 0x12f0e24f2048ab090e90f9821d9d82f5f85d6d0b82e16c6c2817841d7), (decodePositions 5 0x5b6f0b5380b0340d6600723), (decodePositions 20 0x13a46270f84d2d0996512ec61c08c36a0869330ca4a1701823fb042eb0428007ea00cfd8154502a360515409a300963), (decodePositions 5 0x90ff078f406b300d5c00723)], [⟨(some 0), 6800, 6, true, 2039⟩, ⟨(some 1), 11461, 11, false, 6797⟩, ⟨(some 2), 5946, 5, true, 791⟩, ⟨(some 3), 8697, 7, false, 3407⟩, ⟨(some 6), 22237, 12, true, 1427⟩, ⟨(some 8), 38537, 1, false, 1245⟩, ⟨(some 9), 7136, 0, false, 7136⟩], 0x9818032060000480a60e0080030300402804002000c0c21b0b0040102000a000⟩,
    0⟩,
  ⟨⟨7147, 0, []⟩,
    ⟨7147, rawLanesWithFallback 7147 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22491)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 27287, 12, false, 7007⟩], 0x400000000000000000000000000000⟩,
    0⟩,
  ⟨⟨7160, 0, []⟩,
    ⟨7160, rawLanesWithFallback 7160 0 #v[((Nat.shiftLeft 1 17128) ||| (Nat.shiftLeft 1 22757)), 0, 0, ((Nat.shiftLeft 1 31973)), 0, 0, 0, ((Nat.shiftLeft 1 17128)), ((Nat.shiftLeft 1 21610) ||| (Nat.shiftLeft 1 31258) ||| (Nat.shiftLeft 1 31973)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17128) ||| (Nat.shiftLeft 1 31258)), 0, ((Nat.shiftLeft 1 22757) ||| (Nat.shiftLeft 1 34234)), 0, ((Nat.shiftLeft 1 36116)), ((Nat.shiftLeft 1 17128)), ((Nat.shiftLeft 1 31258)), 0, 0, ((Nat.shiftLeft 1 8776))], [⟨(some 0), 6781, 0, false, 6781⟩, ⟨(some 1), 11480, 11, false, 7174⟩, ⟨(some 2), 5987, 1, true, 5967⟩, ⟨(some 3), 8648, 13, false, 157⟩], 0x8000000020100400000a0000480000000000000006010000000000080000000a⟩,
    0⟩,
  ⟨⟨7163, 0, []⟩,
    ⟨7163, rawLanesWithFallback 7163 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32091)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 7087, 8, true, 5254⟩], 0x80000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨7167, 0, []⟩,
    ⟨7167, rawLanesWithFallback 7167 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 23362)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 7096, 11, true, 5800⟩], 0x40000000000000⟩,
    0⟩,
  ⟨⟨7169, 0, []⟩,
    ⟨7169, rawLanesWithFallback 7169 0 #v[(decodePositions 16 0x12b9e2086837618666b0c16617b002d8605b0a0b552168082a89852e10a06603ec806b900b63), (decodePositions 32 0x13886262a84b9f88f561112c220d83f90075ae0e9f81b74c362986be70d63616f902dc285a770b294163fc2a028524b0921e1201423b10470b07bca0f26c1a6c0344b066520b60c0a1a80fb9), 0, (decodePositions 16 0x1339a24b6c44b286b150c10617c942f8385b220b614169cc2bb2854e80a066117c41b870340d), (decodePositions 5 0x5b6e0b19a1574c279983329), (decodePositions 9 0x952712a0621e0041c086b930d5fa1abac2d9100b3b), (decodePositions 5 0x5cbf0b840150142402820f8), (decodePositions 14 0x4ae7883810d5d61a414333585c2c0b7a616aa42d1d051c50a06611bac1c3580b63), (decodePositions 10 0x4d49092551129e20c843fea07c6e0ebc217b502bc982583), ((Nat.shiftLeft 1 22444) ||| (Nat.shiftLeft 1 25448) ||| (Nat.shiftLeft 1 26891)), 0, (decodePositions 4 0x138862565c2f740337f), ((Nat.shiftLeft 1 21971) ||| (Nat.shiftLeft 1 34402)), (decodePositions 12 0x12a061afcc35c986afd0d5d618ce82d9105a920b404121c422f880fb2), (decodePositions 14 0x44b287b110d902188202f8185d6f0b69216c282d130487108ef60ddb006b900cdd), ((Nat.shiftLeft 1 13528) ||| (Nat.shiftLeft 1 21509)), (decodePositions 11 0x203103d5306c810ccc416c382d0c058ca0aa9a100c819600329d), (decodePositions 7 0x1d8a42a02852a20900a0e9d41682820f8), (decodePositions 5 0x95970a80a0cdfc16bb80cd1), 0, (decodePositions 10 0x492a873940e4ec1ae283484066620b63a168b02c6502e2f), (decodePositions 23 0x2710c4ac38895c10ea21af6c358d866c80c40e17f0c2fa185cd80b70a16da82c7f854050900a0e9f81a6c034d606652090a8062500087), (decodePositions 6 0x4d658894f106421ff503af08620c), ((Nat.shiftLeft 1 22783) ||| (Nat.shiftLeft 1 26216))], [⟨(some 0), 6774, 5, true, 299⟩, ⟨(some 1), 11489, 11, false, 7169⟩, ⟨(some 2), 5996, 0, false, 5996⟩, ⟨(some 3), 8657, 13, false, 165⟩, ⟨(some 4), 9932, 1, false, 8204⟩, ⟨(some 5), 2116, 4, false, 448⟩, ⟨(some 6), 22283, 4, true, 6405⟩, ⟨(some 8), 38610, 2, false, 9294⟩, ⟨(some 9), 7094, 8, true, 5854⟩], 0x5080b652060010420f206c0181b0100810000010602c0d10b01038c0c0031b606⟩,
    0⟩,
  ⟨⟨7173, 0, []⟩,
    ⟨7173, rawLanesWithFallback 7173 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32525)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 9928, 7, false, 6989⟩], 0x10000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨7174, 0, []⟩,
    ⟨7174, rawLanesWithFallback 7174 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13978) ||| (Nat.shiftLeft 1 19013)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13374)), 0, ((Nat.shiftLeft 1 33977)), 0, 0, 0, ((Nat.shiftLeft 1 13374)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 6773, 0, false, 6773⟩, ⟨(some 1), 11494, 11, false, 7160⟩, ⟨(some 2), 5991, 1, true, 5939⟩, ⟨(some 8), 38599, 6, false, 7772⟩], 0x10000000000004000400000000000000000300000000000000⟩,
    0⟩,
  ⟨⟨7384, 0, []⟩,
    ⟨7384, rawLanesWithFallback 7384 0 #v[0, 0, 0, ((Nat.shiftLeft 1 22539)), 0, ((Nat.shiftLeft 1 36421)), 0, ((Nat.shiftLeft 1 19581)), 0, 0, 0, ((Nat.shiftLeft 1 20432)), ((Nat.shiftLeft 1 30814) ||| (Nat.shiftLeft 1 33801)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33801)), 0, ((Nat.shiftLeft 1 25316)), 0, 0, 0], [⟨(some 2), 7267, 7, false, 1268⟩, ⟨(some 3), 7736, 6, false, 1175⟩, ⟨(some 4), 7869, 6, false, 6095⟩, ⟨(some 8), 37815, 1, true, 2699⟩, ⟨(some 9), 5938, 5, false, 1281⟩], 0x80008000000000000000200800000000000400000800002000000000⟩,
    0⟩,
  ⟨⟨7389, 0, []⟩,
    ⟨7389, rawLanesWithFallback 7389 0 #v[0, (decodePositions 5 0x9d03103321e3a82b0003f8b), (decodePositions 11 0x2740c40cc86eda0c0b6160bc295a846f308da61088c1f67027ab), 0, (decodePositions 5 0x8f3b0a560106541fc583445), 0, 0, 0, 0, (decodePositions 5 0x81990b05e15f282afd81557), ((Nat.shiftLeft 1 25587)), (decodePositions 8 0x108ae1e3a8390e870c20832a07bf40af081557), (decodePositions 6 0x479d863990abf61088c1fc301fd5), 0, 0, (decodePositions 9 0x84fe0b25e160bc295a845560667a09eac0f7e815e1), 0, ((Nat.shiftLeft 1 33177)), (decodePositions 8 0xaf9414c60295284d4507f0c0f9d40fea809ff), 0, 0, (decodePositions 6 0x4e8186eda0c732131dc20d203e92), 0, (decodePositions 8 0x13736213f83eb28582f0af9414ad41e588103c)], [⟨(some 0), 9553, 8, false, 321⟩, ⟨(some 1), 12308, 0, false, 12308⟩, ⟨(some 2), 7259, 7, false, 1245⟩, ⟨(some 3), 7740, 6, false, 815⟩, ⟨(some 4), 7864, 6, false, 6211⟩, ⟨(some 7), 28244, 11, false, 7628⟩, ⟨(some 8), 37803, 15, false, 2816⟩, ⟨(some 9), 5946, 5, true, 791⟩], 0xc4c0010c000001c100200020c0000040e40c400070000000000060200185303000⟩,
    0⟩,
  ⟨⟨7397, 0, []⟩,
    ⟨7397, rawLanesWithFallback 7397 0 #v[(decodePositions 11 0x26f2049b28838d0c71e16eb02dc8059fe0ae5014190212e041c8), (decodePositions 6 0x437b861740c28617f382dd1839cc), 0, ((Nat.shiftLeft 1 24893) ||| (Nat.shiftLeft 1 25475)), ((Nat.shiftLeft 1 24526) ||| (Nat.shiftLeft 1 40308)), 0, ((Nat.shiftLeft 1 23459) ||| (Nat.shiftLeft 1 40300)), ((Nat.shiftLeft 1 22336)), ((Nat.shiftLeft 1 22336) ||| (Nat.shiftLeft 1 22781)), 0, ((Nat.shiftLeft 1 22781)), ((Nat.shiftLeft 1 22576) ||| (Nat.shiftLeft 1 40300)), ((Nat.shiftLeft 1 24526)), ((Nat.shiftLeft 1 22336) ||| (Nat.shiftLeft 1 22781)), (decodePositions 5 0x866c0f88215d0029a404498), ((Nat.shiftLeft 1 14796)), (decodePositions 7 0x26f2049388841b0f8821afe03056851bd), (decodePositions 5 0x5ba90b7460e7301a8a00b2b), ((Nat.shiftLeft 1 23459) ||| (Nat.shiftLeft 1 24742) ||| (Nat.shiftLeft 1 40300)), ((Nat.shiftLeft 1 16840) ||| (Nat.shiftLeft 1 20925) ||| (Nat.shiftLeft 1 27640)), ((Nat.shiftLeft 1 22336) ||| (Nat.shiftLeft 1 35527)), (decodePositions 5 0x61740b7460e7301a8a028e8), 0, (decodePositions 4 0xb746151dc1ce203514)], [⟨(some 0), 9550, 5, false, 2721⟩, ⟨(some 1), 12329, 0, false, 12329⟩, ⟨(some 2), 7301, 13, false, 3094⟩, ⟨(some 3), 7682, 6, true, 343⟩, ⟨(some 4), 7898, 10, true, 7729⟩, ⟨(some 5), 3077, 4, false, 471⟩, ⟨(some 6), 20363, 2, false, 2121⟩, ⟨(some 7), 28283, 11, false, 7911⟩, ⟨(some 8), 37894, 12, false, 7882⟩, ⟨(some 9), 5897, 0, false, 5897⟩], 0x34000050904409001410e080068c0100440020000100208200030003000015656⟩,
    0⟩,
  ⟨⟨7399, 0, []⟩,
    ⟨7399, rawLanesWithFallback 7399 0 #v[0, ((Nat.shiftLeft 1 13623) ||| (Nat.shiftLeft 1 15060) ||| (Nat.shiftLeft 1 32195)), 0, (decodePositions 17 0x9c88135d82567c42638786b0e7be163342967850030937410d1821430262f02c9e056c4041b80777), 0, 0, (decodePositions 4 0xacb810d101d6a03537), 0, (decodePositions 7 0x2716c3f3f878e70cfb016c3c2c6684e98), 0, (decodePositions 14 0x4260080c80fd6e1dcb0380a06e1c0cfb01629c2b310564b0abe0126e821ac021a8), ((Nat.shiftLeft 1 32199) ||| (Nat.shiftLeft 1 32271) ||| (Nat.shiftLeft 1 40023)), ((Nat.shiftLeft 1 32195)), (decodePositions 6 0x4e4409c4f0b1aa15a602a8685338), 0, (decodePositions 8 0x138ae2151c3f0787dc70e0e61562c074280be0), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15060) ||| (Nat.shiftLeft 1 40023))], [⟨(some 0), 9544, 1, true, 7408⟩, ⟨(some 1), 12321, 3, true, 7408⟩, ⟨(some 8), 37888, 2, false, 28048⟩, ⟨(some 9), 5889, 0, false, 5889⟩], 0xc000000000000000000000c003030040088180040600001800000c0c00003000⟩,
    0⟩,
  ⟨⟨7408, 0, []⟩,
    ⟨7408, rawLanesWithFallback 7408 0 #v[0, (decodePositions 5 0x9c4e09c5e0e79c1a9c83089), 0, 0, ((Nat.shiftLeft 1 22710)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xfc300e79c10d480a9d), 0, (decodePositions 8 0x10982165682c6a052c1089920eb681844809e9), (decodePositions 10 0x48e388a290fc301400827f7044c3073ce0c0880ea881387), 0, 0, (decodePositions 5 0x90290fc301561826e50442c), 0, ((Nat.shiftLeft 1 22694))], [⟨(some 0), 9535, 0, false, 9535⟩, ⟨(some 1), 12316, 0, false, 12316⟩, ⟨(some 8), 37879, 6, false, 7412⟩, ⟨(some 9), 5884, 5, false, 1449⟩], 0x80010100000181b0300040c00000000000000000000000000040000000103000⟩,
    0⟩
]

theorem mdmlmForCoverRows9_18_checked : mdmlmForCoverRows9_18.all (fun row => row.check mdmlmPhaseLayer8ForCover) = true := by
  decide +kernel

theorem mdmlmForCoverRows9_18_sound : ∀ c, (savedRawMixedLayer mdmlmForCoverRows9_18 c).Sound 9 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer8ForCover_sound mdmlmForCoverRows9_18_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
