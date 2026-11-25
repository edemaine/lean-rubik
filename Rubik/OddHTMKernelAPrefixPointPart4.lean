module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for positions in the A coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixPointWords32 : List CosetSolutionWord := [
  ⟨(6607, 27044, 1), 17, 0x22220431204719ea8a1c8⟩,
  ⟨(6607, 27044, 3), 17, 0x82c2b22c2a619ea8a181⟩,
  ⟨(6607, 27044, 4), 17, 0x82c2681887619ea8a181⟩,
  ⟨(6607, 27044, 9), 17, 0x6982b6ac8a8adc762621⟩,
  ⟨(6607, 27044, 10), 16, 0x342330da540d0482489⟩,
  ⟨(6607, 28224, 0), 17, 0x68244b134692a1443a5aa⟩,
  ⟨(6607, 28224, 3), 16, 0x34122589a3494c13a607⟩,
  ⟨(6607, 37398, 0), 17, 0xa2c067585a858161401a6⟩,
  ⟨(6607, 37398, 3), 16, 0x820aa6945012462304e5⟩,
  ⟨(6607, 37398, 8), 16, 0x5154d01da680961401a6⟩,
  ⟨(6616, 8191, 0), 17, 0x721c305c0c0410e259c06⟩,
  ⟨(6616, 8191, 3), 17, 0x86ac09040ab1a5a60a9a7⟩,
  ⟨(6616, 8191, 8), 16, 0x435604820558d014c144⟩,
  ⟨(6616, 9336, 3), 17, 0x1048ced182004140748545⟩,
  ⟨(6616, 9919, 11), 17, 0xa08d0238d0d48d045850d⟩,
  ⟨(6616, 28225, 0), 17, 0x68244b134692ae0821daa⟩
]

private theorem aPrefixPointWords32_checked : aPrefixPointWords32.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords33 : List CosetSolutionWord := [
  ⟨(6616, 32262, 0), 17, 0xd595a51414230c47590e3⟩,
  ⟨(6616, 32262, 1), 17, 0x81a0622c276bd6e3b131⟩,
  ⟨(6616, 32262, 2), 16, 0x51142388eb688c14820b⟩,
  ⟨(6616, 32262, 3), 17, 0x6988609887838cf5450c⟩,
  ⟨(6616, 32262, 4), 17, 0x6988b82c2a838cf5450c⟩,
  ⟨(6616, 32262, 5), 17, 0xd40e05140e040c4818a02⟩,
  ⟨(6616, 32262, 6), 17, 0x1048da51354048c49189a2⟩,
  ⟨(6616, 32262, 7), 16, 0x390e25094680961401a6⟩,
  ⟨(6616, 32262, 9), 17, 0x82c86698276bd6e3b131⟩,
  ⟨(6616, 32262, 10), 17, 0x6adab2182a838cf5450c⟩,
  ⟨(6616, 32262, 11), 17, 0x6ada682c2a838cf5450c⟩,
  ⟨(6616, 32263, 0), 17, 0x3589614010d11609219a6⟩,
  ⟨(6616, 32263, 2), 17, 0xb6856469561801424350d⟩,
  ⟨(6616, 32263, 3), 17, 0x16a4a78144d1206258545⟩,
  ⟨(6616, 32263, 7), 17, 0x6804c4814c1680e24c130⟩,
  ⟨(6737, 27133, 3), 17, 0x60288d5ba0a11d43389c6⟩
]

private theorem aPrefixPointWords33_checked : aPrefixPointWords33.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords34 : List CosetSolutionWord := [
  ⟨(6737, 27133, 10), 17, 0xf034511aa0502086699ab⟩,
  ⟨(6948, 9609, 0), 17, 0x334268342908cc380120⟩,
  ⟨(6948, 9609, 1), 17, 0x61406b1c1608350d328b0⟩,
  ⟨(6948, 9609, 2), 17, 0x6141004c04b2b60219db0⟩,
  ⟨(6948, 9609, 3), 17, 0x6141004c04b2c0f00154d⟩,
  ⟨(6948, 9609, 4), 17, 0x6141004c04b1b4ed00d50⟩,
  ⟨(6948, 9609, 6), 17, 0x3120b2060908d6368100⟩,
  ⟨(6948, 9609, 7), 16, 0x30a0802602581b02360a⟩,
  ⟨(6948, 9609, 8), 17, 0x6141004c04b2b4ed01550⟩,
  ⟨(6948, 9609, 9), 17, 0x312068342808d6368100⟩,
  ⟨(6948, 9609, 10), 17, 0x440ce43c00b1a02823570⟩,
  ⟨(6948, 9609, 11), 17, 0x41602300ca0c090410c2⟩,
  ⟨(6959, 33892, 0), 17, 0x4b481511a903c0d14409⟩,
  ⟨(6959, 33892, 1), 17, 0xb134eb2a20330ce253542⟩,
  ⟨(6959, 33892, 10), 17, 0x72ae05404ad3406b6ac86⟩,
  ⟨(6988, 39651, 0), 17, 0x24b481511a903c0d14409⟩
]

private theorem aPrefixPointWords34_checked : aPrefixPointWords34.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords35 : List CosetSolutionWord := [
  ⟨(6988, 39651, 1), 16, 0xa125481100a20708cc0⟩,
  ⟨(6988, 39651, 2), 17, 0x902c81491625c0a82b60a⟩,
  ⟨(6988, 39651, 3), 17, 0x243481505ab1c46d2bc68⟩,
  ⟨(6988, 39651, 4), 17, 0x1314e43b449298262412d⟩,
  ⟨(6988, 39651, 6), 17, 0xb039e7790e3494314a082⟩,
  ⟨(6988, 39651, 8), 17, 0x24920d3b4890381013008⟩,
  ⟨(6988, 39651, 10), 17, 0x24060d3b426795e188de8⟩,
  ⟨(6988, 39651, 11), 17, 0x243481512080381013008⟩,
  ⟨(6993, 8890, 2), 17, 0x1050ccd4282b2b564305a6⟩,
  ⟨(6993, 8890, 3), 17, 0x71c06729c06028ad021a6⟩,
  ⟨(6993, 8890, 6), 17, 0x2312068342808d6368100⟩,
  ⟨(6993, 8890, 7), 17, 0x71c06729c06028ad0248b⟩,
  ⟨(6993, 8890, 8), 17, 0x241602300ca0c090410c2⟩,
  ⟨(6993, 8890, 9), 17, 0x23120b2060908d6368100⟩,
  ⟨(6993, 8890, 11), 17, 0x1050ccd4282b2b4d0585a6⟩,
  ⟨(7396, 16437, 8), 16, 0x8d4d0446d2bca909e0d⟩
]

private theorem aPrefixPointWords35_checked : aPrefixPointWords35.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords36 : List CosetSolutionWord := [
  ⟨(7401, 21, 3), 16, 0x5c06a200e58208a3b470⟩,
  ⟨(7401, 21, 5), 17, 0x22188d4408a8ade18a628⟩,
  ⟨(7401, 21, 9), 17, 0x222da14c08a8ade18a628⟩,
  ⟨(7404, 9553, 0), 17, 0x64c04b09ca80409012845⟩,
  ⟨(7404, 9553, 1), 17, 0x1341105092d4950581943⟩,
  ⟨(7404, 9553, 3), 17, 0x382a0553520481ab12410⟩,
  ⟨(7404, 9553, 5), 17, 0x569da353520481ab12410⟩,
  ⟨(7404, 9553, 7), 17, 0xb141244408b1a4a15b609⟩,
  ⟨(7404, 9553, 9), 17, 0x6854270202609306860a⟩,
  ⟨(7404, 9553, 11), 17, 0x33890d589228160709530⟩,
  ⟨(7404, 19302, 3), 17, 0x7811a3500c169d21584b0⟩,
  ⟨(7404, 19302, 5), 17, 0xb2206722da55888a6a8cd⟩,
  ⟨(7404, 19302, 8), 17, 0xa834cd12c4d5a08881563⟩,
  ⟨(7404, 19302, 11), 15, 0x208b2a88868d0022a0b⟩,
  ⟨(8056, 7554, 4), 17, 0x25b60909d8a811876a831⟩,
  ⟨(8056, 7554, 5), 17, 0x25b60903430501413c067⟩
]

private theorem aPrefixPointWords36_checked : aPrefixPointWords36.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords37 : List CosetSolutionWord := [
  ⟨(8056, 7554, 6), 17, 0x25b6091343038ce13c0a7⟩,
  ⟨(8056, 7554, 9), 17, 0x23048809d8a811876a831⟩,
  ⟨(8056, 8137, 0), 17, 0x5380e13140d0410153521⟩,
  ⟨(8056, 8137, 3), 17, 0x5380e13140d041643c0c1⟩,
  ⟨(8056, 8137, 4), 17, 0x5380e13140d040d038561⟩,
  ⟨(8056, 8137, 7), 17, 0xd1406d31601490e16aca6⟩,
  ⟨(8056, 8137, 9), 17, 0x5380e13140d0412d51101⟩,
  ⟨(8056, 8137, 10), 17, 0x218061a8a80348d4920b⟩,
  ⟨(8056, 8137, 11), 17, 0x91a1a621c6b0248b82201⟩,
  ⟨(8056, 14461, 0), 17, 0xe4b0e13b96c12206540c1⟩,
  ⟨(8056, 14461, 1), 17, 0xe4b0e13b96c1194d48561⟩,
  ⟨(8056, 14461, 2), 17, 0x6825a6229102c0091b40b⟩,
  ⟨(8056, 14461, 3), 17, 0xe4b0e13b96c11d6440561⟩,
  ⟨(8056, 14461, 4), 17, 0x9040e46c14330d0d4c0c1⟩,
  ⟨(8056, 14461, 6), 17, 0xd588e26852d010d00ac29⟩,
  ⟨(8056, 14461, 11), 17, 0xe4b0e13b96c1194d440c1⟩
]

private theorem aPrefixPointWords37_checked : aPrefixPointWords37.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords38 : List CosetSolutionWord := [
  ⟨(8056, 26585, 2), 17, 0x2485c6226215b0ec540ef⟩,
  ⟨(8056, 26585, 4), 16, 0x6ac060b40d5c02608d0d⟩,
  ⟨(8075, 2340, 4), 17, 0x6140e158d0a1a1a0804ed⟩,
  ⟨(8075, 7251, 5), 17, 0x904141415672ada28054d⟩,
  ⟨(8075, 25476, 0), 17, 0x70b4ad385aa29a0d34141⟩,
  ⟨(8075, 25476, 1), 17, 0x60200a6a068184cb221a8⟩,
  ⟨(8075, 25476, 2), 17, 0x2484ce23d4e338ed5394f⟩,
  ⟨(8075, 25476, 3), 17, 0xa0c0b0506072ae0d5b544⟩,
  ⟨(8075, 25476, 4), 16, 0x300d050cc340c2a6a5a8⟩,
  ⟨(8075, 25476, 5), 17, 0x60200a6a0681a9a721829⟩,
  ⟨(8075, 25476, 6), 17, 0x601a0a19868184cb221a8⟩,
  ⟨(8075, 25476, 7), 17, 0xd511a71c066298882c028⟩,
  ⟨(8075, 25476, 11), 17, 0x70b4ad385aa2ac815b4e1⟩,
  ⟨(8075, 28323, 0), 17, 0xa0b46d505a71a60d4c0e1⟩,
  ⟨(8075, 28323, 1), 17, 0x3052c244ec4b14d3b0f1⟩,
  ⟨(8075, 28323, 2), 17, 0x8121aa2a0a62aa0a0a08b⟩
]

private theorem aPrefixPointWords38_checked : aPrefixPointWords38.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords39 : List CosetSolutionWord := [
  ⟨(8075, 28323, 3), 17, 0x70c0703860a1a20d434e4⟩,
  ⟨(8075, 28323, 4), 17, 0x81184a818a6284cb099a6⟩,
  ⟨(8075, 28323, 5), 17, 0x81184a818a6184876ada6⟩,
  ⟨(8075, 28323, 8), 17, 0xa0b46d505a71a08143541⟩,
  ⟨(8075, 28323, 9), 17, 0x81184a818a62aa0a0a08b⟩,
  ⟨(8075, 28323, 10), 17, 0xd391aa2c0a91a48b1c02b⟩,
  ⟨(8147, 30420, 0), 17, 0x5c08139208038101300b⟩,
  ⟨(8147, 30420, 2), 17, 0x3060d5402b715c160dc6⟩,
  ⟨(8147, 30420, 3), 17, 0x34081386061b0702b866⟩,
  ⟨(8147, 30420, 5), 17, 0x33bcc3434b1540105016d⟩,
  ⟨(8147, 30420, 7), 17, 0x2acc230d6d22daa20123⟩,
  ⟨(8147, 30420, 8), 17, 0x34081391a903c0d14406⟩,
  ⟨(8147, 30420, 10), 17, 0x148da15160b0a6080c049⟩,
  ⟨(8151, 7804, 5), 17, 0x102c0071c0481a84d1ac29⟩,
  ⟨(8159, 29848, 5), 17, 0x22348b0acf0621817ade8⟩,
  ⟨(8399, 4515, 0), 17, 0x1505244c0c15340904046⟩
]

private theorem aPrefixPointWords39_checked : aPrefixPointWords39.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart4 : List CosetSolutionWord :=
  aPrefixPointWords32 ++
  aPrefixPointWords33 ++
  aPrefixPointWords34 ++
  aPrefixPointWords35 ++
  aPrefixPointWords36 ++
  aPrefixPointWords37 ++
  aPrefixPointWords38 ++
  aPrefixPointWords39

theorem aPrefixPointWordsPart4_checked : aPrefixPointWordsPart4.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart4,
    aPrefixPointWords32_checked,
    aPrefixPointWords33_checked,
    aPrefixPointWords34_checked,
    aPrefixPointWords35_checked,
    aPrefixPointWords36_checked,
    aPrefixPointWords37_checked,
    aPrefixPointWords38_checked,
    aPrefixPointWords39_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
