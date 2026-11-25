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

def aPrefixPointWords96 : List CosetSolutionWord := [
  ⟨(18479, 5161, 6), 17, 0x2440a801c6602c89684f0⟩,
  ⟨(19228, 5160, 9), 17, 0x440a801c6602c89684f0⟩,
  ⟨(19233, 5161, 0), 17, 0x25c04619c081a20b0b4e4⟩,
  ⟨(19233, 10823, 1), 17, 0xf1346a681a453c8a1c147⟩,
  ⟨(19233, 10823, 5), 17, 0x110c54023c0f540e338e04⟩,
  ⟨(19233, 10823, 6), 17, 0x78060082447240a719da8⟩,
  ⟨(19233, 10823, 7), 16, 0x8054369d23385a0828a6⟩,
  ⟨(19233, 10823, 10), 17, 0xf1346a681a453c8a1a8ed⟩,
  ⟨(19233, 15249, 3), 17, 0xf5086c50da22288e24544⟩,
  ⟨(19233, 26468, 0), 17, 0xa0a8e250600800c433564⟩,
  ⟨(19236, 20541, 1), 17, 0x880d63434ab2b4280aa08⟩,
  ⟨(19236, 20541, 4), 17, 0x43113069c882b4871a0a8⟩,
  ⟨(19236, 27957, 0), 17, 0x9819a76a0901c1406a087⟩,
  ⟨(19236, 28360, 1), 17, 0x26a1c2611c062201590ed⟩,
  ⟨(19236, 28360, 3), 16, 0x4c16224160504a7680c1⟩,
  ⟨(19236, 28360, 4), 17, 0x26a848034460402681c8a⟩
]

private theorem aPrefixPointWords96_checked : aPrefixPointWords96.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords97 : List CosetSolutionWord := [
  ⟨(19236, 28360, 5), 17, 0x26a8ab1c0a91b4866a12d⟩,
  ⟨(19236, 28360, 7), 17, 0x26a848034460402682827⟩,
  ⟨(19236, 28360, 8), 17, 0x4884c4445243a430091c3⟩,
  ⟨(19247, 24216, 5), 17, 0x21a0143487619c162188⟩,
  ⟨(19247, 24216, 7), 17, 0x49229629eb62c888054d⟩,
  ⟨(19508, 4515, 1), 17, 0xc1400e2aa02199a90a207⟩,
  ⟨(19508, 4521, 3), 17, 0x86ac09040ab19d70490f0⟩,
  ⟨(19508, 4521, 6), 17, 0x82ada26ac6611c244410a⟩,
  ⟨(19508, 4521, 7), 17, 0x82ada26ac661196d8208b⟩,
  ⟨(19508, 15095, 0), 17, 0x68244b134692982881c8a⟩,
  ⟨(19508, 19635, 3), 17, 0xe315c0681a3430ee51150⟩,
  ⟨(19508, 22692, 2), 17, 0xb6a9a06920d4c14d1a46a⟩,
  ⟨(19508, 22692, 4), 17, 0x33a8461c00911824821a6⟩,
  ⟨(19508, 22692, 6), 17, 0x7189a5800cd0220b1b567⟩,
  ⟨(19508, 22692, 7), 17, 0x681e008120d434f01a06a⟩,
  ⟨(19508, 22692, 8), 17, 0x80400343502589a2681a5⟩
]

private theorem aPrefixPointWords97_checked : aPrefixPointWords97.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords98 : List CosetSolutionWord := [
  ⟨(19508, 22692, 10), 17, 0x38006e2414e5848669c2c⟩,
  ⟨(19508, 25468, 0), 17, 0xb1340908ce02a5ab0c0d0⟩,
  ⟨(19508, 25468, 1), 17, 0xd504c122c4a0b4b03b487⟩,
  ⟨(19508, 25468, 3), 17, 0x9025a881110388c412608⟩,
  ⟨(19508, 25468, 6), 17, 0xd505012240d390e369e07⟩,
  ⟨(19508, 26188, 1), 17, 0x96a9a2828e4334f00180a⟩,
  ⟨(19508, 26188, 2), 17, 0xd391012240a0c06d5402a⟩,
  ⟨(19508, 26188, 3), 17, 0x6adab22e0708cc250105⟩,
  ⟨(19508, 26188, 4), 17, 0xd391012240a0c06d3b487⟩,
  ⟨(19508, 26188, 5), 16, 0x4b54d1402a4354d298a7⟩,
  ⟨(19508, 26188, 6), 16, 0x440f0134274c0f02aca7⟩,
  ⟨(19508, 26188, 7), 17, 0x1051121220070b4703b42a⟩,
  ⟨(19508, 26188, 8), 17, 0x61a41058cd02c00469124⟩,
  ⟨(19508, 26188, 9), 17, 0x1051121220070b47054087⟩,
  ⟨(19508, 26188, 10), 17, 0x82c866ae0a2096339520⟩,
  ⟨(19508, 26188, 11), 17, 0x81a06219a72096339520⟩
]

private theorem aPrefixPointWords98_checked : aPrefixPointWords98.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords99 : List CosetSolutionWord := [
  ⟨(19581, 14429, 1), 17, 0xe0404c19da5024860ac2b⟩,
  ⟨(19581, 14429, 3), 17, 0xb01c9033da711d43509eb⟩,
  ⟨(19746, 20641, 0), 17, 0x24b481391a61444d03c48⟩,
  ⟨(19746, 20641, 3), 17, 0x243481505ab1c46d2bc69⟩,
  ⟨(19746, 20641, 8), 17, 0x24b481386092b8b01b0a8⟩,
  ⟨(19746, 20641, 10), 17, 0x24920d5348b781e4889e8⟩,
  ⟨(19746, 20641, 11), 17, 0x24060d5408b1444d03c48⟩,
  ⟨(20040, 8801, 1), 17, 0x6819a13854361dcb89227⟩,
  ⟨(20040, 8801, 4), 17, 0xb13561429ab80d003c0a2⟩,
  ⟨(20040, 8801, 6), 17, 0xd38d703a4262c16d5c08b⟩,
  ⟨(20040, 8801, 8), 17, 0x2305a6834898396e0c511⟩,
  ⟨(20040, 8801, 11), 17, 0x2591ab83428838ce24531⟩,
  ⟨(20040, 31289, 1), 16, 0x48d2d310e1309603b4a2⟩,
  ⟨(20090, 30412, 2), 17, 0x54914538565021aa69130⟩,
  ⟨(20090, 30412, 9), 17, 0x17020260ce31220b0988d⟩,
  ⟨(20090, 33897, 1), 17, 0xa0b4d03b4c35346e3410c⟩
]

private theorem aPrefixPointWords99_checked : aPrefixPointWords99.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords100 : List CosetSolutionWord := [
  ⟨(20092, 30045, 1), 17, 0xc035007808f23a043c4c4⟩,
  ⟨(20092, 38493, 1), 17, 0x1441633ac672c140690c4⟩,
  ⟨(20092, 38493, 8), 17, 0xe14067802043b8871a4c4⟩,
  ⟨(20092, 38493, 9), 17, 0xd2a40a8096d805648046b⟩,
  ⟨(20097, 3712, 1), 17, 0x33b4a619c082b60b6a890⟩,
  ⟨(20097, 14489, 1), 17, 0xa8052680525415a61a0b0⟩,
  ⟨(20097, 14489, 4), 17, 0xd0a081535034c0a81ac6b⟩,
  ⟨(20097, 14489, 11), 17, 0x8501445892d4408709c6b⟩,
  ⟨(20106, 2879, 6), 17, 0xd01a0a1a0aa1345053609⟩,
  ⟨(20106, 7812, 2), 17, 0x5590e250523119a78116d⟩,
  ⟨(20106, 7812, 11), 17, 0x5590e25052312c27234cd⟩,
  ⟨(20111, 22728, 2), 17, 0x669525340691c02609e06⟩,
  ⟨(20111, 22728, 7), 17, 0xb186045b4e4815ab02067⟩,
  ⟨(20111, 22728, 10), 17, 0x253202611c064130229a1⟩,
  ⟨(20111, 25441, 3), 17, 0x60a404820a7684e568904⟩,
  ⟨(20111, 25441, 5), 17, 0xa0b44d5205021c1038901⟩
]

private theorem aPrefixPointWords100_checked : aPrefixPointWords100.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords101 : List CosetSolutionWord := [
  ⟨(20111, 25441, 6), 17, 0x81c490404b0342b6a88a⟩,
  ⟨(20111, 25441, 7), 17, 0x81ca61b4a81c08b8196d⟩,
  ⟨(20111, 25441, 8), 17, 0xd1ada040206120296ae04⟩,
  ⟨(20111, 25441, 9), 17, 0x81de8891cb60609684cb⟩,
  ⟨(20111, 25441, 10), 17, 0x81a20792227ac30404ed⟩,
  ⟨(20111, 25441, 11), 17, 0x8280614008005a1310ed⟩,
  ⟨(20111, 26215, 0), 17, 0x1121da40b5244b10430582⟩,
  ⟨(20111, 26215, 1), 17, 0x53b44f2b4712c08b684e1⟩,
  ⟨(20111, 28039, 0), 17, 0xb6a2078188d2b5428188a⟩,
  ⟨(20130, 3820, 6), 17, 0x61a600824a8021a449207⟩,
  ⟨(20130, 3820, 7), 17, 0x92c0e54412714145380a8⟩,
  ⟨(20130, 9451, 9), 17, 0x611e0151104689a76a007⟩,
  ⟨(20130, 9451, 10), 17, 0x61c1435c0ca040e35086b⟩,
  ⟨(20130, 26193, 1), 17, 0xd5050122423385a26aa07⟩,
  ⟨(20130, 26193, 4), 16, 0x31561435246892069ca0⟩,
  ⟨(20130, 26193, 5), 16, 0x315644860608d0411da1⟩
]

private theorem aPrefixPointWords101_checked : aPrefixPointWords101.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords102 : List CosetSolutionWord := [
  ⟨(20130, 26193, 10), 17, 0xd5050122423385a269daa⟩,
  ⟨(20130, 26942, 2), 17, 0xd3856121825505a069e0a⟩,
  ⟨(20130, 26942, 4), 16, 0x40d24585a8094c4029a4⟩,
  ⟨(20130, 26942, 5), 16, 0x48d015b4c4680c26a862⟩,
  ⟨(20130, 26942, 7), 17, 0xd3856121825505a06a9a7⟩,
  ⟨(20663, 29833, 0), 17, 0x2340e3580e46a1aa120a6⟩,
  ⟨(20663, 29833, 6), 17, 0x5b4c15060d11867020a8⟩,
  ⟨(20663, 29833, 11), 17, 0x43352582db003447110c1⟩,
  ⟨(21388, 850, 3), 17, 0xc500af516002289123944⟩,
  ⟨(21388, 5160, 0), 17, 0x3344b1a8091a5a60c144⟩,
  ⟨(21388, 6494, 1), 16, 0x6854581d65386026a868⟩,
  ⟨(21388, 6494, 2), 17, 0xc040aa80a045308a2a8f0⟩,
  ⟨(21388, 6494, 4), 17, 0x7685a26ac072346729e06⟩,
  ⟨(21388, 6494, 7), 17, 0xc040aa80a045308a2b547⟩,
  ⟨(21388, 6494, 9), 17, 0xe0b9422304c534e5395a4⟩,
  ⟨(21388, 18473, 0), 17, 0xa0a8e0505a26890444124⟩
]

private theorem aPrefixPointWords102_checked : aPrefixPointWords102.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords103 : List CosetSolutionWord := [
  ⟨(21393, 5161, 5), 17, 0x24b4a90286b018888054d⟩,
  ⟨(21396, 37969, 1), 17, 0x2591cb7a9897a48668550⟩,
  ⟨(21396, 37969, 9), 17, 0x2224090404b029a14c08b⟩,
  ⟨(21407, 2224, 6), 17, 0x441121541a81c08729866⟩,
  ⟨(21407, 2224, 7), 17, 0x669525340691c0260a9a6⟩,
  ⟨(21407, 8085, 1), 17, 0x81c490404b0342b69c2a⟩,
  ⟨(21407, 8085, 3), 16, 0x5b520235225046780901⟩,
  ⟨(21407, 8085, 6), 17, 0x81c490404b0342b6a887⟩,
  ⟨(21407, 8085, 7), 17, 0x81a2079222799a1490f0⟩,
  ⟨(21407, 8085, 9), 17, 0x81ca61b4a81c08b82130⟩,
  ⟨(21407, 8085, 11), 17, 0x470504339643ac2d09225⟩,
  ⟨(21407, 23632, 0), 17, 0xb6a2078188d2b54281887⟩,
  ⟨(21856, 2272, 4), 17, 0x26848e3382c4390d22028⟩,
  ⟨(21856, 2272, 6), 17, 0x17020260ce31220b0ada1⟩,
  ⟨(21856, 2272, 10), 17, 0x1034044311101284a22c86⟩,
  ⟨(21856, 2272, 11), 17, 0x54914538565021aa69104⟩
]

private theorem aPrefixPointWords103_checked : aPrefixPointWords103.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart12 : List CosetSolutionWord :=
  aPrefixPointWords96 ++
  aPrefixPointWords97 ++
  aPrefixPointWords98 ++
  aPrefixPointWords99 ++
  aPrefixPointWords100 ++
  aPrefixPointWords101 ++
  aPrefixPointWords102 ++
  aPrefixPointWords103

theorem aPrefixPointWordsPart12_checked : aPrefixPointWordsPart12.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart12,
    aPrefixPointWords96_checked,
    aPrefixPointWords97_checked,
    aPrefixPointWords98_checked,
    aPrefixPointWords99_checked,
    aPrefixPointWords100_checked,
    aPrefixPointWords101_checked,
    aPrefixPointWords102_checked,
    aPrefixPointWords103_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
