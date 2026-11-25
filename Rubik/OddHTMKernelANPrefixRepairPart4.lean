module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for repair positions in the AN coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def anPrefixRepairWords32 : List CosetSolutionWord := [
  ⟨(23620, 16686, 6), 18, 0x1c2801c0340f02208869a06⟩,
  ⟨(23620, 16686, 7), 18, 0x1c2801c0590e46a48869a06⟩,
  ⟨(23620, 37984, 3), 18, 0x1c2801c0490d04b52d3c12d⟩,
  ⟨(23625, 22749, 0), 18, 0x2a0288780130504c44356d⟩,
  ⟨(23625, 22749, 3), 18, 0x2a0288780104540cd404cd⟩,
  ⟨(23625, 22749, 8), 18, 0x2a02887800cd505244356d⟩,
  ⟨(23625, 22749, 9), 18, 0x2a02887800cd5050d404cd⟩,
  ⟨(23625, 26225, 0), 17, 0xa29c302a9a55c1a46a608⟩,
  ⟨(23625, 26225, 1), 18, 0xe0505a054069234c433601⟩,
  ⟨(23625, 26225, 3), 18, 0x70b40701c860c0c430490⟩,
  ⟨(23628, 5886, 2), 18, 0xc580d0d019a7592046a02d⟩,
  ⟨(23628, 5886, 5), 18, 0xc580d0d02c29806043ac2d⟩,
  ⟨(23628, 5886, 7), 18, 0x18080982334266856d5c0d0⟩,
  ⟨(23628, 16681, 6), 18, 0x18080980334d05b4874c02b⟩,
  ⟨(23628, 16681, 10), 18, 0x18080980334d05b48b690e9⟩,
  ⟨(23628, 21976, 0), 18, 0x4d09c702ada15360921890⟩,
]

private theorem anPrefixRepairWords32_checked :
    anPrefixRepairWords32.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords33 : List CosetSolutionWord := [
  ⟨(23628, 21976, 1), 18, 0xc038d10299a9828246c104⟩,
  ⟨(23628, 21976, 2), 18, 0x72400a01da60c1018120b⟩,
  ⟨(23628, 21976, 5), 18, 0xc038d10299ab091b03c0c4⟩,
  ⟨(23628, 21976, 7), 18, 0x4d09c702a024385ab82c90⟩,
  ⟨(23628, 21976, 8), 18, 0x4d09c702a5b05402b21890⟩,
  ⟨(23628, 21976, 9), 18, 0x4d09c4701e06235244b42d⟩,
  ⟨(23628, 24928, 3), 17, 0x91c0ab689502350d0ada9⟩,
  ⟨(23628, 26901, 3), 18, 0x1818a1e233930412070a490⟩,
  ⟨(23634, 18241, 0), 18, 0x43311456adaa8112153427⟩,
  ⟨(23634, 18241, 8), 18, 0x43311456ada7685243b427⟩,
  ⟨(23634, 19937, 8), 18, 0x558545819aa691043b487⟩,
  ⟨(23634, 20224, 0), 18, 0x54854582e07811013b42a⟩,
  ⟨(23634, 35373, 0), 18, 0x43304e3821aa685643b427⟩,
  ⟨(23634, 35373, 2), 18, 0x43304e58202a240c1804ed⟩,
  ⟨(23634, 35373, 3), 18, 0x43304e3821a7811613c08a⟩,
  ⟨(23634, 35373, 5), 18, 0x4341145821a781161684f0⟩,
]

private theorem anPrefixRepairWords33_checked :
    anPrefixRepairWords33.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords34 : List CosetSolutionWord := [
  ⟨(23634, 35373, 6), 18, 0x43304e5825aa80561804ed⟩,
  ⟨(23634, 35373, 7), 18, 0x43304e3824870c0c43b427⟩,
  ⟨(23634, 35373, 8), 18, 0x43304e3821aa685645408a⟩,
  ⟨(23634, 35373, 11), 18, 0x43304e3821a78116153427⟩,
  ⟨(23639, 7389, 0), 18, 0x10a034465340d819a130606⟩,
  ⟨(23639, 7389, 3), 18, 0x480b4d0434ed20942441a8⟩,
  ⟨(23639, 7389, 4), 18, 0xaa686033892d0a601810c1⟩,
  ⟨(23639, 7389, 8), 18, 0x4698a968567129a709ca8⟩,
  ⟨(23639, 18401, 0), 18, 0x4548da0400cd3360442609⟩,
  ⟨(23639, 18401, 3), 18, 0x4548da0400cd304cb68489⟩,
  ⟨(23639, 18401, 10), 18, 0x4a0b404388c169c262208d⟩,
  ⟨(23664, 35469, 8), 18, 0x87209a181caa819a4805a1⟩,
  ⟨(23956, 2731, 9), 17, 0xa024296a04d8220924121⟩,
  ⟨(23961, 25430, 4), 18, 0xe450a0621c460a8305c130⟩,
  ⟨(24028, 3455, 6), 18, 0x10038cd02a2043b5105920a⟩,
  ⟨(24033, 20388, 5), 18, 0x1805c122600d00917022a0b⟩,
]

private theorem anPrefixRepairWords34_checked :
    anPrefixRepairWords34.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords35 : List CosetSolutionWord := [
  ⟨(24218, 4216, 3), 17, 0x2ac2a2c0cd5848b0c12d⟩,
  ⟨(24218, 4221, 4), 18, 0x5590e58188a234c18054d⟩,
  ⟨(24218, 4221, 9), 17, 0x2a4871c0cd584866850d⟩,
  ⟨(24218, 4221, 11), 18, 0x54854382da78116153487⟩,
  ⟨(24218, 18240, 1), 18, 0x43411456ada7810c468550⟩,
  ⟨(24218, 18240, 4), 18, 0x43404e36ac2d505a60b42d⟩,
  ⟨(24218, 18240, 8), 18, 0xe919ca980d704048d22027⟩,
  ⟨(24218, 18240, 9), 18, 0x43311456ac270b5648054d⟩,
  ⟨(24218, 18240, 10), 18, 0x4331145699a7690c1690ed⟩,
  ⟨(24218, 25945, 2), 18, 0x5590e56a5a15348924090⟩,
  ⟨(24218, 25945, 5), 18, 0x5585456a02d385a90b42d⟩,
  ⟨(24218, 25945, 6), 18, 0x5490e36a02a0b504804ed⟩,
  ⟨(24218, 25945, 7), 18, 0x5585456a5a43b4880b42d⟩,
  ⟨(24218, 25945, 11), 18, 0xca2a866815105848d22c2a⟩,
  ⟨(24218, 35368, 5), 18, 0x43304e56ac90512060b490⟩,
  ⟨(24218, 35368, 6), 17, 0x21988a2c12d404896856d⟩,
]

private theorem anPrefixRepairWords35_checked :
    anPrefixRepairWords35.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords36 : List CosetSolutionWord := [
  ⟨(24218, 35368, 8), 18, 0x43304e5821aa811013b48a⟩,
  ⟨(24218, 35373, 3), 18, 0x5590e5334e15911051124⟩,
  ⟨(24234, 2536, 1), 18, 0x43304e38242a2352468550⟩,
  ⟨(24234, 2536, 4), 18, 0x43304e38220a68501810f0⟩,
  ⟨(24234, 2536, 9), 18, 0x43404e5822043b4292342d⟩,
  ⟨(24234, 2536, 10), 18, 0x43404e3820870b521690ed⟩,
  ⟨(24234, 2536, 11), 18, 0x43311456ada7810c453427⟩,
  ⟨(24234, 4220, 0), 18, 0x54854582da7811613c02a⟩,
  ⟨(24234, 4220, 4), 18, 0x5590e382daa68564690ed⟩,
  ⟨(24234, 4220, 9), 18, 0x5485456a6013c0280b490⟩,
  ⟨(24234, 4220, 11), 18, 0x54854582da78116153487⟩,
  ⟨(24234, 17656, 0), 18, 0x43304e3699a7690c13c027⟩,
  ⟨(24234, 17656, 2), 18, 0x43304e38242d386090c090⟩,
  ⟨(24234, 17656, 3), 18, 0x43304e3699aa804c43b48a⟩,
  ⟨(24234, 17656, 7), 18, 0x43304e36ac270b56454027⟩,
  ⟨(24234, 17656, 11), 18, 0x43304e3699aa804c454027⟩,
]

private theorem anPrefixRepairWords36_checked :
    anPrefixRepairWords36.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords37 : List CosetSolutionWord := [
  ⟨(24234, 20229, 2), 18, 0x55854381830511ab2342d⟩,
  ⟨(24234, 20229, 5), 18, 0x5590e382e013b42b0c090⟩,
  ⟨(24234, 20229, 6), 18, 0x55854581a0780564804ed⟩,
  ⟨(24234, 20229, 7), 18, 0x55854582c8a0b4c16914d⟩,
  ⟨(24234, 20229, 8), 18, 0x5590e36a5aa691213b487⟩,
  ⟨(24234, 20949, 0), 18, 0x5585456a1aa8112454087⟩,
  ⟨(24234, 20949, 1), 18, 0x5585456a487235013c087⟩,
  ⟨(24234, 20949, 3), 18, 0x5585456a1a7685215342a⟩,
  ⟨(24234, 20949, 8), 18, 0x5585456a1a7685213c087⟩,
  ⟨(24234, 20949, 10), 18, 0x5485456a027241015402a⟩,
  ⟨(24234, 35369, 0), 18, 0x43304e3821aa8110154027⟩,
  ⟨(24234, 35369, 5), 18, 0x43304e5825a780504690f0⟩,
  ⟨(24234, 35369, 6), 18, 0x43304e369a015402b0b490⟩,
  ⟨(24234, 35369, 8), 18, 0x43304e3821aa811013b48a⟩,
  ⟨(25012, 5886, 3), 18, 0x4331145434e1411a60c16d⟩,
  ⟨(25017, 9573, 2), 18, 0x4341143591a96ae06240f0⟩,
]

private theorem anPrefixRepairWords37_checked :
    anPrefixRepairWords37.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords38 : List CosetSolutionWord := [
  ⟨(25017, 9573, 6), 18, 0x5590e309a043912d3110d⟩,
  ⟨(25017, 9573, 8), 18, 0x4a240701c024586086a204⟩,
  ⟨(25017, 9573, 11), 18, 0x5590e309a043912d5b52d⟩,
  ⟨(25017, 13793, 11), 18, 0x18080982241103ae01590e4⟩,
  ⟨(25017, 15133, 1), 18, 0x5590e34402b240c1584f0⟩,
  ⟨(25017, 15133, 7), 18, 0x548543691104c0cd5c0f0⟩,
  ⟨(25017, 19313, 0), 18, 0x180809806a5a6540890a824⟩,
  ⟨(25017, 19313, 11), 18, 0x180809806a5a8684eb0a824⟩,
  ⟨(25220, 40029, 2), 18, 0x8d0340d19da2590262c145⟩,
  ⟨(25220, 40029, 5), 18, 0x234c04613502698265342b⟩,
  ⟨(25458, 12547, 3), 18, 0x5590e36a60a8050d240e4⟩,
  ⟨(25458, 17452, 3), 18, 0x5590e5311446a42622a06⟩,
  ⟨(25804, 24912, 8), 18, 0x18080980334d031207485ab⟩,
  ⟨(25804, 29136, 7), 18, 0x18080982334266856d304c1⟩,
  ⟨(25804, 29136, 9), 17, 0x62c06868161412046a5a4⟩,
  ⟨(25804, 29136, 11), 18, 0x1808098233426684c4584c1⟩,
]

private theorem anPrefixRepairWords38_checked :
    anPrefixRepairWords38.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWords39 : List CosetSolutionWord := [
  ⟨(25804, 34557, 6), 18, 0xc038d102ac26091b053570⟩,
  ⟨(25804, 34557, 8), 18, 0x4d09c4701e0b68501411a4⟩,
  ⟨(25818, 31501, 3), 18, 0xc05090d0342a219a682da1⟩,
  ⟨(25818, 31501, 4), 18, 0xc580d0d12606825b05860b⟩,
  ⟨(25818, 31501, 5), 18, 0x4d81e080916268e0050da0⟩,
  ⟨(25848, 2331, 3), 18, 0x43304e5825aa804cd0b4e4⟩,
  ⟨(25848, 2331, 6), 18, 0x434114369830511a9685a1⟩,
  ⟨(25848, 2331, 8), 18, 0xe1584880360381c1022807⟩,
  ⟨(25848, 13363, 0), 18, 0x558545819a78052d51207⟩,
  ⟨(25892, 2982, 0), 17, 0x38e0609165389a038da1⟩,
  ⟨(25988, 39884, 0), 18, 0xe4395a821c485354440521⟩,
  ⟨(25988, 39884, 1), 18, 0x671c1012246d0280a0aa00⟩,
  ⟨(25988, 39884, 2), 18, 0xe4395a821c47484f043501⟩,
  ⟨(25988, 39884, 3), 18, 0xe4395a821c468213043501⟩,
  ⟨(26226, 13367, 0), 18, 0x5590e56a60a8050d240e4⟩,
  ⟨(26226, 13367, 2), 18, 0x5485436a08a2412d39207⟩,
]

private theorem anPrefixRepairWords39_checked :
    anPrefixRepairWords39.all (CosetSolutionWord.check [13, 2] 18) = true := by
  decide +kernel

def anPrefixRepairWordsPart4 : List CosetSolutionWord :=
  anPrefixRepairWords32 ++
  anPrefixRepairWords33 ++
  anPrefixRepairWords34 ++
  anPrefixRepairWords35 ++
  anPrefixRepairWords36 ++
  anPrefixRepairWords37 ++
  anPrefixRepairWords38 ++
  anPrefixRepairWords39

theorem anPrefixRepairWordsPart4_checked : anPrefixRepairWordsPart4.all (CosetSolutionWord.check [13, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, anPrefixRepairWordsPart4,
    anPrefixRepairWords32_checked,
    anPrefixRepairWords33_checked,
    anPrefixRepairWords34_checked,
    anPrefixRepairWords35_checked,
    anPrefixRepairWords36_checked,
    anPrefixRepairWords37_checked,
    anPrefixRepairWords38_checked,
    anPrefixRepairWords39_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
