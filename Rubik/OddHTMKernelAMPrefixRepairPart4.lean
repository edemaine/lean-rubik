module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for repair positions in the AM coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def amPrefixRepairWords32 : List CosetSolutionWord := [
  ⟨(23620, 16686, 6), 18, 0x1a2801c0340f02208869a06⟩,
  ⟨(23620, 16686, 7), 18, 0x1a2801c0590e46a48869a06⟩,
  ⟨(23620, 37984, 3), 18, 0x1a2801c0490d04b52d3c12d⟩,
  ⟨(23625, 22749, 0), 18, 0x4e315458a6266860b6a5a1⟩,
  ⟨(23625, 22749, 3), 18, 0x18039200494e358089690e1⟩,
  ⟨(23625, 22749, 8), 18, 0xee0b48d59d812408f54525⟩,
  ⟨(23625, 22749, 9), 18, 0x2c1306e3b0ac228280c0f0⟩,
  ⟨(23625, 26225, 0), 17, 0x661028205305b46f33da7⟩,
  ⟨(23625, 26225, 1), 18, 0x2225314f0320b384ed53ce9⟩,
  ⟨(23625, 26225, 3), 18, 0x1c701c8d01da55c1a46a608⟩,
  ⟨(23628, 5886, 2), 18, 0x823b5472a9aa1b5e372981⟩,
  ⟨(23628, 5886, 5), 18, 0xea1c08f1bc872299039141⟩,
  ⟨(23628, 5886, 7), 17, 0x80982334266856d5c0d0⟩,
  ⟨(23628, 16681, 6), 17, 0x80980334d05b4874c02b⟩,
  ⟨(23628, 16681, 10), 17, 0x80980334d05b48b690e9⟩,
  ⟨(23628, 21976, 0), 18, 0x140828a138cf0585cb1c189⟩,
]

private theorem amPrefixRepairWords32_checked :
    amPrefixRepairWords32.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords33 : List CosetSolutionWord := [
  ⟨(23628, 21976, 1), 18, 0x60b4ac2a08d228905b607⟩,
  ⟨(23628, 21976, 2), 18, 0x60b4ac2a6016aa0133607⟩,
  ⟨(23628, 21976, 5), 18, 0x272aa027a5a158cf009170⟩,
  ⟨(23628, 21976, 7), 18, 0x1c9128ab80d2d4048d82a09⟩,
  ⟨(23628, 21976, 8), 18, 0x10130b0500a96982821e01⟩,
  ⟨(23628, 21976, 9), 18, 0x1c9128ab80d2d340e12360b⟩,
  ⟨(23628, 24928, 3), 18, 0x1c91c0ab689502350d0ada9⟩,
  ⟨(23628, 26901, 3), 17, 0x18a1e233930412070a490⟩,
  ⟨(23634, 18241, 0), 18, 0x1c250ccd034072c16d22e07⟩,
  ⟨(23634, 18241, 8), 18, 0x1c21a0272b56d436080b56d⟩,
  ⟨(23634, 19937, 8), 18, 0xc28010c028292260b09e01⟩,
  ⟨(23634, 20224, 0), 17, 0x80982684e1304d058544⟩,
  ⟨(23634, 35373, 0), 17, 0x102ac0c0ae03801505b00c⟩,
  ⟨(23634, 35373, 2), 18, 0x48684ea898b11a604590ed⟩,
  ⟨(23634, 35373, 3), 18, 0xcc38989711a1410c45854d⟩,
  ⟨(23634, 35373, 5), 18, 0x1c5629e53acae544b001e0a⟩,
]

private theorem amPrefixRepairWords33_checked :
    amPrefixRepairWords33.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords34 : List CosetSolutionWord := [
  ⟨(23634, 35373, 6), 18, 0xcc38989711a14116d3054d⟩,
  ⟨(23634, 35373, 7), 18, 0xcc38989711a14c1645854d⟩,
  ⟨(23634, 35373, 8), 18, 0xcc38989711a14c0d0310ed⟩,
  ⟨(23634, 35373, 11), 18, 0x188681034016039164805a2⟩,
  ⟨(23639, 7389, 0), 18, 0x60b4ac2a0284920122430⟩,
  ⟨(23639, 7389, 3), 18, 0x60b4ac299a70a82d82030⟩,
  ⟨(23639, 7389, 4), 18, 0x60b4ac2ac27091a76a430⟩,
  ⟨(23639, 7389, 8), 18, 0x60b4ac299aa6c02a22030⟩,
  ⟨(23639, 18401, 0), 18, 0x105490c1819a03447058524⟩,
  ⟨(23639, 18401, 3), 18, 0xb8244c021a16916169887⟩,
  ⟨(23639, 18401, 10), 18, 0x1c22a46d0200b0adb009c28⟩,
  ⟨(23664, 35469, 8), 18, 0x104b90a0ac681b0ea64548⟩,
  ⟨(23956, 2731, 9), 18, 0x1ca024296a04d8220924121⟩,
  ⟨(23961, 25430, 4), 18, 0x1c72285040540410f05c130⟩,
  ⟨(24028, 3455, 6), 18, 0x2c5c4487ada13b6082182d⟩,
  ⟨(24033, 20388, 5), 18, 0x60a04c01a01218304260b⟩,
]

private theorem amPrefixRepairWords34_checked :
    amPrefixRepairWords34.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords35 : List CosetSolutionWord := [
  ⟨(24218, 4216, 3), 18, 0x1c02ac2a2c0cd5848b0c12d⟩,
  ⟨(24218, 4221, 4), 17, 0x809805348b0b5045c14d⟩,
  ⟨(24218, 4221, 9), 17, 0x809803c02b241015b4ed⟩,
  ⟨(24218, 4221, 11), 18, 0x1a2801c0690f00ac2622c2a⟩,
  ⟨(24218, 18240, 1), 18, 0x1c601c68091a33112140487⟩,
  ⟨(24218, 18240, 4), 17, 0x809804050d3402d4c02b⟩,
  ⟨(24218, 18240, 8), 18, 0x4d4c06c1a428690d0391a6⟩,
  ⟨(24218, 18240, 9), 18, 0xce3014e5b88f0bc2d23449⟩,
  ⟨(24218, 18240, 10), 18, 0x1c4509413b4ad0a60d484ed⟩,
  ⟨(24218, 25945, 2), 18, 0x6c5054e2b00d222080a5a1⟩,
  ⟨(24218, 25945, 5), 18, 0x1a2801c25856d4c02d34028⟩,
  ⟨(24218, 25945, 6), 18, 0x1c08156581c70185103ae07⟩,
  ⟨(24218, 25945, 7), 18, 0x1c4380e15346d09a0d3054d⟩,
  ⟨(24218, 25945, 11), 18, 0x1ca0156219a06090cd43423⟩,
  ⟨(24218, 35368, 5), 17, 0x80982690ed220888248a⟩,
  ⟨(24218, 35368, 6), 18, 0x1a2801c254028241614354d⟩,
]

private theorem amPrefixRepairWords35_checked :
    amPrefixRepairWords35.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords36 : List CosetSolutionWord := [
  ⟨(24218, 35368, 8), 17, 0x80982691500a02922027⟩,
  ⟨(24218, 35373, 3), 17, 0x819a56142b6a9ab69a09⟩,
  ⟨(24234, 2536, 1), 18, 0xc26952c1c0260a4246a08a⟩,
  ⟨(24234, 2536, 4), 18, 0x1ca21ca70b46d0ae0d590ed⟩,
  ⟨(24234, 2536, 9), 18, 0xa0a9a360d70334e1810d0⟩,
  ⟨(24234, 2536, 10), 18, 0xcc21c8e430444050d09101⟩,
  ⟨(24234, 2536, 11), 18, 0x8a3b54f544f00b0c501da2⟩,
  ⟨(24234, 4220, 0), 18, 0x4d2340c0188a0a4303a42d⟩,
  ⟨(24234, 4220, 4), 17, 0x809804342b81da869204⟩,
  ⟨(24234, 4220, 9), 18, 0x4d2340c0194d0ae013c0c4⟩,
  ⟨(24234, 4220, 11), 17, 0x809805b5446ac2b69204⟩,
  ⟨(24234, 17656, 0), 18, 0x10138033952d0b48924124⟩,
  ⟨(24234, 17656, 2), 18, 0x1a2801c05402b225a881144⟩,
  ⟨(24234, 17656, 3), 18, 0x1c809c67685102b52122c27⟩,
  ⟨(24234, 17656, 7), 18, 0x1a2801c03b48b0a608684e4⟩,
  ⟨(24234, 17656, 11), 18, 0x1a2801c03b4866a208684e4⟩,
]

private theorem amPrefixRepairWords36_checked :
    amPrefixRepairWords36.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords37 : List CosetSolutionWord := [
  ⟨(24234, 20229, 2), 18, 0x10130ad114d0090c182c30⟩,
  ⟨(24234, 20229, 5), 18, 0x1c72286a0b4ad0a20d4114d⟩,
  ⟨(24234, 20229, 6), 18, 0x8b72e278060722cee21cad⟩,
  ⟨(24234, 20229, 7), 18, 0x1705390182e03539ea0b08f⟩,
  ⟨(24234, 20229, 8), 18, 0x1aa891513b02f0bd2311da0⟩,
  ⟨(24234, 20949, 0), 18, 0x22a0bda038d501c5453120b⟩,
  ⟨(24234, 20949, 1), 17, 0x809823c028219ab810e4⟩,
  ⟨(24234, 20949, 3), 18, 0x1cb0a8aa685701b4c12202a⟩,
  ⟨(24234, 20949, 8), 17, 0x809823c02822c26810e4⟩,
  ⟨(24234, 20949, 10), 17, 0x809825348809a0b68544⟩,
  ⟨(24234, 35369, 0), 18, 0x1c21988a1c12d404880c0cd⟩,
  ⟨(24234, 35369, 5), 18, 0x1a2801c25b428829ab69204⟩,
  ⟨(24234, 35369, 6), 18, 0x1c21988a1c101484880c0cd⟩,
  ⟨(24234, 35369, 8), 18, 0x1a2801c2434e46a02869204⟩,
  ⟨(25012, 5886, 3), 17, 0x80982340292412444121⟩,
  ⟨(25017, 9573, 2), 17, 0x809806a02669c8d49144⟩,
]

private theorem amPrefixRepairWords37_checked :
    amPrefixRepairWords37.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords38 : List CosetSolutionWord := [
  ⟨(25017, 9573, 6), 17, 0x809806a5a621e0441144⟩,
  ⟨(25017, 9573, 8), 17, 0x26912360da1305503b504⟩,
  ⟨(25017, 9573, 11), 17, 0x809806a5a6090f02208a⟩,
  ⟨(25017, 13793, 11), 17, 0x80982241103ae01590e4⟩,
  ⟨(25017, 15133, 1), 18, 0x10334ac1a828805245b606⟩,
  ⟨(25017, 15133, 7), 18, 0x10334ac1a8290b5043048b⟩,
  ⟨(25017, 19313, 0), 17, 0x809806a5a6540890a824⟩,
  ⟨(25017, 19313, 11), 17, 0x809806a5a8684eb0a824⟩,
  ⟨(25220, 40029, 2), 18, 0xac0b86c01da16c17058561⟩,
  ⟨(25220, 40029, 5), 18, 0xac0b86c02a046c16d340c1⟩,
  ⟨(25458, 12547, 3), 18, 0x1a90404b701444348882c24⟩,
  ⟨(25458, 17452, 3), 17, 0x614008608e45b48b82024⟩,
  ⟨(25804, 24912, 8), 17, 0x80980334d031207485ab⟩,
  ⟨(25804, 29136, 7), 17, 0x80982334266856d304c1⟩,
  ⟨(25804, 29136, 9), 18, 0x1c62c06868161412046a5a4⟩,
  ⟨(25804, 29136, 11), 17, 0x8098233426684c4584c1⟩,
]

private theorem amPrefixRepairWords38_checked :
    amPrefixRepairWords38.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords39 : List CosetSolutionWord := [
  ⟨(25804, 34557, 6), 17, 0x38114729c47491eb145a8⟩,
  ⟨(25804, 34557, 8), 18, 0x10130b0500a96982981c2d⟩,
  ⟨(25818, 31501, 3), 18, 0xc5640671392e09d6142424⟩,
  ⟨(25818, 31501, 4), 18, 0xee544912b56d099a981c2d⟩,
  ⟨(25818, 31501, 5), 17, 0x62b203389c9704c154144⟩,
  ⟨(25848, 2331, 3), 18, 0x1c84b56d82c471354d028aa⟩,
  ⟨(25848, 2331, 6), 18, 0x1c7099b0595b03920082a0a⟩,
  ⟨(25848, 2331, 8), 18, 0x1c84b4c1218671c1502a807⟩,
  ⟨(25848, 13363, 0), 17, 0x8098222c886adab82430⟩,
  ⟨(25892, 2982, 0), 18, 0x2e544f11c02434124440f0⟩,
  ⟨(25988, 39884, 0), 18, 0x10334ac2a4876912d49130⟩,
  ⟨(25988, 39884, 1), 18, 0xcc12585615100a9b009a09⟩,
  ⟨(25988, 39884, 2), 18, 0x486050a2c44d380676ae09⟩,
  ⟨(25988, 39884, 3), 18, 0x10334ac2a1aa2410d49130⟩,
  ⟨(26226, 13367, 0), 17, 0x80980534260c10d30541⟩,
  ⟨(26226, 13367, 2), 18, 0x1a2801c0684f022da60ada7⟩,
]

private theorem amPrefixRepairWords39_checked :
    amPrefixRepairWords39.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWordsPart4 : List CosetSolutionWord :=
  amPrefixRepairWords32 ++
  amPrefixRepairWords33 ++
  amPrefixRepairWords34 ++
  amPrefixRepairWords35 ++
  amPrefixRepairWords36 ++
  amPrefixRepairWords37 ++
  amPrefixRepairWords38 ++
  amPrefixRepairWords39

theorem amPrefixRepairWordsPart4_checked : amPrefixRepairWordsPart4.all (CosetSolutionWord.check [14, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, amPrefixRepairWordsPart4,
    amPrefixRepairWords32_checked,
    amPrefixRepairWords33_checked,
    amPrefixRepairWords34_checked,
    amPrefixRepairWords35_checked,
    amPrefixRepairWords36_checked,
    amPrefixRepairWords37_checked,
    amPrefixRepairWords38_checked,
    amPrefixRepairWords39_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
