module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for repair positions in the AH coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def ahPrefixRepairWords32 : List CosetSolutionWord := [
  ⟨(23620, 16686, 6), 18, 0x100692034952169da441101⟩,
  ⟨(23620, 16686, 7), 18, 0x8619c0d400f02b4ed21c46⟩,
  ⟨(23620, 37984, 3), 18, 0x102801006a5a45849022c27⟩,
  ⟨(23625, 22749, 0), 18, 0x102695234c1016a42a225a8⟩,
  ⟨(23625, 22749, 3), 18, 0x10269523411216a20a6a429⟩,
  ⟨(23625, 22749, 8), 18, 0x10280100685a96a5aa21c2b⟩,
  ⟨(23625, 22749, 9), 18, 0x10269523411100a08722029⟩,
  ⟨(23625, 26225, 0), 18, 0x102801024b42d22c2d5b4ed⟩,
  ⟨(23625, 26225, 1), 18, 0xc550cc2440c14c16d0a889⟩,
  ⟨(23625, 26225, 3), 18, 0xc550cc2440c14c0c46aa08⟩,
  ⟨(23628, 5886, 2), 18, 0x102280d041044b50443426⟩,
  ⟨(23628, 5886, 5), 18, 0xc5388c53056d2342621e01⟩,
  ⟨(23628, 5886, 7), 18, 0xc5388c5304c4811ab21e01⟩,
  ⟨(23628, 16681, 6), 18, 0x27491423114d590c182e01⟩,
  ⟨(23628, 16681, 10), 18, 0xc5388c53056d0b48621da4⟩,
  ⟨(23628, 21976, 0), 18, 0xc0688c054030591014c027⟩,
]

private theorem ahPrefixRepairWords32_checked :
    ahPrefixRepairWords32.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords33 : List CosetSolutionWord := [
  ⟨(23628, 21976, 1), 18, 0xc550cc04c024404d034130⟩,
  ⟨(23628, 21976, 2), 18, 0xc0688c054030341244b48a⟩,
  ⟨(23628, 21976, 5), 18, 0xc550cc08260b6860721827⟩,
  ⟨(23628, 21976, 7), 18, 0xc550cc04b42469a098248b⟩,
  ⟨(23628, 21976, 8), 18, 0xc0688c03b48d585044b48a⟩,
  ⟨(23628, 21976, 9), 18, 0xc0688c03b48d335214c027⟩,
  ⟨(23628, 24928, 3), 18, 0xc0688c05b56d218248054d⟩,
  ⟨(23628, 26901, 3), 18, 0xc080d635c1098110d0adb0⟩,
  ⟨(23634, 18241, 0), 18, 0xc080d653342d5111059201⟩,
  ⟨(23634, 18241, 8), 18, 0xc5388c548607090d05b490⟩,
  ⟨(23634, 19937, 8), 18, 0xc080d6544024434246a828⟩,
  ⟨(23634, 20224, 0), 18, 0xc5388c5424246a089825a7⟩,
  ⟨(23634, 35373, 0), 18, 0xc0688c082c2d40510311a6⟩,
  ⟨(23634, 35373, 2), 18, 0xc0688c082c2d40521591a6⟩,
  ⟨(23634, 35373, 3), 18, 0x102695234048d82a086c02b⟩,
  ⟨(23634, 35373, 5), 18, 0xc550cc0685244b5216a026⟩,
]

private theorem ahPrefixRepairWords33_checked :
    ahPrefixRepairWords33.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords34 : List CosetSolutionWord := [
  ⟨(23634, 35373, 6), 18, 0xc0688c0819a44352d5c08b⟩,
  ⟨(23634, 35373, 7), 18, 0x10269523585b03048d829a6⟩,
  ⟨(23634, 35373, 8), 18, 0x10269523334243048d8288b⟩,
  ⟨(23634, 35373, 11), 18, 0xc0688c0819a4435013408b⟩,
  ⟨(23639, 7389, 0), 18, 0xc0688c26c02b69a01310ed⟩,
  ⟨(23639, 7389, 3), 18, 0x27591404b4260a609234f0⟩,
  ⟨(23639, 7389, 4), 18, 0xc0688c26c02622e01310ed⟩,
  ⟨(23639, 7389, 8), 18, 0x102280d134c43242922201⟩,
  ⟨(23639, 18401, 0), 18, 0xc080d630c10d4856d5348d⟩,
  ⟨(23639, 18401, 3), 18, 0xc0688c280524485a80b4f0⟩,
  ⟨(23639, 18401, 10), 18, 0xc080d630c1244056d5348d⟩,
  ⟨(23664, 35469, 8), 18, 0x470c05003510384cd21da1⟩,
  ⟨(23956, 2731, 9), 18, 0xc5388c533561829b022da7⟩,
  ⟨(23961, 25430, 4), 18, 0x2b015a3699a621e082412d⟩,
  ⟨(24028, 3455, 6), 18, 0x2910e058220821da623570⟩,
  ⟨(24033, 20388, 5), 18, 0x103381033354d4b60182e07⟩,
]

private theorem ahPrefixRepairWords34_checked :
    ahPrefixRepairWords34.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords35 : List CosetSolutionWord := [
  ⟨(24218, 4216, 3), 17, 0x1484e2819a1405a15912d⟩,
  ⟨(24218, 4221, 4), 17, 0x4410e06a42b6920822604⟩,
  ⟨(24218, 4221, 9), 17, 0x1484e082026811a9221a4⟩,
  ⟨(24218, 4221, 11), 18, 0x10269525098282410d3b42a⟩,
  ⟨(24218, 18240, 1), 18, 0x10269525534266ac2d50564⟩,
  ⟨(24218, 18240, 4), 18, 0x2b015a56a02b0c0880a5a4⟩,
  ⟨(24218, 18240, 8), 18, 0x29015a56ac8d4b42d34110⟩,
  ⟨(24218, 18240, 9), 18, 0x102695236c16d4402b21c30⟩,
  ⟨(24218, 18240, 10), 18, 0x102695253c08681a01540c4⟩,
  ⟨(24218, 25945, 2), 18, 0xc080d633b4886a1a153504⟩,
  ⟨(24218, 25945, 5), 18, 0xc080d656c1303342921c2d⟩,
  ⟨(24218, 25945, 6), 18, 0x2b10e03819415342d0a1a1⟩,
  ⟨(24218, 25945, 7), 18, 0xc0688c23910d505a96a48d⟩,
  ⟨(24218, 25945, 11), 18, 0x2b10e03824905c030434cd⟩,
  ⟨(24218, 35368, 5), 17, 0x1584e2698286920b21a04⟩,
  ⟨(24218, 35368, 6), 17, 0x4310e282c29811a622da4⟩,
]

private theorem ahPrefixRepairWords35_checked :
    ahPrefixRepairWords35.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords36 : List CosetSolutionWord := [
  ⟨(24218, 35368, 8), 18, 0xc080d655b4f03912d310f0⟩,
  ⟨(24218, 35373, 3), 17, 0x1584e06a2013060149170⟩,
  ⟨(24234, 2536, 1), 18, 0x10338103334262220169daa⟩,
  ⟨(24234, 2536, 4), 18, 0x103515024c0c14920622201⟩,
  ⟨(24234, 2536, 9), 18, 0x1033810509c2d82dab6c088⟩,
  ⟨(24234, 2536, 10), 18, 0x103381034342a825a980550⟩,
  ⟨(24234, 2536, 11), 17, 0xf505e1385870bc28281a2⟩,
  ⟨(24234, 4220, 0), 18, 0x1026952509829690c4511a4⟩,
  ⟨(24234, 4220, 4), 18, 0xc550cc268487220866ac8a⟩,
  ⟨(24234, 4220, 9), 18, 0xc550cc26848a0a02682c27⟩,
  ⟨(24234, 4220, 11), 18, 0xc0688c021c2b0b49022426⟩,
  ⟨(24234, 17656, 0), 18, 0xc5388c540570221a143609⟩,
  ⟨(24234, 17656, 2), 18, 0x27584e2698866c17009110⟩,
  ⟨(24234, 17656, 3), 18, 0xc5388c54b4cd0a4304b609⟩,
  ⟨(24234, 17656, 7), 18, 0x102695230c0886988809e04⟩,
  ⟨(24234, 17656, 11), 17, 0x1484e082e08685ab6910d⟩,
]

private theorem ahPrefixRepairWords36_checked :
    ahPrefixRepairWords36.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords37 : List CosetSolutionWord := [
  ⟨(24234, 20229, 2), 18, 0xc5388c53402a6ae0b6854d⟩,
  ⟨(24234, 20229, 5), 18, 0xc5388c309c2d826096c086⟩,
  ⟨(24234, 20229, 6), 18, 0xc550cc05b501591a8219a1⟩,
  ⟨(24234, 20229, 7), 18, 0xc5388c544028219a181e0a⟩,
  ⟨(24234, 20229, 8), 17, 0xe3903121c8e0b82618a00⟩,
  ⟨(24234, 20949, 0), 18, 0xc080d650b48b221ab229a4⟩,
  ⟨(24234, 20949, 1), 18, 0xc0688c021da4492090920b⟩,
  ⟨(24234, 20949, 3), 18, 0x103381035c1100ac2d5b60b⟩,
  ⟨(24234, 20949, 8), 17, 0x1584e26a5a680609810d0⟩,
  ⟨(24234, 20949, 10), 18, 0x27584e06a1a45c02d4356d⟩,
  ⟨(24234, 35369, 0), 18, 0xc0688c054086698862402a⟩,
  ⟨(24234, 35369, 5), 18, 0xc0688c03b42b21a0b2402a⟩,
  ⟨(24234, 35369, 6), 18, 0xc080d65385016920132886⟩,
  ⟨(24234, 35369, 8), 18, 0xc0688c03b426818260b487⟩,
  ⟨(25012, 5886, 3), 18, 0xc550cc2312060a1a43116d⟩,
  ⟨(25017, 9573, 2), 18, 0xc5388c33060a6c08b8182d⟩,
]

private theorem ahPrefixRepairWords37_checked :
    ahPrefixRepairWords37.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords38 : List CosetSolutionWord := [
  ⟨(25017, 9573, 6), 18, 0xc1589b048e0569c87828a9⟩,
  ⟨(25017, 9573, 8), 18, 0x4d09ca921ca13b4ca6a204⟩,
  ⟨(25017, 9573, 11), 18, 0x292c1426a6053914353409⟩,
  ⟨(25017, 13793, 11), 18, 0xc5388c34b4902356169890⟩,
  ⟨(25017, 15133, 1), 18, 0x1614910181c87140e56a207⟩,
  ⟨(25017, 15133, 7), 18, 0x1a1644ac884701b46d81e22⟩,
  ⟨(25017, 19313, 0), 18, 0x1b0488e04950a690c480606⟩,
  ⟨(25017, 19313, 11), 18, 0x1b0488e0494d00a14480606⟩,
  ⟨(25220, 40029, 2), 18, 0xc080d63685a1699a88110a⟩,
  ⟨(25220, 40029, 5), 18, 0xc080d63685a16ac275b426⟩,
  ⟨(25458, 12547, 3), 18, 0xc550cc2684870a1a682daa⟩,
  ⟨(25458, 17452, 3), 18, 0x103515008048709a086a607⟩,
  ⟨(25804, 24912, 8), 18, 0xc0688c05b56d0b60b23541⟩,
  ⟨(25804, 29136, 7), 18, 0xc5388c5304c4811a681c2d⟩,
  ⟨(25804, 29136, 9), 18, 0x27491423342a225a92182d⟩,
  ⟨(25804, 29136, 11), 18, 0x2749142334270a08982c2d⟩,
]

private theorem ahPrefixRepairWords38_checked :
    ahPrefixRepairWords38.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords39 : List CosetSolutionWord := [
  ⟨(25804, 34557, 6), 18, 0xc0688c0805644b60b0a20b⟩,
  ⟨(25804, 34557, 8), 18, 0xc0688c0220900c1612348b⟩,
  ⟨(25818, 31501, 3), 18, 0x1035150254101328246ada1⟩,
  ⟨(25818, 31501, 4), 18, 0x103515023b53043604429a1⟩,
  ⟨(25818, 31501, 5), 18, 0xc550cc2686062188969889⟩,
  ⟨(25848, 2331, 3), 18, 0xc550cc05920b6a42980564⟩,
  ⟨(25848, 2331, 6), 18, 0xc0688c0819a44352d5c086⟩,
  ⟨(25848, 2331, 8), 18, 0x10269523334243048d82886⟩,
  ⟨(25848, 13363, 0), 18, 0xc550cc03ae0121a013402d⟩,
  ⟨(25892, 2982, 0), 18, 0xc5388c55c10d09830484c4⟩,
  ⟨(25988, 39884, 0), 18, 0x10338103334cb221a481110⟩,
  ⟨(25988, 39884, 1), 18, 0x10338103334f03ada481110⟩,
  ⟨(25988, 39884, 2), 18, 0x10338103334f03282d23530⟩,
  ⟨(25988, 39884, 3), 18, 0x10338103440c169daa0c170⟩,
  ⟨(26226, 13367, 0), 18, 0xc0688c0384cd0a83031170⟩,
  ⟨(26226, 13367, 2), 18, 0xc0688c0384cd0a8305b4d0⟩,
]

private theorem ahPrefixRepairWords39_checked :
    ahPrefixRepairWords39.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWordsPart4 : List CosetSolutionWord :=
  ahPrefixRepairWords32 ++
  ahPrefixRepairWords33 ++
  ahPrefixRepairWords34 ++
  ahPrefixRepairWords35 ++
  ahPrefixRepairWords36 ++
  ahPrefixRepairWords37 ++
  ahPrefixRepairWords38 ++
  ahPrefixRepairWords39

theorem ahPrefixRepairWordsPart4_checked : ahPrefixRepairWordsPart4.all (CosetSolutionWord.check [7, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, ahPrefixRepairWordsPart4,
    ahPrefixRepairWords32_checked,
    ahPrefixRepairWords33_checked,
    ahPrefixRepairWords34_checked,
    ahPrefixRepairWords35_checked,
    ahPrefixRepairWords36_checked,
    ahPrefixRepairWords37_checked,
    ahPrefixRepairWords38_checked,
    ahPrefixRepairWords39_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
