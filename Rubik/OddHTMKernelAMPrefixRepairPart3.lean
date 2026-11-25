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

def amPrefixRepairWords24 : List CosetSolutionWord := [
  ⟨(20106, 2879, 9), 18, 0x1a27ac09709e48120b804e1⟩,
  ⟨(20106, 2879, 11), 18, 0x1a2801c380870224896a430⟩,
  ⟨(20106, 7812, 4), 18, 0x1a2801c03c0c45c0c44120b⟩,
  ⟨(20106, 7812, 6), 18, 0x1a2801c03c16d340c44120b⟩,
  ⟨(20111, 22728, 0), 18, 0x1a2801c26ac296c1446ada7⟩,
  ⟨(20111, 22728, 1), 18, 0x1a2801c2699a86c0e182e0a⟩,
  ⟨(20111, 22728, 3), 18, 0x1a2801c26ac2b240ed8260a⟩,
  ⟨(20111, 22728, 4), 18, 0x1a2801c2699ab80541221a7⟩,
  ⟨(20111, 22728, 6), 18, 0x1a2801c2699a60b4ed825a7⟩,
  ⟨(20111, 22728, 9), 18, 0x1a2801c2699a869c305c14d⟩,
  ⟨(20111, 22728, 11), 18, 0x1a0690c5715a1441413856d⟩,
  ⟨(20111, 26215, 7), 18, 0x1a2801c26a1505c08b81db0⟩,
  ⟨(20111, 26215, 8), 18, 0x1a2801c0811645b48b09c8d⟩,
  ⟨(20111, 26215, 9), 18, 0x1a2801c081164312062288d⟩,
  ⟨(20111, 28039, 1), 18, 0x18658da03152d10d4254122⟩,
  ⟨(20111, 28039, 4), 18, 0x1a2801c269a068056d4b608⟩,
]

private theorem amPrefixRepairWords24_checked :
    amPrefixRepairWords24.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords25 : List CosetSolutionWord := [
  ⟨(20111, 28039, 10), 18, 0xcc389897120121d7023427⟩,
  ⟨(20130, 3820, 1), 18, 0x1a2801c5540055c1014b487⟩,
  ⟨(20130, 3820, 3), 17, 0x809805b42d5348b6c028⟩,
  ⟨(20130, 3820, 8), 18, 0x1c5389301ada811c8a229a6⟩,
  ⟨(20130, 3820, 10), 17, 0x80982690e4591705b42a⟩,
  ⟨(20130, 9451, 2), 18, 0x101306d014f0334d05c027⟩,
  ⟨(20130, 9451, 3), 18, 0x1a2801c24342d3b4886c02b⟩,
  ⟨(20130, 9451, 7), 18, 0x1a2801c0691444111043427⟩,
  ⟨(20130, 9451, 11), 18, 0x101306d0154d591705c027⟩,
  ⟨(20130, 26193, 0), 18, 0xcc38989640e15850d54101⟩,
  ⟨(20130, 26193, 2), 17, 0x809803c0862352159144⟩,
  ⟨(20130, 26193, 3), 17, 0x80980534260c10d304e4⟩,
  ⟨(20130, 26193, 6), 18, 0x10334ac2ac26691648060b⟩,
  ⟨(20130, 26193, 7), 18, 0xcc389896402a224266a141⟩,
  ⟨(20130, 26193, 8), 17, 0x809803c0862351031144⟩,
  ⟨(20130, 26193, 9), 18, 0x1a2801c06854d0ae0622e07⟩,
]

private theorem amPrefixRepairWords25_checked :
    amPrefixRepairWords25.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords26 : List CosetSolutionWord := [
  ⟨(20130, 26193, 11), 18, 0x1a2801c0684f02188669a07⟩,
  ⟨(20130, 26942, 0), 18, 0xcc389896408d222013ada8⟩,
  ⟨(20130, 26942, 1), 17, 0x8098268550221a90a1a7⟩,
  ⟨(20130, 26942, 3), 17, 0x80982684ed0a429825a7⟩,
  ⟨(20130, 26942, 6), 17, 0x80982684ed0a2092220a⟩,
  ⟨(20130, 26942, 8), 17, 0x8098268550224896a60a⟩,
  ⟨(20130, 26942, 9), 18, 0xc28010c11c862416148490⟩,
  ⟨(20130, 26942, 10), 18, 0xc28010c01c26690f04112d⟩,
  ⟨(20130, 26942, 11), 18, 0x1a2801c25408923570490e4⟩,
  ⟨(20663, 29833, 3), 18, 0xcc389897050b0b6090b4f0⟩,
  ⟨(20663, 29833, 8), 18, 0xcc38989705a1225a43850b⟩,
  ⟨(21388, 850, 0), 18, 0x8e2454e3bc302094f3bc60⟩,
  ⟨(21388, 6494, 3), 17, 0x80982405214348d59121⟩,
  ⟨(21388, 6494, 5), 17, 0x80982405104b48d59121⟩,
  ⟨(21388, 6494, 8), 17, 0xa041a03c030285c338e00⟩,
  ⟨(21388, 6494, 10), 17, 0x80982405214348d34101⟩,
]

private theorem amPrefixRepairWords26_checked :
    amPrefixRepairWords26.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords27 : List CosetSolutionWord := [
  ⟨(21393, 5771, 3), 18, 0xe21c4e238d4e53d4f24544⟩,
  ⟨(21407, 2224, 0), 18, 0x1a2801c26ac296c1446adaa⟩,
  ⟨(21407, 2224, 1), 18, 0x1a2801c2699a86c0e182e07⟩,
  ⟨(21407, 2224, 4), 18, 0x1a2801c2699a869c305c0f0⟩,
  ⟨(21407, 2224, 8), 18, 0x1a2801c26ac2b2414d825aa⟩,
  ⟨(21407, 2224, 9), 18, 0x1a2801c2699ab804e122207⟩,
  ⟨(21407, 2224, 11), 18, 0x1a0690c5715a1310cb234d0⟩,
  ⟨(21407, 8085, 0), 18, 0x1a2801c024170334875c150⟩,
  ⟨(21407, 8085, 5), 18, 0x1c2384ed01c0d4c08669830⟩,
  ⟨(21407, 13005, 7), 18, 0x1a2801c2699a882830334ed⟩,
  ⟨(21407, 13005, 8), 18, 0x1a2801c26ac27491a6829b0⟩,
  ⟨(21407, 23632, 1), 18, 0x18b14081312055960b80600⟩,
  ⟨(21407, 23632, 4), 18, 0x1a2801c269a0b2416143608⟩,
  ⟨(21407, 23632, 10), 18, 0xcc389897120121d702342a⟩,
  ⟨(21856, 2272, 3), 18, 0xc28010c111b05b5100ada7⟩,
  ⟨(21856, 2272, 7), 18, 0xc26952c185b03350481a0a⟩,
]

private theorem amPrefixRepairWords27_checked :
    amPrefixRepairWords27.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords28 : List CosetSolutionWord := [
  ⟨(21973, 12531, 6), 18, 0x1c70c143505a23102b22cc1⟩,
  ⟨(21973, 12531, 8), 18, 0x1c70c143505a231028229a7⟩,
  ⟨(21973, 12531, 10), 18, 0x1c869c0a682048260913522⟩,
  ⟨(21973, 12542, 1), 18, 0x1c802846688896ada14c087⟩,
  ⟨(21973, 12542, 4), 18, 0x1c70a8b009c0a6a20d340e1⟩,
  ⟨(21973, 12542, 6), 18, 0x1c1501a481c08091045060a⟩,
  ⟨(21973, 12542, 7), 18, 0x1c1389a451e071220d440e1⟩,
  ⟨(21973, 12542, 10), 18, 0xd01602230a8684880a1a4⟩,
  ⟨(21973, 17457, 2), 18, 0x1cb11c09680866a1a13408a⟩,
  ⟨(21973, 17457, 5), 18, 0x1ca280ed1348a1260d4b4e1⟩,
  ⟨(21973, 17457, 7), 18, 0x1c1389a4828466c0c150607⟩,
  ⟨(21973, 17457, 9), 18, 0x1c1389a48284b0916438607⟩,
  ⟨(21973, 17457, 10), 18, 0x1ca09c700a84a81881434e1⟩,
  ⟨(21973, 17460, 7), 18, 0x1cb6a84768a0481a06034c0⟩,
  ⟨(21973, 17460, 9), 18, 0x1ca0c0e5385a04902822501⟩,
  ⟨(21973, 17460, 11), 18, 0x1ca0c0e5385a0441a622a07⟩,
]

private theorem amPrefixRepairWords28_checked :
    amPrefixRepairWords28.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords29 : List CosetSolutionWord := [
  ⟨(22083, 3878, 2), 18, 0x4d2340c01da621826805b0⟩,
  ⟨(22083, 3878, 7), 18, 0x1e1601a28888a6ac2b6982a⟩,
  ⟨(22090, 28186, 4), 18, 0x1a90346670d013408823541⟩,
  ⟨(22090, 28186, 6), 18, 0xee544911b4245b53049144⟩,
  ⟨(22090, 28186, 8), 18, 0x1a90346670d01591a923541⟩,
  ⟨(22161, 37308, 7), 18, 0x1a2801c022c90334ca21c8d⟩,
  ⟨(22180, 4360, 9), 18, 0x60a04c2b4436a088699a1⟩,
  ⟨(22456, 28777, 6), 18, 0xcc3898962a0a6ac8b6ae04⟩,
  ⟨(22743, 3828, 6), 17, 0x80982690eb6a82d4920b⟩,
  ⟨(22743, 9435, 9), 18, 0x1a2801c0690d03920851208⟩,
  ⟨(22833, 22684, 6), 18, 0x1a2801c2311a90914d49144⟩,
  ⟨(22833, 36556, 7), 18, 0x1c62c06654067485248188a⟩,
  ⟨(22883, 22420, 5), 18, 0xc26952c299a8684cd81c27⟩,
  ⟨(22883, 22420, 9), 18, 0xc26952c299a92350d32db0⟩,
  ⟨(22887, 4020, 9), 18, 0xeb69d2c11a086c02b6a489⟩,
  ⟨(23388, 25696, 4), 18, 0x1a2801c2534eb2202d240c1⟩,
]

private theorem amPrefixRepairWords29_checked :
    amPrefixRepairWords29.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords30 : List CosetSolutionWord := [
  ⟨(23572, 2968, 2), 18, 0x2e544f12c16482c8809da1⟩,
  ⟨(23572, 2968, 3), 18, 0x1a2801c0229a9820300c101⟩,
  ⟨(23609, 22873, 8), 17, 0x80980591a60920b0adab⟩,
  ⟨(23618, 4221, 8), 18, 0xcc3898971a043112454030⟩,
  ⟨(23618, 4820, 11), 18, 0x1a2801c23060923487821a7⟩,
  ⟨(23618, 4821, 2), 18, 0x1a2801c2585a16ac2922a01⟩,
  ⟨(23618, 4821, 3), 18, 0x10130ad5086d485044b487⟩,
  ⟨(23618, 4821, 5), 18, 0x1a2801c2585a1699a822a01⟩,
  ⟨(23618, 4821, 6), 18, 0x1a14348c3912f40a061a4c5⟩,
  ⟨(23618, 4821, 7), 18, 0x8c129e6699e6090d022150⟩,
  ⟨(23618, 4821, 8), 18, 0xd390e360d70091612352d⟩,
  ⟨(23618, 4821, 11), 18, 0xd390e360cc16c16d8110d⟩,
  ⟨(23618, 36089, 2), 18, 0x1a2801c25b50d240860ac88⟩,
  ⟨(23618, 36089, 5), 18, 0x1c91b408540092360621a0a⟩,
  ⟨(23618, 36089, 6), 18, 0x7230b11bc8e585644b504⟩,
  ⟨(23618, 36089, 7), 18, 0x1c1501415340d21a0d3054d⟩,
]

private theorem amPrefixRepairWords30_checked :
    amPrefixRepairWords30.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords31 : List CosetSolutionWord := [
  ⟨(23618, 36089, 8), 18, 0x7230b11bc8e584d043504⟩,
  ⟨(23618, 36092, 0), 17, 0x8098044086685aa21a0a⟩,
  ⟨(23618, 36092, 2), 18, 0x2330de4408e46bced7912d⟩,
  ⟨(23618, 36092, 7), 18, 0x1c881da039450020a059140⟩,
  ⟨(23618, 36092, 8), 18, 0x12042c8f1a8434388d2282e⟩,
  ⟨(23620, 5881, 1), 17, 0xa6a83101a246054f09206⟩,
  ⟨(23620, 5881, 5), 18, 0xcc310c2625c48194482608⟩,
  ⟨(23620, 12304, 0), 18, 0x1845c0a82ada340da169930⟩,
  ⟨(23620, 12304, 2), 18, 0x18a800e468921828a80ae01⟩,
  ⟨(23620, 12304, 4), 18, 0x182240f133c2c4b8905b487⟩,
  ⟨(23620, 12304, 6), 18, 0x25701c5885c054564385ab⟩,
  ⟨(23620, 12304, 7), 17, 0x4601b03282789d87685e8⟩,
  ⟨(23620, 12304, 8), 18, 0x2c099e4711e16c0eb81203⟩,
  ⟨(23620, 12304, 10), 18, 0x503050d496258048b0adc8⟩,
  ⟨(23620, 13005, 3), 18, 0x10c3304c405c761dc722201⟩,
  ⟨(23620, 16686, 2), 18, 0x1a2801c0591418220982c2b⟩,
]

private theorem amPrefixRepairWords31_checked :
    amPrefixRepairWords31.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWordsPart3 : List CosetSolutionWord :=
  amPrefixRepairWords24 ++
  amPrefixRepairWords25 ++
  amPrefixRepairWords26 ++
  amPrefixRepairWords27 ++
  amPrefixRepairWords28 ++
  amPrefixRepairWords29 ++
  amPrefixRepairWords30 ++
  amPrefixRepairWords31

theorem amPrefixRepairWordsPart3_checked : amPrefixRepairWordsPart3.all (CosetSolutionWord.check [14, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, amPrefixRepairWordsPart3,
    amPrefixRepairWords24_checked,
    amPrefixRepairWords25_checked,
    amPrefixRepairWords26_checked,
    amPrefixRepairWords27_checked,
    amPrefixRepairWords28_checked,
    amPrefixRepairWords29_checked,
    amPrefixRepairWords30_checked,
    amPrefixRepairWords31_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
