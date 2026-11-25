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

def ahPrefixRepairWords24 : List CosetSolutionWord := [
  ⟨(20106, 2879, 9), 18, 0xc030960488c15c0d021830⟩,
  ⟨(20106, 2879, 11), 18, 0x860a867115014114d34170⟩,
  ⟨(20106, 7812, 4), 18, 0x20712c24440070b44d09c04⟩,
  ⟨(20106, 7812, 6), 18, 0x9804e1404f048e0553550⟩,
  ⟨(20111, 22728, 0), 18, 0x6805a91a8688220a825b0⟩,
  ⟨(20111, 22728, 1), 18, 0x1009c10019a882c2a684e1⟩,
  ⟨(20111, 22728, 3), 18, 0x1009c1002c2982c2781141⟩,
  ⟨(20111, 22728, 4), 18, 0x47234671c0e43048d0ae06⟩,
  ⟨(20111, 22728, 6), 18, 0x1009c1002c282182781141⟩,
  ⟨(20111, 22728, 9), 18, 0x1009c10019a90982a80544⟩,
  ⟨(20111, 22728, 11), 18, 0x1009c1002c2982c2a684e1⟩,
  ⟨(20111, 26215, 7), 18, 0x1a05060412a024902d219a6⟩,
  ⟨(20111, 26215, 8), 18, 0x43854d2a8680c1302342b⟩,
  ⟨(20111, 26215, 9), 18, 0x2053860581ca60c1104848d⟩,
  ⟨(20111, 28039, 1), 17, 0x858da03152d10d4254122⟩,
  ⟨(20111, 28039, 4), 18, 0x7021c0609cb03b4d00ac2d⟩,
]

private theorem ahPrefixRepairWords24_checked :
    ahPrefixRepairWords24.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords25 : List CosetSolutionWord := [
  ⟨(20111, 28039, 10), 18, 0x14042c46489a1395413b446⟩,
  ⟨(20130, 3820, 1), 18, 0x27584e069889806060c104⟩,
  ⟨(20130, 3820, 3), 18, 0x27584e0818904b42d59121⟩,
  ⟨(20130, 3820, 8), 18, 0x27484e28248a82da623486⟩,
  ⟨(20130, 3820, 10), 18, 0xc080d650b486826086aa01⟩,
  ⟨(20130, 9451, 2), 18, 0x27584e069a0a2242880609⟩,
  ⟨(20130, 9451, 3), 18, 0x27584e06a027819a80b428⟩,
  ⟨(20130, 9451, 7), 18, 0x27584e069a0a224290b428⟩,
  ⟨(20130, 9451, 11), 18, 0x27584e06ac87825a80b428⟩,
  ⟨(20130, 26193, 0), 18, 0x103515008288b221b022daa⟩,
  ⟨(20130, 26193, 2), 18, 0x2910e0381a072248668606⟩,
  ⟨(20130, 26193, 3), 18, 0xc0688c051161829a15856d⟩,
  ⟨(20130, 26193, 6), 18, 0x1035150082886825b00ae07⟩,
  ⟨(20130, 26193, 7), 18, 0x275914223561405a433564⟩,
  ⟨(20130, 26193, 8), 18, 0xc0688c0384cd09c8d3056d⟩,
  ⟨(20130, 26193, 9), 18, 0xc0688c0384cd09c8d5c0cd⟩,
]

private theorem ahPrefixRepairWords25_checked :
    ahPrefixRepairWords25.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords26 : List CosetSolutionWord := [
  ⟨(20130, 26193, 11), 18, 0xc0688c03856182a045856d⟩,
  ⟨(20130, 26942, 0), 18, 0xc550cc26a889219b022607⟩,
  ⟨(20130, 26942, 1), 18, 0xc0688c05050d0c02b0a601⟩,
  ⟨(20130, 26942, 3), 18, 0xc0688c05050d0c0266a201⟩,
  ⟨(20130, 26942, 6), 18, 0xc550cc269c290ac2482207⟩,
  ⟨(20130, 26942, 8), 18, 0xc550cc269c288182482207⟩,
  ⟨(20130, 26942, 9), 18, 0xc550cc269c2882db022607⟩,
  ⟨(20130, 26942, 10), 18, 0x102801023850d21c904c10d⟩,
  ⟨(20130, 26942, 11), 18, 0xc550cc26a888698246a1aa⟩,
  ⟨(20663, 29833, 3), 18, 0x724010121aa21c260b4d0⟩,
  ⟨(20663, 29833, 8), 18, 0x72401012e084b48b69170⟩,
  ⟨(21388, 850, 0), 18, 0xc5388c56a5a980486829a1⟩,
  ⟨(21388, 6494, 3), 17, 0x4410e0805703112d5b54d⟩,
  ⟨(21388, 6494, 5), 17, 0x4410e0804c15912d5b54d⟩,
  ⟨(21388, 6494, 8), 17, 0x4410e0804c134124340ed⟩,
  ⟨(21388, 6494, 10), 17, 0x4410e0805705b5105c0ed⟩,
]

private theorem ahPrefixRepairWords26_checked :
    ahPrefixRepairWords26.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords27 : List CosetSolutionWord := [
  ⟨(21393, 5771, 3), 18, 0xc5388c50b60669c2d3ac88⟩,
  ⟨(21407, 2224, 0), 18, 0x1009c1002c2982c27810e4⟩,
  ⟨(21407, 2224, 1), 18, 0x1009c1002c2821827810e4⟩,
  ⟨(21407, 2224, 4), 18, 0x1009c10019a90982769141⟩,
  ⟨(21407, 2224, 8), 18, 0x1009c1002c2982c2a68544⟩,
  ⟨(21407, 2224, 9), 18, 0x47234671c1413049022da6⟩,
  ⟨(21407, 2224, 11), 18, 0x4d09c67199a13c161811a6⟩,
  ⟨(21407, 8085, 0), 18, 0x1009ca7299a15c08d0994d⟩,
  ⟨(21407, 8085, 5), 18, 0x1009ca729d24699a18110d⟩,
  ⟨(21407, 13005, 7), 18, 0x70b4aa1c0ed59206819a4⟩,
  ⟨(21407, 13005, 8), 18, 0x1a05060412a024902d22c2b⟩,
  ⟨(21407, 23632, 1), 18, 0x1702288a13429018ad12cc3⟩,
  ⟨(21407, 23632, 4), 17, 0xb1aa0069547825030ac60⟩,
  ⟨(21407, 23632, 10), 17, 0xd29d62219a2340cd58ce3⟩,
  ⟨(21856, 2272, 3), 18, 0x8650542699a92283044124⟩,
  ⟨(21856, 2272, 7), 18, 0x2b015a582e06684e131121⟩,
]

private theorem ahPrefixRepairWords27_checked :
    ahPrefixRepairWords27.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords28 : List CosetSolutionWord := [
  ⟨(21973, 12531, 6), 18, 0x2759142221b03056154104⟩,
  ⟨(21973, 12531, 8), 18, 0x27591422242433510390c4⟩,
  ⟨(21973, 12531, 10), 18, 0xc080d654b489825a45402d⟩,
  ⟨(21973, 12542, 1), 18, 0x10351500440292220982a06⟩,
  ⟨(21973, 12542, 4), 18, 0x10351500440292242882a06⟩,
  ⟨(21973, 12542, 6), 18, 0xc0688c23910481db00a489⟩,
  ⟨(21973, 12542, 7), 18, 0x27584e269d2d436090a02d⟩,
  ⟨(21973, 12542, 10), 18, 0xc0688c2505016a9b00a489⟩,
  ⟨(21973, 17457, 2), 18, 0x10269523390c46c1700b42b⟩,
  ⟨(21973, 17457, 5), 18, 0xc550cc23342b22c2669e08⟩,
  ⟨(21973, 17457, 7), 18, 0xc550cc23342b219a622889⟩,
  ⟨(21973, 17457, 9), 18, 0xc550cc23342b219ab69e08⟩,
  ⟨(21973, 17457, 10), 18, 0xc550cc23342682da622889⟩,
  ⟨(21973, 17460, 7), 18, 0x274914022c24484c43c121⟩,
  ⟨(21973, 17460, 9), 18, 0x102695233060b219a15408d⟩,
  ⟨(21973, 17460, 11), 18, 0x27591406ae090916d3b561⟩,
]

private theorem ahPrefixRepairWords28_checked :
    ahPrefixRepairWords28.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords29 : List CosetSolutionWord := [
  ⟨(22083, 3878, 2), 18, 0xc080d6309a076c0cd0adb0⟩,
  ⟨(22083, 3878, 7), 18, 0xc080d630a1b03b50d0adb0⟩,
  ⟨(22090, 28186, 4), 18, 0xc5388c53350181e0a0b501⟩,
  ⟨(22090, 28186, 6), 18, 0xc5388c53352d0c0290a88a⟩,
  ⟨(22090, 28186, 8), 18, 0xc5388c5329aa6988d0b4c1⟩,
  ⟨(22161, 37308, 7), 18, 0x865054282e060a08882028⟩,
  ⟨(22180, 4360, 9), 18, 0x10280100691614b5500b510⟩,
  ⟨(22456, 28777, 6), 18, 0x8650540699ab21c9058521⟩,
  ⟨(22743, 3828, 6), 18, 0xc0688c05c0866a0276a206⟩,
  ⟨(22743, 9435, 9), 18, 0xc0688c0390eb810cd8052d⟩,
  ⟨(22833, 22684, 6), 18, 0xc0688c221a0481c275b570⟩,
  ⟨(22833, 36556, 7), 18, 0x2749142822090ac8b82c2b⟩,
  ⟨(22883, 22420, 5), 18, 0x1033810344030311705b56d⟩,
  ⟨(22883, 22420, 9), 18, 0x24489a0488ed235213ac88⟩,
  ⟨(22887, 4020, 9), 18, 0x10280100685043c0886982d⟩,
  ⟨(23388, 25696, 4), 18, 0x700406d2b44d29a0d434e4⟩,
]

private theorem ahPrefixRepairWords29_checked :
    ahPrefixRepairWords29.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords30 : List CosetSolutionWord := [
  ⟨(23572, 2968, 2), 18, 0x8650542699ab2282d59124⟩,
  ⟨(23572, 2968, 3), 18, 0x10338105390c1805a44c10d⟩,
  ⟨(23609, 22873, 8), 18, 0x8650540699a86aa0441101⟩,
  ⟨(23618, 4221, 8), 18, 0x10280100505444c02b22490⟩,
  ⟨(23618, 4820, 11), 17, 0x159142820288120b24110⟩,
  ⟨(23618, 4821, 2), 18, 0x10280100805105b48822827⟩,
  ⟨(23618, 4821, 3), 18, 0xc0688c26856d0ac8609144⟩,
  ⟨(23618, 4821, 5), 18, 0x102695250ae09240cd3860a⟩,
  ⟨(23618, 4821, 6), 18, 0x10269525098298056d511a7⟩,
  ⟨(23618, 4821, 7), 18, 0xc0688c2684c469826090e4⟩,
  ⟨(23618, 4821, 8), 18, 0x1028010080521592090a88a⟩,
  ⟨(23618, 4821, 11), 18, 0xc550cc049101218892188d⟩,
  ⟨(23618, 36089, 2), 18, 0x1028010251209240d058544⟩,
  ⟨(23618, 36089, 5), 18, 0xc550cc269c89698260c0e1⟩,
  ⟨(23618, 36089, 6), 18, 0xc0688c221c303356d22c87⟩,
  ⟨(23618, 36089, 7), 18, 0xc550cc269c880ac8623541⟩,
]

private theorem ahPrefixRepairWords30_checked :
    ahPrefixRepairWords30.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords31 : List CosetSolutionWord := [
  ⟨(23618, 36089, 8), 18, 0xc0688c221c30584cd22c87⟩,
  ⟨(23618, 36092, 0), 17, 0x15914069a06686080a604⟩,
  ⟨(23618, 36092, 2), 17, 0x1591406ac860c0890a604⟩,
  ⟨(23618, 36092, 7), 17, 0x4305408188b0b4880a1a4⟩,
  ⟨(23618, 36092, 8), 18, 0xc080d63810d00a14d0ac8d⟩,
  ⟨(23620, 5881, 1), 18, 0x10280100310c433564485aa⟩,
  ⟨(23620, 5881, 5), 18, 0x1033810558604818270a430⟩,
  ⟨(23620, 12304, 0), 18, 0x102695250b607591014c141⟩,
  ⟨(23620, 12304, 2), 18, 0x102695250b60881d614c141⟩,
  ⟨(23620, 12304, 4), 18, 0x102695250b608821a621e0a⟩,
  ⟨(23620, 12304, 6), 18, 0x102695250b6075912d44141⟩,
  ⟨(23620, 12304, 7), 18, 0x102801024c12d0b60669141⟩,
  ⟨(23620, 12304, 8), 18, 0x102695250b60653510434e1⟩,
  ⟨(23620, 12304, 10), 18, 0x102695250b6090a0880a121⟩,
  ⟨(23620, 13005, 3), 18, 0x103381030982982424490c1⟩,
  ⟨(23620, 16686, 2), 18, 0x1033810582424685618188a⟩,
]

private theorem ahPrefixRepairWords31_checked :
    ahPrefixRepairWords31.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWordsPart3 : List CosetSolutionWord :=
  ahPrefixRepairWords24 ++
  ahPrefixRepairWords25 ++
  ahPrefixRepairWords26 ++
  ahPrefixRepairWords27 ++
  ahPrefixRepairWords28 ++
  ahPrefixRepairWords29 ++
  ahPrefixRepairWords30 ++
  ahPrefixRepairWords31

theorem ahPrefixRepairWordsPart3_checked : ahPrefixRepairWordsPart3.all (CosetSolutionWord.check [7, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, ahPrefixRepairWordsPart3,
    ahPrefixRepairWords24_checked,
    ahPrefixRepairWords25_checked,
    ahPrefixRepairWords26_checked,
    ahPrefixRepairWords27_checked,
    ahPrefixRepairWords28_checked,
    ahPrefixRepairWords29_checked,
    ahPrefixRepairWords30_checked,
    ahPrefixRepairWords31_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
