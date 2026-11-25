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

def amPrefixRepairWords64 : List CosetSolutionWord := [
  ⟨(39276, 22744, 6), 18, 0x4e301a0621c4485b033608⟩,
  ⟨(39276, 22744, 11), 18, 0xee0b48d59d812408f54523⟩,
  ⟨(39276, 26228, 0), 18, 0x500ae01585a4624aa1a988⟩,
  ⟨(39276, 26228, 2), 16, 0x141a98282c04407605eb⟩,
  ⟨(39276, 26228, 3), 18, 0xcc205040a60b68de67b4e4⟩,
  ⟨(39282, 2541, 0), 18, 0x1a2801c06854148530404e4⟩,
  ⟨(39282, 4216, 0), 18, 0x14c218282394c034f023570⟩,
  ⟨(39282, 4216, 1), 18, 0x14e1a0aa6010a0b60b795e1⟩,
  ⟨(39282, 4216, 3), 18, 0x1c60c42f230f03104a22181⟩,
  ⟨(39282, 4216, 4), 18, 0xce30604804c40451169130⟩,
  ⟨(39282, 4216, 8), 18, 0xe2288c1304b2360b2356d⟩,
  ⟨(39282, 4216, 9), 18, 0x1c72c0271a60023541395a6⟩,
  ⟨(39282, 4216, 10), 18, 0x6f5408d0b0b129ca03054d⟩,
  ⟨(39282, 4216, 11), 18, 0x2006058a0a8f0018b029d89⟩,
  ⟨(39282, 25944, 0), 18, 0xc26952c2aa0981161405a1⟩,
  ⟨(39282, 25944, 11), 18, 0xc26952c29c30334c1811a6⟩,
]

private theorem amPrefixRepairWords64_checked :
    amPrefixRepairWords64.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords65 : List CosetSolutionWord := [
  ⟨(39282, 31076, 11), 17, 0x661c4c4b20b22601590ed⟩,
  ⟨(39287, 5880, 2), 18, 0x4e315458a62b6920b0a601⟩,
  ⟨(39287, 5880, 4), 18, 0x9053c2f3b0e3382253bc6d⟩,
  ⟨(39287, 12309, 0), 18, 0x60b570495858183051206⟩,
  ⟨(39287, 12309, 1), 18, 0x60b5704958582e043c02b⟩,
  ⟨(39287, 12309, 5), 18, 0xab7862d09d8748d825c086⟩,
  ⟨(39287, 12309, 7), 18, 0xab7862d09d8748d823060b⟩,
  ⟨(39287, 12309, 9), 18, 0x6f0c4ac11a0b8048621c90⟩,
  ⟨(39287, 12309, 10), 18, 0x1a4709b049c2a7a9ca6862b⟩,
  ⟨(39287, 12309, 11), 18, 0x6f0c4ac12c868048621c90⟩,
  ⟨(39287, 13000, 3), 18, 0x103811a25b0aa2410d81888⟩,
  ⟨(39287, 16687, 1), 17, 0x80982410e182e0682028⟩,
  ⟨(39287, 16687, 9), 17, 0x80982411446988622209⟩,
  ⟨(39287, 16687, 10), 17, 0x80982411446988b6a609⟩,
  ⟨(39287, 33069, 3), 17, 0x8098231130334cd540cd⟩,
  ⟨(39335, 2997, 6), 18, 0xcc3898961daa82c2b82da1⟩,
]

private theorem amPrefixRepairWords65_checked :
    amPrefixRepairWords65.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords66 : List CosetSolutionWord := [
  ⟨(39428, 4024, 11), 18, 0x1100b8876ae2d5b42d4c06b⟩,
  ⟨(39513, 25821, 3), 18, 0x101306710db05b4e182da9⟩,
  ⟨(39513, 25821, 10), 18, 0x1c70ac6b241203c06d095ab⟩,
  ⟨(39727, 18452, 0), 18, 0x1c21a0ad2284a035100a20a⟩,
  ⟨(39727, 18452, 3), 18, 0x14e4443141163391aa82486⟩,
  ⟨(39727, 18452, 9), 18, 0x14e44431411635060a6a20b⟩,
  ⟨(39727, 28632, 9), 18, 0xe538d9051540390d022c27⟩,
  ⟨(39985, 34248, 11), 18, 0x1a2801c0534c15b5704402b⟩,
  ⟨(40019, 4747, 4), 18, 0x3143c4661201341216c161⟩,
  ⟨(40019, 4747, 6), 18, 0x2004058442a230b4f15112c⟩,
  ⟨(40023, 22395, 6), 18, 0x101362473c482182d0b4d0⟩,
  ⟨(40068, 31659, 10), 17, 0x80982220904b4e92288d⟩,
  ⟨(40163, 4531, 9), 17, 0x80980311502214d810cd⟩,
  ⟨(40163, 8740, 6), 18, 0x1a2801c2310ed3b5212410d⟩,
]

private theorem amPrefixRepairWords66_checked :
    amPrefixRepairWords66.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWordsPart8 : List CosetSolutionWord :=
  amPrefixRepairWords64 ++
  amPrefixRepairWords65 ++
  amPrefixRepairWords66

theorem amPrefixRepairWordsPart8_checked : amPrefixRepairWordsPart8.all (CosetSolutionWord.check [14, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, amPrefixRepairWordsPart8,
    amPrefixRepairWords64_checked,
    amPrefixRepairWords65_checked,
    amPrefixRepairWords66_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
