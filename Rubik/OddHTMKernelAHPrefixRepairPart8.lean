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

def ahPrefixRepairWords64 : List CosetSolutionWord := [
  ⟨(39276, 22744, 6), 18, 0x102801006a201691646ac2a⟩,
  ⟨(39276, 22744, 11), 18, 0x70b4aa2c0ca0c0e982da1⟩,
  ⟨(39276, 26228, 0), 18, 0x102695250b4d05853054090⟩,
  ⟨(39276, 26228, 2), 18, 0x102695250b5643053054090⟩,
  ⟨(39276, 26228, 3), 18, 0x1028010068564586060c0ed⟩,
  ⟨(39282, 2541, 0), 18, 0x1033810332c248188b6ae07⟩,
  ⟨(39282, 4216, 0), 18, 0xc0688c04c0245b427811ab⟩,
  ⟨(39282, 4216, 1), 18, 0xc080d65485b04048d82a08⟩,
  ⟨(39282, 4216, 3), 18, 0xc080d653048d829a66c029⟩,
  ⟨(39282, 4216, 4), 18, 0xc080d655848d81c8b6c029⟩,
  ⟨(39282, 4216, 8), 18, 0xc080d6544024310e12360b⟩,
  ⟨(39282, 4216, 9), 18, 0x10351502491a82182623530⟩,
  ⟨(39282, 4216, 10), 18, 0xc080d655848d81c86091a8⟩,
  ⟨(39282, 4216, 11), 18, 0xc080d6543541236086c029⟩,
  ⟨(39282, 25944, 0), 18, 0xc080d65505a622c890c144⟩,
  ⟨(39282, 25944, 11), 18, 0xc080d65392060ac29234e4⟩,
]

private theorem ahPrefixRepairWords64_checked :
    ahPrefixRepairWords64.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords65 : List CosetSolutionWord := [
  ⟨(39282, 31076, 11), 18, 0xc080d656c0cd540e149209⟩,
  ⟨(39287, 5880, 2), 18, 0xc550cc0411b048564434d0⟩,
  ⟨(39287, 5880, 4), 18, 0x275914033541335216a5a1⟩,
  ⟨(39287, 12309, 0), 18, 0x102695250b608821a882824⟩,
  ⟨(39287, 12309, 1), 18, 0x103515025b4246a1ab6ac89⟩,
  ⟨(39287, 12309, 5), 18, 0x102695250a1a4310c13c030⟩,
  ⟨(39287, 12309, 7), 18, 0x10351502698890b4878248a⟩,
  ⟨(39287, 12309, 9), 18, 0x103515026ada9805a722027⟩,
  ⟨(39287, 12309, 10), 18, 0x102801025342d435645c08a⟩,
  ⟨(39287, 12309, 11), 18, 0x102801023c090484c45c08a⟩,
  ⟨(39287, 13000, 3), 18, 0x102695254b4cb690d00a5b0⟩,
  ⟨(39287, 16687, 1), 18, 0x10338103405046920921da1⟩,
  ⟨(39287, 16687, 9), 18, 0x10338103405302402821da1⟩,
  ⟨(39287, 16687, 10), 18, 0x4d22850134c45c0c434028⟩,
  ⟨(39287, 33069, 3), 18, 0x102801024c1302202468550⟩,
  ⟨(39335, 2997, 6), 18, 0xad134b01c0101a20d340e4⟩,
]

private theorem ahPrefixRepairWords65_checked :
    ahPrefixRepairWords65.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords66 : List CosetSolutionWord := [
  ⟨(39428, 4024, 11), 18, 0x70b40d140cd3851021e01⟩,
  ⟨(39513, 25821, 3), 18, 0xc5388c339101686045b4d0⟩,
  ⟨(39513, 25821, 10), 18, 0x8850540822092283049164⟩,
  ⟨(39727, 18452, 0), 18, 0x1033810569c8881a0b81886⟩,
  ⟨(39727, 18452, 3), 18, 0x1033810569c890ae0609a0b⟩,
  ⟨(39727, 18452, 9), 18, 0x1035150281e074853043601⟩,
  ⟨(39727, 28632, 9), 18, 0x8650542699ab21c9058521⟩,
  ⟨(39985, 34248, 11), 18, 0x27491426a5ab69e0459161⟩,
  ⟨(40019, 4747, 4), 18, 0x860a44d024080a49048489⟩,
  ⟨(40019, 4747, 6), 18, 0xc550cc0334d03c0cd0a9a4⟩,
  ⟨(40023, 22395, 6), 18, 0xc5388c5584c181db00ae07⟩,
  ⟨(40068, 31659, 10), 18, 0x2749140822090ac8b82c2b⟩,
  ⟨(40163, 4531, 9), 18, 0x1026952569c90541303342b⟩,
  ⟨(40163, 8740, 6), 18, 0xc0688c02342b23561591aa⟩,
]

private theorem ahPrefixRepairWords66_checked :
    ahPrefixRepairWords66.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWordsPart8 : List CosetSolutionWord :=
  ahPrefixRepairWords64 ++
  ahPrefixRepairWords65 ++
  ahPrefixRepairWords66

theorem ahPrefixRepairWordsPart8_checked : ahPrefixRepairWordsPart8.all (CosetSolutionWord.check [7, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, ahPrefixRepairWordsPart8,
    ahPrefixRepairWords64_checked,
    ahPrefixRepairWords65_checked,
    ahPrefixRepairWords66_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
