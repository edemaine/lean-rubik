module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Saved position words for the remaining points of the AG coset at budget eighteen. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def agPrefix : List (Fin 18) := [0, 6]

def agPrefixUndo : List (Fin 18) := [8, 2]

private theorem agPrefixUndo_correct :
    eval action (agPrefixUndo.map turnAt) = (eval action (agPrefix.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def agPrefixPointWords0 : List CosetSolutionWord := [
  ⟨(18, 36079, 8), 18, 0x10180d443b4a76ac81404ed⟩,
  ⟨(18, 36079, 10), 17, 0x3c12d50d655c02982c89⟩,
  ⟨(23, 11526, 3), 18, 0x4809dab025a1395a7534e5⟩,
  ⟨(240, 23032, 2), 18, 0x1048016d82202691453b407⟩,
  ⟨(240, 23032, 3), 18, 0x4a691280c02b0952444105⟩,
  ⟨(1052, 20380, 0), 18, 0x1022030341aa209671c0aa⟩,
  ⟨(1052, 20380, 1), 18, 0x4d304c448550688c413550⟩,
  ⟨(1052, 20380, 3), 18, 0xcc1400e2a8054288882030⟩,
  ⟨(1052, 20380, 5), 17, 0x268501591500a00620a07⟩,
  ⟨(1052, 20380, 7), 18, 0x4d3056d4115068cc30c0f0⟩,
  ⟨(1052, 20380, 8), 18, 0x504c02a2060912c4724121⟩,
  ⟨(2244, 37968, 0), 17, 0x115c0290a8870a18b0208b⟩,
  ⟨(2244, 37968, 6), 18, 0x48805503056438cc30a1ab⟩,
  ⟨(2250, 21821, 0), 18, 0xd405a40a4e130d630ada9⟩,
  ⟨(4377, 5896, 5), 18, 0x102494e358a0a69caa0c04a⟩,
  ⟨(4377, 24222, 4), 18, 0xe2800c22b4ab8208d82826⟩
]

private theorem agPrefixPointWords0_checked :
    agPrefixPointWords0.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords1 : List CosetSolutionWord := [
  ⟨(4377, 38665, 3), 18, 0xcd0342a028060b5016a88b⟩,
  ⟨(4377, 38665, 5), 18, 0x4d099a4334e450d650a430⟩,
  ⟨(4377, 38665, 6), 18, 0x20358d0d2ac61440e13282d⟩,
  ⟨(4377, 38665, 7), 18, 0xcd0342a0280922a01485a9⟩,
  ⟨(4377, 38665, 8), 18, 0xa681c2b1ac5022da459110⟩,
  ⟨(4377, 38665, 9), 18, 0x4d099a45182780d650a430⟩,
  ⟨(4380, 33048, 5), 18, 0x101534ad495a4509a704026⟩,
  ⟨(4380, 33048, 9), 18, 0x890982d305aa68a0b21ca6⟩,
  ⟨(4391, 38670, 3), 18, 0x2b024490980923609240ed⟩,
  ⟨(4391, 38670, 11), 17, 0x101ac686956581110425a9⟩,
  ⟨(4608, 25687, 1), 18, 0x1415c1623b46d3342850521⟩,
  ⟨(5164, 10100, 4), 18, 0x29685005406d0b6015b42a⟩,
  ⟨(5164, 10100, 8), 18, 0xce330e2625c168489690e1⟩,
  ⟨(5164, 10100, 9), 18, 0x2711c505120a43564580e0⟩,
  ⟨(5169, 1457, 11), 18, 0xd143ce07ae218048b810e1⟩,
  ⟨(7396, 16437, 8), 18, 0x8622cd04120401e0269827⟩
]

private theorem agPrefixPointWords1_checked :
    agPrefixPointWords1.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords2 : List CosetSolutionWord := [
  ⟨(7401, 21, 3), 17, 0x80b40d48e045020713429⟩,
  ⟨(7401, 21, 5), 18, 0x204341056a8ad325a16a48a⟩,
  ⟨(7401, 21, 9), 18, 0x1015407058e045020713429⟩,
  ⟨(8075, 28323, 2), 18, 0x10169541534a9825a1825a6⟩,
  ⟨(8075, 28323, 10), 18, 0xd4c1a80ada938d65821a1⟩,
  ⟨(8145, 29848, 5), 18, 0x10394c542daa805a350943⟩,
  ⟨(8145, 29848, 11), 18, 0xa7680c5325a7688e11a810⟩,
  ⟨(8147, 30420, 6), 18, 0x8880486818ad30501485a7⟩,
  ⟨(8517, 9529, 5), 18, 0xd228503b5615b4cd2b42b⟩,
  ⟨(8767, 7525, 8), 17, 0x601824338e169c2f0c0f1⟩,
  ⟨(9537, 20119, 3), 18, 0x10901c86122075c02709c46⟩,
  ⟨(10096, 2208, 2), 18, 0x462413059da6815634b481⟩,
  ⟨(11308, 39633, 1), 18, 0x1415c1623b46d334274c130⟩,
  ⟨(11308, 39633, 7), 18, 0x1415c1623b46d5860854130⟩,
  ⟨(11308, 39633, 10), 17, 0xa0ae0b11da36ac3058510⟩,
  ⟨(11308, 39633, 11), 18, 0x1415c1623b46d3342850510⟩
]

private theorem agPrefixPointWords2_checked :
    agPrefixPointWords2.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords3 : List CosetSolutionWord := [
  ⟨(11313, 9004, 1), 18, 0xe2228900200b24030484cd⟩,
  ⟨(11524, 30840, 0), 17, 0x4389aa1a85058c4622ca1⟩,
  ⟨(11524, 30840, 1), 18, 0x1a24090034023680e4384c1⟩,
  ⟨(11524, 30840, 2), 18, 0xcc034862b8ad09887810c1⟩,
  ⟨(11524, 30840, 3), 18, 0x861354d2181011e012b4ad⟩,
  ⟨(11524, 30840, 4), 18, 0xcc034862b8ad0adaa0c161⟩,
  ⟨(11524, 30840, 5), 18, 0x20d0a8670346d58c4822ca1⟩,
  ⟨(11524, 30840, 6), 17, 0xd120480188d2404a1a8c1⟩,
  ⟨(11524, 30840, 7), 18, 0x861114182c045160a2c050⟩,
  ⟨(11524, 30840, 8), 17, 0xe230c2329cf23cee24501⟩,
  ⟨(11524, 30840, 9), 18, 0x1a612da658ce550da3800c1⟩,
  ⟨(11524, 30840, 10), 18, 0x4d820262ac704c0c16a826⟩,
  ⟨(11524, 30840, 11), 18, 0x4d820262ac70410d009dab⟩,
  ⟨(11524, 37206, 1), 18, 0x2043c1013b4262a8301a408⟩,
  ⟨(11529, 4393, 0), 18, 0x8f0b54189c2c5356031121⟩,
  ⟨(11529, 4393, 1), 17, 0x101ac686956568501540eb⟩
]

private theorem agPrefixPointWords3_checked :
    agPrefixPointWords3.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords4 : List CosetSolutionWord := [
  ⟨(11529, 4393, 2), 18, 0x1aa2400a1400d02ca082047⟩,
  ⟨(11529, 4393, 3), 18, 0x1a781cb011c0d59430280c0⟩,
  ⟨(11529, 4393, 4), 18, 0x20358d0d2aca1404ed491a4⟩,
  ⟨(11529, 4393, 5), 18, 0x8d19cb0505a25940822461⟩,
  ⟨(11529, 4393, 6), 18, 0xcf140881c4700a60a0b521⟩,
  ⟨(11529, 4393, 7), 17, 0x101ac6869565684eb82888⟩,
  ⟨(11529, 4393, 8), 17, 0x101ac68695656850142488⟩,
  ⟨(11529, 4393, 9), 18, 0x890b4304402d1402a02c46⟩,
  ⟨(11529, 4393, 10), 18, 0xcf140881c4700a08769101⟩,
  ⟨(11529, 4393, 11), 17, 0x101ac6869565684cd425a6⟩,
  ⟨(12016, 3664, 0), 18, 0xcc1400e2a805304eb0a1a1⟩,
  ⟨(12016, 3664, 1), 18, 0x4438d0d1c16022da681c89⟩,
  ⟨(12016, 3664, 2), 18, 0x102203059027815a359c4a⟩,
  ⟨(12016, 3664, 3), 18, 0xa9680e1309636ada7810e9⟩,
  ⟨(12016, 3664, 4), 18, 0xa71ac4b29a0a0402d2c008⟩,
  ⟨(12016, 3664, 10), 18, 0xa9680e130963698884b42b⟩
]

private theorem agPrefixPointWords4_checked :
    agPrefixPointWords4.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords5 : List CosetSolutionWord := [
  ⟨(12016, 27131, 10), 18, 0x1ab22da449da60208b02201⟩,
  ⟨(13056, 5161, 3), 17, 0x45c0f04342d0414382427⟩,
  ⟨(13056, 5161, 5), 18, 0x2558ce91b607819a440502⟩,
  ⟨(13056, 5161, 9), 18, 0x1a822a0a4348768d4331100⟩,
  ⟨(13056, 38664, 2), 18, 0x2b01c8d49cad14007808e4⟩,
  ⟨(15788, 2860, 7), 18, 0x558d3022c6969da4390c4⟩,
  ⟨(15932, 8132, 0), 18, 0x860316d0a2215354e0aa07⟩,
  ⟨(15932, 8132, 2), 18, 0x860316d0a2215354e3b544⟩,
  ⟨(15932, 8132, 3), 18, 0x1415c1623b46d5860854104⟩,
  ⟨(15932, 8132, 7), 18, 0x1415c1623b46d334274c104⟩,
  ⟨(15932, 8132, 10), 18, 0x10268d012242a688e2394e3⟩,
  ⟨(16687, 10101, 0), 18, 0x48805505c0c4508c412206⟩,
  ⟨(16687, 10101, 9), 18, 0x9834290a48930c4719882⟩,
  ⟨(16696, 1460, 0), 18, 0x4d099a45182780d650a204⟩,
  ⟨(16696, 1460, 1), 18, 0x2b1360758ce0801a46a828⟩,
  ⟨(16696, 1460, 3), 18, 0x2b13607589a038d416aa06⟩
]

private theorem agPrefixPointWords5_checked :
    agPrefixPointWords5.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords6 : List CosetSolutionWord := [
  ⟨(16696, 1460, 4), 18, 0xcd0342a0280b805100a9ab⟩,
  ⟨(16696, 1460, 5), 17, 0x6ac8b2403048a0148600⟩,
  ⟨(16696, 1460, 9), 18, 0xd521a62403048a0148600⟩,
  ⟨(16696, 24233, 2), 18, 0xb06940a801a2518ad2208b⟩,
  ⟨(17540, 9524, 0), 18, 0x1e0888c07aded09db022426⟩,
  ⟨(17540, 9524, 1), 18, 0x229692076a48601a0c23526⟩,
  ⟨(17540, 9524, 2), 18, 0x8680922806024342b234f0⟩,
  ⟨(17540, 9524, 3), 18, 0xe35014440ced4408809202⟩,
  ⟨(17540, 9524, 5), 18, 0xc440e01395a60a1a90b449⟩,
  ⟨(17540, 9524, 7), 18, 0x826a9a768c2b6ac0612da5⟩,
  ⟨(19236, 20541, 0), 18, 0x20358d0d2aca6491a622a0b⟩,
  ⟨(19236, 20541, 1), 18, 0x451886699a7208c30a860⟩,
  ⟨(19236, 20541, 2), 18, 0x15009c2d305612c02a2ac6b⟩,
  ⟨(19236, 20541, 3), 18, 0xcd01c2d2b468810cd5c024⟩,
  ⟨(19236, 20541, 4), 18, 0x20238e072286a018b00a40b⟩,
  ⟨(19236, 20541, 5), 17, 0x101ac6869565684ca21e08⟩
]

private theorem agPrefixPointWords6_checked :
    agPrefixPointWords6.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords7 : List CosetSolutionWord := [
  ⟨(19236, 20541, 6), 18, 0x20129c6d490e55154138da5⟩,
  ⟨(19236, 20541, 7), 17, 0x101ac6869565684eb82889⟩,
  ⟨(19236, 20541, 8), 17, 0x101ac68695656850142489⟩,
  ⟨(19236, 20541, 9), 18, 0xcd01c2d2b4690c16d5c024⟩,
  ⟨(19236, 20541, 10), 18, 0xcd01c2d2b4688116134024⟩,
  ⟨(19236, 20541, 11), 18, 0x1a238a07228805050050205⟩,
  ⟨(19247, 24216, 5), 18, 0x4d5810082c700b6066a886⟩,
  ⟨(19247, 24216, 7), 18, 0x1e80a40862d81244277282b⟩,
  ⟨(19247, 24216, 9), 18, 0x1a8819a982c870412d511a6⟩,
  ⟨(20090, 30412, 1), 18, 0x690a60912da2385a268da4⟩,
  ⟨(20090, 30412, 2), 18, 0x10d3896d819a0804e2511a5⟩,
  ⟨(20090, 30412, 4), 18, 0x2081c0e309cb022c8d5942a⟩,
  ⟨(20090, 30412, 6), 18, 0x10411a938548688c53b462⟩,
  ⟨(20090, 30412, 11), 17, 0x712044408c2391616a20a⟩,
  ⟨(20106, 7812, 2), 18, 0x4d3056d4115068cc30c14d⟩,
  ⟨(20106, 7812, 4), 18, 0x4b0b60908d6d395401a8a7⟩
]

private theorem agPrefixPointWords7_checked :
    agPrefixPointWords7.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords8 : List CosetSolutionWord := [
  ⟨(20106, 7812, 6), 18, 0x10225a15c1a708d671340a⟩,
  ⟨(20106, 7812, 8), 18, 0x504c02a2060912c4a0b524⟩,
  ⟨(20106, 7812, 11), 18, 0x466848808d6d395401a8a7⟩,
  ⟨(20111, 22728, 0), 18, 0x86134f00ad8171c2d89224⟩,
  ⟨(20111, 22728, 1), 17, 0xd505a90b423384d029846⟩,
  ⟨(20111, 22728, 2), 18, 0x102389244b56068ce26886d⟩,
  ⟨(20111, 22728, 3), 18, 0x4d29a0059c8769c4d11501⟩,
  ⟨(20111, 22728, 4), 18, 0x1a22242d24124301301ada2⟩,
  ⟨(20111, 22728, 5), 18, 0xed08ce58240d0954280543⟩,
  ⟨(20111, 22728, 6), 17, 0x18116580c2b691614284d⟩,
  ⟨(20111, 22728, 7), 18, 0x8611141819905442a885c1⟩,
  ⟨(20111, 22728, 8), 18, 0xd011c301c0ab0b50444024⟩,
  ⟨(20111, 22728, 9), 18, 0x4d50ce368a0b685634c050⟩,
  ⟨(20111, 22728, 10), 18, 0x1a612c8848470028305152d⟩,
  ⟨(20111, 22728, 11), 18, 0x4d820262ac70410d009da6⟩,
  ⟨(20663, 29833, 8), 18, 0x1e80a408620303248a6c501⟩
]

private theorem agPrefixPointWords8_checked :
    agPrefixPointWords8.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords9 : List CosetSolutionWord := [
  ⟨(20663, 29833, 9), 18, 0x2b688660188b240e140603⟩,
  ⟨(21396, 37969, 1), 18, 0x204341003b410505a430509⟩,
  ⟨(21396, 37969, 5), 18, 0x20358d0d2ac675914d4b424⟩,
  ⟨(21396, 37969, 9), 18, 0x204341056a8a75408d2260a⟩,
  ⟨(21407, 2224, 0), 18, 0x4d820262ac70410d00aa06⟩,
  ⟨(21407, 2224, 1), 18, 0x4d820262ac704c1700aa06⟩,
  ⟨(21407, 2224, 2), 18, 0x14d08d456a00d1280768602⟩,
  ⟨(21407, 2224, 3), 18, 0xd011c301c0a6691104b424⟩,
  ⟨(21407, 2224, 4), 18, 0x86110e4699b15308a611e4⟩,
  ⟨(21407, 2224, 5), 18, 0xcc034862b8ad0988781170⟩,
  ⟨(21407, 2224, 6), 18, 0x14d334c14c1a811c8d01866⟩,
  ⟨(21407, 2224, 7), 17, 0x5805a50b4e240a0244163⟩,
  ⟨(21407, 2224, 8), 17, 0x50346a1a85058e034b563⟩,
  ⟨(21407, 2224, 9), 18, 0x20b2202d392092a08d1a604⟩,
  ⟨(21407, 2224, 10), 18, 0x204391aa305211b42a1a4a9⟩,
  ⟨(21407, 2224, 11), 18, 0x861354d22daf0bd4170581⟩
]

private theorem agPrefixPointWords9_checked :
    agPrefixPointWords9.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords10 : List CosetSolutionWord := [
  ⟨(21856, 2272, 2), 18, 0x498120d5220448d656acd0⟩,
  ⟨(21856, 2272, 4), 18, 0xe240888118465b4c16a427⟩,
  ⟨(21856, 2272, 7), 18, 0xe240888118484c0c48248a⟩,
  ⟨(23388, 20685, 2), 18, 0xc0304881343038ce13c0aa⟩,
  ⟨(23388, 20685, 8), 18, 0xc0304885308d0aa2a6a82f⟩,
  ⟨(23388, 31399, 11), 18, 0x113c56370d8182c276adab⟩,
  ⟨(23620, 5881, 9), 17, 0x25c0ed240cd408c412208⟩,
  ⟨(23620, 13005, 8), 18, 0xb40608691a1594c30b4c1⟩,
  ⟨(24028, 3455, 6), 18, 0xe038602224066c02b24170⟩,
  ⟨(24028, 3455, 7), 18, 0xcb13520434462b6021a9b0⟩,
  ⟨(24028, 3455, 9), 18, 0xcb13520434461c0f000cf0⟩,
  ⟨(25031, 15857, 8), 18, 0x14e311314848f5448d8a823⟩,
  ⟨(25802, 36779, 6), 18, 0xc0304896a810384e3810e5⟩,
  ⟨(25823, 24913, 1), 18, 0x4d5810082ca66a8860b604⟩,
  ⟨(25823, 24913, 5), 18, 0x20358d0d2ac67590f04c024⟩,
  ⟨(25823, 24913, 9), 18, 0x1015407058e045020713428⟩
]

private theorem agPrefixPointWords10_checked :
    agPrefixPointWords10.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords11 : List CosetSolutionWord := [
  ⟨(26580, 7369, 0), 18, 0x1a380a0d39202384c5515a0⟩,
  ⟨(26580, 7369, 1), 18, 0x1654056342c046852d44089⟩,
  ⟨(26580, 7369, 2), 18, 0xd3920d43561594c5834f0⟩,
  ⟨(26580, 7369, 3), 18, 0x1654056342c04685014c089⟩,
  ⟨(26580, 7369, 4), 18, 0x20129c6d580e269c07234b0⟩,
  ⟨(26580, 7369, 5), 18, 0x44b5705912808cc4128a2⟩,
  ⟨(26580, 7369, 6), 17, 0x101ac6869565684ca229a8⟩,
  ⟨(26580, 7369, 7), 18, 0x20358d0d2acad09d70510eb⟩,
  ⟨(26580, 7369, 8), 18, 0x20358d0d2aca6491a621dab⟩,
  ⟨(26580, 7369, 9), 17, 0x10094e36ac04681a039200⟩,
  ⟨(26580, 7369, 10), 18, 0x8f0b54189c2c5356031110⟩,
  ⟨(26580, 7369, 11), 18, 0x8f0b54189c2c535605b530⟩,
  ⟨(26610, 2256, 8), 18, 0x14031122589a5808e369600⟩,
  ⟨(27240, 37206, 9), 18, 0x1034029225ab815634b568⟩,
  ⟨(29850, 14993, 0), 17, 0x23408b0982822806140c1⟩,
  ⟨(29850, 14993, 9), 18, 0xcd10d6d819a0384ed11c2d⟩
]

private theorem agPrefixPointWords11_checked :
    agPrefixPointWords11.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords12 : List CosetSolutionWord := [
  ⟨(30572, 7956, 9), 18, 0x101534cd824aa09e03829aa⟩,
  ⟨(31295, 30856, 11), 18, 0x10520262356701882441a6⟩,
  ⟨(31940, 29838, 0), 18, 0xcd0342a028060b50169c2b⟩,
  ⟨(31940, 29838, 2), 18, 0xcd0342a0280b8051009e06⟩,
  ⟨(31940, 29838, 4), 18, 0x4d0ac2d5c144389640248d⟩,
  ⟨(31940, 33049, 4), 18, 0x205391a5818470916d3056d⟩,
  ⟨(32472, 19851, 5), 18, 0xc03048969c4a24047229a0⟩,
  ⟨(32472, 35436, 3), 18, 0x10080e0440a035154080606⟩,
  ⟨(32492, 9012, 2), 18, 0xe240888118465b5700a607⟩,
  ⟨(32492, 9012, 3), 18, 0x204341056a8700ae07821a6⟩,
  ⟨(32492, 9012, 4), 17, 0x2485466910d118490c164⟩,
  ⟨(32492, 9012, 10), 18, 0x888188d4350d2a8102980d⟩,
  ⟨(33468, 16686, 5), 18, 0x29685003b4100916d22130⟩,
  ⟨(33479, 40173, 0), 18, 0x20358d0d2aca6491a622a06⟩,
  ⟨(33479, 40173, 1), 18, 0xcf140881c4700a08a80504⟩,
  ⟨(33479, 40173, 2), 18, 0x1aa2400a1400d02ca08204a⟩
]

private theorem agPrefixPointWords12_checked :
    agPrefixPointWords12.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords13 : List CosetSolutionWord := [
  ⟨(33479, 40173, 3), 18, 0x1654056342c04685014c088⟩,
  ⟨(33479, 40173, 4), 18, 0x20238e072286a018b00a406⟩,
  ⟨(33479, 40173, 5), 17, 0x101ac6869565684ca21e09⟩,
  ⟨(33479, 40173, 6), 18, 0xcd01c2d2b4690c16d305b0⟩,
  ⟨(33479, 40173, 7), 18, 0x8f0b54189c2c535605b504⟩,
  ⟨(33479, 40173, 8), 18, 0x20358d0d2acad0994442428⟩,
  ⟨(33479, 40173, 9), 18, 0xcd01c2d2b468810cd305b0⟩,
  ⟨(33479, 40173, 10), 17, 0x101ac6869565685013b4eb⟩,
  ⟨(33479, 40173, 11), 17, 0x101ac68695656850132c28⟩,
  ⟨(34108, 16, 3), 17, 0x80c050595a4509a70402b⟩,
  ⟨(34108, 16, 5), 18, 0x101534ad495a4509a70402b⟩,
  ⟨(34108, 16, 9), 18, 0x890982d305aa68a0b21cab⟩,
  ⟨(34113, 16432, 11), 18, 0x2a0a5aa311a411da082027⟩,
  ⟨(34608, 35527, 4), 18, 0xc9099a340da43aa0351a0b⟩,
  ⟨(34608, 35527, 5), 18, 0xb053488224e1395a249866⟩,
  ⟨(34608, 35527, 7), 18, 0x1e0888c07aded09db02220b⟩
]

private theorem agPrefixPointWords13_checked :
    agPrefixPointWords13.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords14 : List CosetSolutionWord := [
  ⟨(34608, 35527, 9), 18, 0xb0034071a8e41206a0a600⟩,
  ⟨(37094, 28161, 0), 18, 0x1e0888c07aded09db02242b⟩,
  ⟨(37094, 28161, 5), 18, 0x676ac90334e4694e340c06⟩,
  ⟨(37094, 28161, 7), 18, 0x11051561224700a807691a2⟩,
  ⟨(37094, 28161, 9), 18, 0xe038602224066c026804cd⟩,
  ⟨(37094, 28161, 10), 18, 0xa7508cb11c0919d646a1a9⟩,
  ⟨(37094, 28161, 11), 18, 0x614c0f00ac27198a9280c3⟩,
  ⟨(37099, 4607, 5), 18, 0x505b48149c866896404128⟩,
  ⟨(37099, 4607, 10), 18, 0x1e0888c07aded534890a490⟩,
  ⟨(37100, 5160, 3), 18, 0x1a88088b1240d389b050945⟩,
  ⟨(37100, 5160, 5), 18, 0x14d305504408781545410c2⟩,
  ⟨(37100, 5160, 9), 18, 0x2b2a8034286d2400711da9⟩,
  ⟨(37884, 8872, 0), 18, 0x4d820262ac70410d00aa0b⟩,
  ⟨(37884, 8872, 1), 18, 0x20729e043954030e28699e4⟩,
  ⟨(37884, 8872, 2), 18, 0x4b0c0a75b4c03808d11142⟩,
  ⟨(37884, 8872, 3), 18, 0xad1a9a848165695416a8ad⟩
]

private theorem agPrefixPointWords14_checked :
    agPrefixPointWords14.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords15 : List CosetSolutionWord := [
  ⟨(37884, 8872, 4), 18, 0x86110e46ac25501aa0346d⟩,
  ⟨(37884, 8872, 5), 18, 0xd011c301c0a669110405b0⟩,
  ⟨(37884, 8872, 6), 18, 0x14d334c14c1a811c8d0186b⟩,
  ⟨(37884, 8872, 7), 18, 0xcc034862b8ad0988a684c4⟩,
  ⟨(37884, 8872, 8), 18, 0x86134f00982380d5014010⟩,
  ⟨(37884, 8872, 9), 18, 0x1a11ada33950a111a76c070⟩,
  ⟨(37884, 8872, 10), 18, 0x204391aa305211b42a1a4a8⟩,
  ⟨(37884, 8872, 11), 18, 0x20b2202d392092a08d1a08d⟩,
  ⟨(37895, 5887, 4), 18, 0x1a88088b12cad240ed515a4⟩,
  ⟨(37895, 5887, 9), 17, 0x101ac686956581110384eb⟩,
  ⟨(39276, 22744, 11), 18, 0x224628ed5308d5208e0c183⟩,
  ⟨(39276, 26228, 10), 18, 0x700b4296982803523300e4⟩,
  ⟨(39287, 10096, 3), 18, 0xa82a048705b03048b09a0e⟩,
  ⟨(39287, 10096, 4), 18, 0x4d5810082c666a8874c030⟩,
  ⟨(39287, 16687, 3), 18, 0xcd0342a028060b5016a886⟩,
  ⟨(39287, 16687, 4), 18, 0x444342b8052868964021a1⟩
]

private theorem agPrefixPointWords15_checked :
    agPrefixPointWords15.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords16 : List CosetSolutionWord := [
  ⟨(39287, 16687, 8), 18, 0x4d5810082ca1805a66a88b⟩,
  ⟨(39287, 16687, 11), 18, 0x2b13607589a038d4169da6⟩,
  ⟨(39294, 23016, 2), 17, 0x712044408c2504d00a087⟩,
  ⟨(39294, 23016, 4), 18, 0xe240888118465b4c16a42a⟩,
  ⟨(39294, 23016, 9), 17, 0x712044408c2390cd2202a⟩,
  ⟨(39294, 23016, 11), 18, 0x1424086602c305048b68542⟩,
  ⟨(39985, 18432, 11), 18, 0x46228e55102d12c0b20167⟩,
  ⟨(39985, 34248, 4), 18, 0x4438d0d1c1602188882886⟩,
  ⟨(39985, 34248, 5), 18, 0x4d0a02b22a01400c414166⟩,
  ⟨(39985, 34248, 6), 18, 0xcc1400e2a8055c0ca22204⟩,
  ⟨(39985, 34248, 8), 18, 0x88828701408d1a4ed58d28⟩,
  ⟨(39985, 34248, 9), 18, 0x4d0a5ab81c90480c414166⟩,
  ⟨(39985, 34248, 11), 18, 0x10225a1310276820259c6a⟩,
  ⟨(40012, 33765, 8), 18, 0x4d309501ada0801a438550⟩,
  ⟨(40012, 33765, 9), 17, 0x1581446986d2b40a23543⟩,
  ⟨(40163, 3043, 9), 18, 0x7825aa1aca60b5215c0eb⟩
]

private theorem agPrefixPointWords16_checked :
    agPrefixPointWords16.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  decide +kernel

def agPrefixPointWords : List CosetSolutionWord :=
  agPrefixPointWords0 ++
  agPrefixPointWords1 ++
  agPrefixPointWords2 ++
  agPrefixPointWords3 ++
  agPrefixPointWords4 ++
  agPrefixPointWords5 ++
  agPrefixPointWords6 ++
  agPrefixPointWords7 ++
  agPrefixPointWords8 ++
  agPrefixPointWords9 ++
  agPrefixPointWords10 ++
  agPrefixPointWords11 ++
  agPrefixPointWords12 ++
  agPrefixPointWords13 ++
  agPrefixPointWords14 ++
  agPrefixPointWords15 ++
  agPrefixPointWords16

theorem agPrefixPointWords_checked :
    agPrefixPointWords.all (CosetSolutionWord.check agPrefixUndo 18) = true := by
  simp only [agPrefixPointWords, List.all_append, Bool.and_self,
    agPrefixPointWords0_checked,
    agPrefixPointWords1_checked,
    agPrefixPointWords2_checked,
    agPrefixPointWords3_checked,
    agPrefixPointWords4_checked,
    agPrefixPointWords5_checked,
    agPrefixPointWords6_checked,
    agPrefixPointWords7_checked,
    agPrefixPointWords8_checked,
    agPrefixPointWords9_checked,
    agPrefixPointWords10_checked,
    agPrefixPointWords11_checked,
    agPrefixPointWords12_checked,
    agPrefixPointWords13_checked,
    agPrefixPointWords14_checked,
    agPrefixPointWords15_checked,
    agPrefixPointWords16_checked]

theorem agPrefixPointRows_sound (corner : Fin 40320) :
    CosetRowSound (eval action (agPrefix.map turnAt)) 18 corner
      (CosetSolutionWord.rows agPrefixPointWords corner) :=
  CosetSolutionWord.rows_sound agPrefixUndo_correct agPrefixPointWords_checked corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
