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

def ahPrefixRepairWords16 : List CosetSolutionWord := [
  ⟨(17540, 9524, 9), 18, 0x275914269a09684e1410c4⟩,
  ⟨(17540, 9524, 10), 18, 0xe268d44808c40ac8a688ed⟩,
  ⟨(17570, 4515, 2), 18, 0xc5388c5510e48052434026⟩,
  ⟨(17570, 4516, 1), 18, 0xc080d650b4868208b81c2d⟩,
  ⟨(17570, 8748, 1), 18, 0x1033810509c2d818866c029⟩,
  ⟨(17570, 8755, 2), 18, 0x27484e281a044060431124⟩,
  ⟨(17570, 26194, 0), 18, 0xc550cc2684872260b69a07⟩,
  ⟨(17570, 26194, 11), 18, 0xc0688c021c2b0b4902242b⟩,
  ⟨(17570, 26951, 0), 18, 0xc0688c0540866988b6920a⟩,
  ⟨(17570, 26951, 8), 18, 0xc0688c03b4268182b805a7⟩,
  ⟨(17594, 2726, 5), 18, 0x8810da36a5ab09c8d34170⟩,
  ⟨(17594, 2726, 6), 18, 0xc5388c53910182a044c164⟩,
  ⟨(17594, 2726, 7), 18, 0xc550cc2225a72412d3402d⟩,
  ⟨(17594, 7699, 0), 18, 0xc0688c06860669c8d340ca⟩,
  ⟨(17594, 7699, 2), 18, 0xc0688c06860821daa819a8⟩,
  ⟨(17594, 7699, 5), 18, 0xc0688c06860822a0782c29⟩,
]

private theorem ahPrefixRepairWords16_checked :
    ahPrefixRepairWords16.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords17 : List CosetSolutionWord := [
  ⟨(17594, 7699, 10), 18, 0xc5388c2388aa0982824170⟩,
  ⟨(17596, 22729, 0), 18, 0x4d09ca921ca76a88b0a08d⟩,
  ⟨(17596, 22729, 2), 18, 0xc5388c35c08a091ab21a01⟩,
  ⟨(17596, 22729, 3), 18, 0xc1589b059c4d0360a01146⟩,
  ⟨(17596, 22729, 5), 18, 0x20a7a5ab88ccd81124410ed⟩,
  ⟨(17596, 22729, 6), 18, 0xa76920368924825a1690cd⟩,
  ⟨(17596, 22729, 8), 18, 0xb00b54368924825a1690cd⟩,
  ⟨(17596, 22729, 9), 18, 0xc0688c24412d386092408d⟩,
  ⟨(17596, 26214, 6), 18, 0x103914338d048048882601⟩,
  ⟨(17596, 26214, 10), 18, 0x1b0488e0494e90b4cd24086⟩,
  ⟨(17596, 26214, 11), 18, 0xc0688c24850d386090c090⟩,
  ⟨(17596, 39174, 2), 18, 0x1a7488cb2400d3c02880502⟩,
  ⟨(17596, 39174, 5), 18, 0xc550cc081110591016ae0b⟩,
  ⟨(17596, 39174, 7), 18, 0x14242c06481a150ce153409⟩,
  ⟨(17604, 4413, 3), 18, 0x102280d11924592096a090⟩,
  ⟨(17604, 4413, 5), 18, 0xc0688c282c302352d2260a⟩,
]

private theorem ahPrefixRepairWords17_checked :
    ahPrefixRepairWords17.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords18 : List CosetSolutionWord := [
  ⟨(17604, 4413, 8), 18, 0x27591404060b2202981144⟩,
  ⟨(17604, 4413, 10), 18, 0xc0688c26c02b69a015b4e1⟩,
  ⟨(17604, 13796, 9), 18, 0xc080d630c124404c4385a1⟩,
  ⟨(17604, 13796, 10), 18, 0xc0688c280524485a969144⟩,
  ⟨(17604, 13796, 11), 18, 0xc080d6343429091a13c130⟩,
  ⟨(17610, 35451, 5), 18, 0xc550cc0512045c10a0ac90⟩,
  ⟨(17610, 35451, 9), 18, 0xc550cc068564405245b488⟩,
  ⟨(17610, 39658, 0), 18, 0xc0688c0305a74b4e981201⟩,
  ⟨(17610, 39658, 1), 18, 0xc0688c0305a60ac3042e01⟩,
  ⟨(17610, 39658, 5), 18, 0xc0688c03a5a45850a81201⟩,
  ⟨(17610, 39658, 6), 18, 0xc0688c03050b09a0b81201⟩,
  ⟨(17610, 39658, 8), 18, 0xc0688c0428905b4e981201⟩,
  ⟨(17610, 39658, 11), 18, 0xc0688c03050b0ac8681201⟩,
  ⟨(17615, 29440, 0), 17, 0x4410e0804c134124590e1⟩,
  ⟨(17615, 29440, 3), 18, 0xc0688c0334290c12138604⟩,
  ⟨(17615, 29440, 8), 18, 0xc080d633b60921e014b510⟩,
]

private theorem ahPrefixRepairWords18_checked :
    ahPrefixRepairWords18.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords19 : List CosetSolutionWord := [
  ⟨(17615, 29440, 9), 17, 0x4410e0804c13410d310e1⟩,
  ⟨(17615, 29440, 10), 17, 0x4410e0804c15912d310e1⟩,
  ⟨(17615, 33472, 0), 17, 0x1584e080510490cd49141⟩,
  ⟨(17615, 33472, 9), 17, 0x1584e080510434c1404e1⟩,
  ⟨(17856, 22413, 8), 18, 0xc550cc06850d4412482607⟩,
  ⟨(18465, 20536, 0), 18, 0x1009c6b21c6132c8b82c2d⟩,
  ⟨(18465, 20536, 4), 18, 0x1aa62e097150d811643114d⟩,
  ⟨(18465, 20536, 8), 18, 0x10280100584d05120b0c02d⟩,
  ⟨(18465, 20536, 9), 18, 0x1aa62e0971521241705914d⟩,
  ⟨(18465, 20536, 10), 18, 0x10338105405aa6c0880a204⟩,
  ⟨(18465, 20536, 11), 18, 0x1028010058564534860c02d⟩,
  ⟨(18465, 26901, 2), 18, 0xb0ac0b11d22434cb0b4c1⟩,
  ⟨(18465, 26901, 8), 18, 0x10280100584d05120b24030⟩,
  ⟨(18465, 28365, 0), 18, 0x781203394c46adab2342d⟩,
  ⟨(18465, 28365, 6), 18, 0x102280d0402b2220b805a7⟩,
  ⟨(18465, 34864, 1), 18, 0x105391ab698291984a0ac6a⟩,
]

private theorem ahPrefixRepairWords19_checked :
    ahPrefixRepairWords19.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords20 : List CosetSolutionWord := [
  ⟨(18465, 34864, 9), 18, 0x10351502690cd434d022428⟩,
  ⟨(18465, 34864, 10), 18, 0x1009ca72ac266853034089⟩,
  ⟨(18468, 10814, 0), 18, 0x2759142591500c02981828⟩,
  ⟨(18468, 15250, 1), 17, 0x1484e0684cd3412d33550⟩,
  ⟨(18468, 15250, 3), 17, 0x1484e0684cd59110340f0⟩,
  ⟨(18468, 15250, 6), 17, 0x1484e0684cd591215c0f0⟩,
  ⟨(18468, 15250, 8), 17, 0x1484e0685615b5045b550⟩,
  ⟨(18479, 1575, 3), 18, 0x10351502304d00ae0b22027⟩,
  ⟨(19228, 16568, 3), 18, 0x103381030b606534e46ac86⟩,
  ⟨(19233, 10823, 2), 17, 0x4310e26852d4c0cd4b4f0⟩,
  ⟨(19233, 10823, 3), 17, 0x4310e26852d411704c150⟩,
  ⟨(19233, 10823, 9), 17, 0x4310e268501491704c150⟩,
  ⟨(19233, 10823, 11), 17, 0x4310e26850143564434f0⟩,
  ⟨(19233, 15249, 0), 18, 0xc080d633051009d7033561⟩,
  ⟨(19236, 20541, 0), 18, 0x4d09c4d1242b6a427690e4⟩,
  ⟨(19236, 20541, 5), 18, 0x7240a72b5414048d22608⟩,
]

private theorem ahPrefixRepairWords20_checked :
    ahPrefixRepairWords20.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords21 : List CosetSolutionWord := [
  ⟨(19236, 20541, 6), 18, 0x4d09c4d1220b0a02781141⟩,
  ⟨(19236, 20541, 7), 18, 0x4d09c4d1242622027690e4⟩,
  ⟨(19236, 20541, 8), 18, 0x1009ca72a2013b52169208⟩,
  ⟨(19236, 20541, 11), 18, 0x7240a72b5414048d22089⟩,
  ⟨(19236, 26896, 1), 18, 0x470c06a2b4f0491a86a204⟩,
  ⟨(19236, 26896, 11), 18, 0x205511a30a9a05903022429⟩,
  ⟨(19236, 27957, 2), 17, 0x1019d202220043510494e5⟩,
  ⟨(19236, 27957, 6), 18, 0x12d040ed0b4b02a5050a4a2⟩,
  ⟨(19236, 27957, 7), 18, 0x12d2288a0402b1207002505⟩,
  ⟨(19236, 28360, 0), 18, 0x70b40d119b0386080a601⟩,
  ⟨(19236, 28360, 9), 18, 0x70b40d119b0386096a201⟩,
  ⟨(19508, 22692, 1), 18, 0xc0688c2684cd4c08b6aa07⟩,
  ⟨(19508, 22692, 3), 18, 0xc0688c268561491a66aa07⟩,
  ⟨(19508, 26188, 0), 18, 0xc0688c03860b0c1214c14d⟩,
  ⟨(19746, 20641, 1), 18, 0xc550cc0584c4504c469c2d⟩,
  ⟨(19746, 20641, 2), 18, 0xc550cc033564504c469c2d⟩,
]

private theorem ahPrefixRepairWords21_checked :
    ahPrefixRepairWords21.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords22 : List CosetSolutionWord := [
  ⟨(19746, 20641, 4), 18, 0xc550cc0334cd81e0b0c14d⟩,
  ⟨(19746, 20641, 6), 18, 0xc550cc0584c4390c18282d⟩,
  ⟨(19746, 20641, 9), 18, 0xc550cc0334d03c1618282d⟩,
  ⟨(20040, 8801, 0), 18, 0xc5388c54410921a04690cd⟩,
  ⟨(20040, 8801, 3), 18, 0xc5388c53350181e0a0b52d⟩,
  ⟨(20040, 8801, 7), 18, 0xc5388c53352d0c0e15110d⟩,
  ⟨(20040, 8801, 10), 18, 0xc5388c53352d0a8876910d⟩,
  ⟨(20090, 30412, 0), 18, 0x3011c07234ad441ab229a3⟩,
  ⟨(20090, 30412, 1), 18, 0x2b015a58182b685445c12d⟩,
  ⟨(20090, 30412, 4), 18, 0x2b015a582e0b0c0f05850d⟩,
  ⟨(20090, 30412, 7), 18, 0x2b015a581826234ed3412d⟩,
  ⟨(20090, 33897, 4), 18, 0xc550cc2685a66ada822da9⟩,
  ⟨(20090, 33897, 9), 18, 0x102801003b428810ca21a0a⟩,
  ⟨(20090, 33897, 10), 18, 0xc550cc2685ab099a822da9⟩,
  ⟨(20092, 30045, 0), 17, 0x4410e2804c134124590e1⟩,
  ⟨(20092, 30045, 6), 17, 0x4410e2804c13410d310e1⟩,
]

private theorem ahPrefixRepairWords22_checked :
    ahPrefixRepairWords22.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords23 : List CosetSolutionWord := [
  ⟨(20092, 38493, 0), 17, 0x1584e280510490cd49141⟩,
  ⟨(20092, 38493, 3), 18, 0xc5388c5804d0404e43c161⟩,
  ⟨(20092, 38493, 6), 17, 0x1584e280510434c1404e1⟩,
  ⟨(20092, 38493, 7), 17, 0x1584e280521410cd49141⟩,
  ⟨(20092, 38493, 11), 18, 0xc5388c5804d04054154161⟩,
  ⟨(20097, 3712, 3), 18, 0xc0688c2806060ac2769e09⟩,
  ⟨(20097, 3712, 4), 18, 0xc0688c280606099a721c28⟩,
  ⟨(20097, 3712, 7), 18, 0xc0688c280606099aa0a828⟩,
  ⟨(20097, 3712, 11), 18, 0xc0688c28060b82e0a21c28⟩,
  ⟨(20097, 14489, 6), 18, 0xc550cc0411a721a086a026⟩,
  ⟨(20097, 14489, 7), 18, 0xc550cc04c08782e09221ab⟩,
  ⟨(20097, 14489, 8), 18, 0xc550cc0411a721a086a5ab⟩,
  ⟨(20106, 2879, 0), 18, 0x860a86711501591504c170⟩,
  ⟨(20106, 2879, 2), 18, 0x860a867115013414144170⟩,
  ⟨(20106, 2879, 4), 18, 0x4d4360b81cad034e580e02⟩,
  ⟨(20106, 2879, 8), 18, 0xc030960488c13057021830⟩,
]

private theorem ahPrefixRepairWords23_checked :
    ahPrefixRepairWords23.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWordsPart2 : List CosetSolutionWord :=
  ahPrefixRepairWords16 ++
  ahPrefixRepairWords17 ++
  ahPrefixRepairWords18 ++
  ahPrefixRepairWords19 ++
  ahPrefixRepairWords20 ++
  ahPrefixRepairWords21 ++
  ahPrefixRepairWords22 ++
  ahPrefixRepairWords23

theorem ahPrefixRepairWordsPart2_checked : ahPrefixRepairWordsPart2.all (CosetSolutionWord.check [7, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, ahPrefixRepairWordsPart2,
    ahPrefixRepairWords16_checked,
    ahPrefixRepairWords17_checked,
    ahPrefixRepairWords18_checked,
    ahPrefixRepairWords19_checked,
    ahPrefixRepairWords20_checked,
    ahPrefixRepairWords21_checked,
    ahPrefixRepairWords22_checked,
    ahPrefixRepairWords23_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
