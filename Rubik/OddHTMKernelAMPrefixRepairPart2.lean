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

def amPrefixRepairWords16 : List CosetSolutionWord := [
  ⟨(17540, 9524, 9), 17, 0xc484cd1a06d21d501a1ab⟩,
  ⟨(17540, 9524, 10), 18, 0x11408cc04524505ab22e01⟩,
  ⟨(17570, 4515, 2), 18, 0x1c55156280a024354d5b430⟩,
  ⟨(17570, 4516, 1), 18, 0xc5701a068d0c09dd109c2f⟩,
  ⟨(17570, 8748, 1), 18, 0xcc0a82e430444849049110⟩,
  ⟨(17570, 8755, 2), 18, 0x1860354d428901b4f0480f0⟩,
  ⟨(17570, 26194, 0), 18, 0x4d2340c024303414d3912d⟩,
  ⟨(17570, 26194, 11), 18, 0x4d2340c01886586060b50d⟩,
  ⟨(17570, 26951, 0), 18, 0x1c6241648248629a0968160⟩,
  ⟨(17570, 26951, 8), 18, 0x1c21988a1c101484880c161⟩,
  ⟨(17594, 2726, 5), 18, 0x1cb11c09688d03b5043060a⟩,
  ⟨(17594, 2726, 6), 18, 0x4d2340c035504849030570⟩,
  ⟨(17594, 2726, 7), 18, 0x1cb11c09688d05412d591a7⟩,
  ⟨(17594, 7699, 0), 18, 0x1c702c6713404304c124145⟩,
  ⟨(17594, 7699, 2), 18, 0x6a229a0615a46c0d0584d0⟩,
  ⟨(17594, 7699, 5), 18, 0x101304c891d1218280c170⟩,
]

private theorem amPrefixRepairWords16_checked :
    amPrefixRepairWords16.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords17 : List CosetSolutionWord := [
  ⟨(17594, 7699, 10), 18, 0x6a229a060d105b4905056d⟩,
  ⟨(17596, 22729, 0), 17, 0x809806a0266c0e46a1aa⟩,
  ⟨(17596, 22729, 2), 17, 0x809806a02669c8d4354d⟩,
  ⟨(17596, 22729, 3), 17, 0x809806a0266c14182207⟩,
  ⟨(17596, 22729, 5), 17, 0x809806a5a6090f022607⟩,
  ⟨(17596, 22729, 6), 17, 0x809806a5a88054122e07⟩,
  ⟨(17596, 22729, 8), 17, 0x26912360da15c0e15050d⟩,
  ⟨(17596, 22729, 9), 17, 0x809806a02b090ed0a5aa⟩,
  ⟨(17596, 26214, 6), 17, 0x809806a5a8684cd81e07⟩,
  ⟨(17596, 26214, 10), 17, 0x8098069d7044088829b0⟩,
  ⟨(17596, 26214, 11), 17, 0x809806a026511a9829b0⟩,
  ⟨(17596, 39174, 2), 18, 0x10334ac1a8288050d3360b⟩,
  ⟨(17596, 39174, 5), 17, 0x809806a6098050d3360b⟩,
  ⟨(17596, 39174, 7), 18, 0x10334ac1a8288050d58486⟩,
  ⟨(17604, 4413, 3), 18, 0x60b4ac2ac2a0920a6a204⟩,
  ⟨(17604, 4413, 5), 18, 0x60b4ac2a0284920122204⟩,
]

private theorem amPrefixRepairWords17_checked :
    amPrefixRepairWords17.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords18 : List CosetSolutionWord := [
  ⟨(17604, 4413, 8), 18, 0x60b4ac2ac27091a76a204⟩,
  ⟨(17604, 4413, 10), 18, 0x60b4ac299a709c8d82604⟩,
  ⟨(17604, 13796, 9), 18, 0x60a04c021a1691616ada7⟩,
  ⟨(17604, 13796, 10), 17, 0x2310e401db1430cf1412e⟩,
  ⟨(17604, 13796, 11), 17, 0x11029ea609ed591503c50d⟩,
  ⟨(17610, 35451, 5), 17, 0x80982541244412459208⟩,
  ⟨(17610, 35451, 9), 17, 0x80980591a60920669a06⟩,
  ⟨(17610, 39658, 0), 17, 0x809812a8434050a69830⟩,
  ⟨(17610, 39658, 1), 18, 0x480980c0208d410cd09141⟩,
  ⟨(17610, 39658, 5), 18, 0x10130b0016045b4c13a430⟩,
  ⟨(17610, 39658, 6), 18, 0x480980c026044416d09141⟩,
  ⟨(17610, 39658, 8), 17, 0x80985800b02188669830⟩,
  ⟨(17610, 39658, 11), 18, 0x480980c02604484d0090e1⟩,
  ⟨(17615, 29440, 0), 17, 0x72aa036960513c2a02d04⟩,
  ⟨(17615, 29440, 3), 17, 0x8098240510405a131110⟩,
  ⟨(17615, 29440, 8), 17, 0x80982405104b48d59110⟩,
]

private theorem amPrefixRepairWords18_checked :
    amPrefixRepairWords18.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords19 : List CosetSolutionWord := [
  ⟨(17615, 29440, 9), 17, 0x80982405214348d59110⟩,
  ⟨(17615, 29440, 10), 18, 0x1c269143694cd0a030390c4⟩,
  ⟨(17615, 33472, 0), 18, 0x1c8502034c00622824334c1⟩,
  ⟨(17615, 33472, 9), 18, 0x1c8502034c00621c2459161⟩,
  ⟨(17856, 22413, 8), 18, 0x104b90a0ac681b0ea644e9⟩,
  ⟨(18465, 20536, 0), 18, 0x1013803395a98248b0aa04⟩,
  ⟨(18465, 20536, 4), 18, 0x1013803395a8225a60aa04⟩,
  ⟨(18465, 20536, 8), 18, 0x303c0d02220a2388e344e5⟩,
  ⟨(18465, 20536, 9), 18, 0x1c91c0ab688ed0c121825a6⟩,
  ⟨(18465, 20536, 10), 18, 0x1013803395a82202b21e04⟩,
  ⟨(18465, 20536, 11), 18, 0x1c2505a3694c181d614c024⟩,
  ⟨(18465, 26901, 2), 17, 0x2229014c0e1818ac040a2⟩,
  ⟨(18465, 26901, 8), 17, 0x10241a7205014312159183⟩,
  ⟨(18465, 28365, 0), 18, 0x6a229a0615504348a805a1⟩,
  ⟨(18465, 28365, 6), 18, 0x10130aa014d0584896a5a6⟩,
  ⟨(18465, 34864, 1), 18, 0xac02ca80354489e27128a7⟩,
]

private theorem amPrefixRepairWords19_checked :
    amPrefixRepairWords19.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords20 : List CosetSolutionWord := [
  ⟨(18465, 34864, 9), 18, 0xb13bce471da53158a29c09⟩,
  ⟨(18465, 34864, 10), 18, 0x1aa09c8f3008d825aa098ab⟩,
  ⟨(18468, 10814, 0), 18, 0x4d2246c2a5a44113050530⟩,
  ⟨(18468, 15250, 1), 18, 0xee23cea0314d78584885e0⟩,
  ⟨(18468, 15250, 3), 18, 0x4d2246c2c08a8182982dab⟩,
  ⟨(18468, 15250, 6), 17, 0x33b08c5088f09daf3c070⟩,
  ⟨(18468, 15250, 8), 18, 0xed0bcea789a0508903b070⟩,
  ⟨(18479, 1575, 3), 18, 0x60b4ac29da921da822c86⟩,
  ⟨(19228, 16568, 3), 18, 0x1aa00d4c115872b42d29c6a⟩,
  ⟨(19233, 10823, 2), 18, 0xe229dc01b0a76c047505a2⟩,
  ⟨(19233, 10823, 3), 17, 0xc03cf011e04610ef2384c⟩,
  ⟨(19233, 10823, 9), 18, 0x47804c4805a82b07033124⟩,
  ⟨(19233, 10823, 11), 18, 0x2f2442c1b405340e159209⟩,
  ⟨(19233, 15249, 0), 18, 0xec0b4ee230ef2014c3b0a2⟩,
  ⟨(19236, 20541, 0), 18, 0x4682030130090916432e08⟩,
  ⟨(19236, 20541, 5), 18, 0x1c03920581608804c4305b0⟩,
]

private theorem amPrefixRepairWords20_checked :
    amPrefixRepairWords20.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords21 : List CosetSolutionWord := [
  ⟨(19236, 20541, 6), 18, 0x1c62c0686814d0c0c1819a9⟩,
  ⟨(19236, 20541, 7), 18, 0x1c62c068680f02356d09888⟩,
  ⟨(19236, 20541, 8), 18, 0x1c62c068680f0234c46ac88⟩,
  ⟨(19236, 20541, 11), 17, 0x162e224394e8a48b81e08⟩,
  ⟨(19236, 26896, 1), 18, 0x1c56a8871a80b6c0303ada8⟩,
  ⟨(19236, 26896, 11), 18, 0x12681c3068570338c1411c5⟩,
  ⟨(19236, 27957, 2), 18, 0x1244b8a8604c3694e450146⟩,
  ⟨(19236, 27957, 6), 18, 0x6c09de47a882505e439568⟩,
  ⟨(19236, 27957, 7), 17, 0x70a8914888d819a70a468⟩,
  ⟨(19236, 28360, 0), 18, 0x3143c46725a4684d0485a1⟩,
  ⟨(19236, 28360, 9), 18, 0x2c885c03448c0aa243b530⟩,
  ⟨(19508, 22692, 1), 17, 0x80980405a16a02b69c90⟩,
  ⟨(19508, 22692, 3), 17, 0x809804b48d221a682890⟩,
  ⟨(19508, 26188, 0), 18, 0xcc38989640e1585103b4c1⟩,
  ⟨(19746, 20641, 1), 18, 0xcc0a82e4301022e0449121⟩,
  ⟨(19746, 20641, 2), 18, 0x1013c2c881a45c0ca24101⟩,
]

private theorem amPrefixRepairWords21_checked :
    amPrefixRepairWords21.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords22 : List CosetSolutionWord := [
  ⟨(19746, 20641, 4), 18, 0x3143c46612013411009170⟩,
  ⟨(19746, 20641, 6), 18, 0xad5b4282182d0302b1b504⟩,
  ⟨(19746, 20641, 9), 18, 0xcc12585614262188b09a09⟩,
  ⟨(20040, 8801, 0), 18, 0x1a90346670d01591a8684ed⟩,
  ⟨(20040, 8801, 3), 17, 0x8098224144818896a030⟩,
  ⟨(20040, 8801, 7), 17, 0x8098224144818880a430⟩,
  ⟨(20040, 8801, 10), 18, 0xee544911b424311214c150⟩,
  ⟨(20090, 30412, 0), 18, 0x1ca120aa0344448521240e3⟩,
  ⟨(20090, 30412, 1), 18, 0xc26952c185b0335300982a⟩,
  ⟨(20090, 30412, 4), 18, 0xc26952c185b05852482c87⟩,
  ⟨(20090, 30412, 7), 18, 0x8c1442e0adab8aa0a2242b⟩,
  ⟨(20090, 33897, 4), 18, 0x1c80284668104390c1491aa⟩,
  ⟨(20090, 33897, 9), 18, 0x16c3ba09715101c02569d44⟩,
  ⟨(20090, 33897, 10), 18, 0x1c802846681043917040607⟩,
  ⟨(20092, 30045, 0), 18, 0x1c758a053404b090e45b521⟩,
  ⟨(20092, 30045, 6), 18, 0x1c758a053404b090e431101⟩,
]

private theorem amPrefixRepairWords22_checked :
    amPrefixRepairWords22.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords23 : List CosetSolutionWord := [
  ⟨(20092, 38493, 0), 18, 0xeb69d2c011245c1013060b⟩,
  ⟨(20092, 38493, 3), 18, 0x1a2801c058570585a149170⟩,
  ⟨(20092, 38493, 6), 18, 0x1a2801c0584c15b48d41170⟩,
  ⟨(20092, 38493, 7), 18, 0xeb69d2c0110d591213060b⟩,
  ⟨(20092, 38493, 11), 18, 0x1a2801c0585703348d41170⟩,
  ⟨(20097, 3712, 3), 18, 0xa7890ed0b891144a621e09⟩,
  ⟨(20097, 3712, 4), 18, 0xa761c303b94c144a621e09⟩,
  ⟨(20097, 3712, 7), 18, 0x696860d0a06b0393023165⟩,
  ⟨(20097, 3712, 11), 18, 0x6a1b04d219910a8870b028⟩,
  ⟨(20097, 14489, 6), 18, 0xe3b4311c4ad0912d22824⟩,
  ⟨(20097, 14489, 7), 18, 0x12c80945501505316c02209⟩,
  ⟨(20097, 14489, 8), 18, 0x1c14c0682a5a3541443ac0d⟩,
  ⟨(20106, 2879, 0), 18, 0x3143c46740c1699ab6848d⟩,
  ⟨(20106, 2879, 2), 18, 0x1a2801c119c05334eb22030⟩,
  ⟨(20106, 2879, 4), 18, 0x2c5c44879dab805214b424⟩,
  ⟨(20106, 2879, 8), 18, 0x2c5c4487aa0b6910d43424⟩,
]

private theorem amPrefixRepairWords23_checked :
    amPrefixRepairWords23.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWordsPart2 : List CosetSolutionWord :=
  amPrefixRepairWords16 ++
  amPrefixRepairWords17 ++
  amPrefixRepairWords18 ++
  amPrefixRepairWords19 ++
  amPrefixRepairWords20 ++
  amPrefixRepairWords21 ++
  amPrefixRepairWords22 ++
  amPrefixRepairWords23

theorem amPrefixRepairWordsPart2_checked : amPrefixRepairWordsPart2.all (CosetSolutionWord.check [14, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, amPrefixRepairWordsPart2,
    amPrefixRepairWords16_checked,
    amPrefixRepairWords17_checked,
    amPrefixRepairWords18_checked,
    amPrefixRepairWords19_checked,
    amPrefixRepairWords20_checked,
    amPrefixRepairWords21_checked,
    amPrefixRepairWords22_checked,
    amPrefixRepairWords23_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
