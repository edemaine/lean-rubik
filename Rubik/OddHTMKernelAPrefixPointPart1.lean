module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for positions in the A coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixPointWords8 : List CosetSolutionWord := [
  ⟨(1388, 8523, 10), 17, 0xa040061a84d1a9a70988b⟩,
  ⟨(1388, 14823, 3), 17, 0x5388e44886d141305052d⟩,
  ⟨(1388, 14823, 8), 17, 0x225e8629c6791a45b429⟩,
  ⟨(1388, 14823, 10), 17, 0x611c8701c5031525810c0⟩,
  ⟨(1388, 22668, 0), 17, 0x24360b6288d505e181d87⟩,
  ⟨(1388, 22668, 4), 17, 0x24360b81c4a0b46721da0⟩,
  ⟨(1388, 22668, 8), 17, 0x248486711a13b8ed5062a⟩,
  ⟨(1388, 22668, 9), 17, 0x369601541a3441a909da3⟩,
  ⟨(1388, 22668, 10), 17, 0x248486611aa611a453941⟩,
  ⟨(1388, 22668, 11), 17, 0x248486611a15454d505ea⟩,
  ⟨(1440, 37969, 6), 17, 0x2440a801c6602c880c0e4⟩,
  ⟨(1447, 20521, 2), 17, 0x35093030902695aa09524⟩,
  ⟨(1447, 20521, 3), 17, 0x38605401423142868544⟩,
  ⟨(1447, 20521, 7), 17, 0x53c04901c4b1a00581c43⟩,
  ⟨(1447, 20521, 8), 17, 0x5684e57020260946810e4⟩,
  ⟨(1447, 20521, 10), 17, 0x353404480e258d0d0aa04⟩
]

private theorem aPrefixPointWords8_checked : aPrefixPointWords8.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords9 : List CosetSolutionWord := [
  ⟨(1447, 20521, 11), 17, 0xa128b01b4291c0501b504⟩,
  ⟨(1447, 26880, 3), 16, 0x31123510d0298443c101⟩,
  ⟨(1447, 26880, 7), 17, 0x62246a21a05308f0390c1⟩,
  ⟨(1447, 26880, 8), 17, 0x62246a21a053088a69941⟩,
  ⟨(1447, 26880, 10), 16, 0x490c5391301a40a82889⟩,
  ⟨(1447, 26880, 11), 17, 0x9218a7226034895050489⟩,
  ⟨(1456, 20520, 1), 17, 0x5380d04816068da708cc4⟩,
  ⟨(1456, 20520, 3), 17, 0x6221b002ca758c2622c29⟩,
  ⟨(1456, 20520, 7), 17, 0x53b444309404156d09e04⟩,
  ⟨(1456, 20520, 8), 17, 0x701c702b4262c0102b564⟩,
  ⟨(1456, 20520, 10), 17, 0x354006128082ac4382805⟩,
  ⟨(1456, 20520, 11), 17, 0x36854360a00700e981144⟩,
  ⟨(1456, 26881, 3), 15, 0x18891a886814c221e08⟩,
  ⟨(1456, 26881, 7), 16, 0x31123510d02984781c86⟩,
  ⟨(1456, 26881, 8), 17, 0x62246a21a05300f038486⟩,
  ⟨(1456, 26881, 10), 17, 0x9218a7226034815051121⟩
]

private theorem aPrefixPointWords9_checked : aPrefixPointWords9.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords10 : List CosetSolutionWord := [
  ⟨(1456, 26881, 11), 17, 0x62246a21a05308ea0aa08⟩,
  ⟨(1460, 33048, 9), 17, 0x440a801c6602c880c0e4⟩,
  ⟨(2180, 9549, 0), 17, 0x233481391a61444d03c4b⟩,
  ⟨(2180, 9549, 3), 17, 0x25b481505ab1c46d2bc66⟩,
  ⟨(2180, 9549, 7), 17, 0x8298904852480d0159850⟩,
  ⟨(2180, 9549, 10), 17, 0x8298904852480d603c0f0⟩,
  ⟨(2210, 21292, 0), 17, 0x5580c551523828d069868⟩,
  ⟨(2210, 22003, 0), 17, 0x34092338cc581d306a4ab⟩,
  ⟨(2210, 31679, 5), 17, 0x68011030a080111033530⟩,
  ⟨(2210, 31679, 6), 17, 0xd140681c1458142b82c27⟩,
  ⟨(2210, 31679, 8), 17, 0xb6a8c330da2401644c024⟩,
  ⟨(2210, 31679, 10), 17, 0x692080a48d48d0580cc3⟩,
  ⟨(2210, 31679, 11), 17, 0x692096a60440d0580cc3⟩,
  ⟨(2210, 37306, 4), 17, 0x9809704820b111704b4d0⟩,
  ⟨(2210, 37306, 7), 17, 0x26920b0988d3156381525⟩,
  ⟨(2210, 37306, 8), 17, 0x26920669a045956381525⟩
]

private theorem aPrefixPointWords10_checked : aPrefixPointWords10.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords11 : List CosetSolutionWord := [
  ⟨(2210, 37306, 9), 17, 0xd040ab2c0e380c288202a⟩,
  ⟨(2210, 37306, 11), 17, 0x869d25495a05890434024⟩,
  ⟨(2234, 3444, 2), 17, 0xa134482a8102aa0a22029⟩,
  ⟨(2234, 3444, 6), 17, 0xa134482a81029da7225a8⟩,
  ⟨(2234, 3444, 7), 15, 0x200b80d602c0280c122⟩,
  ⟨(2234, 3444, 11), 17, 0x812da14a08868cc540cc1⟩,
  ⟨(2234, 19165, 0), 17, 0x3380e4580b00356d3916d⟩,
  ⟨(2234, 19165, 2), 17, 0x2218a6128082c030485a6⟩,
  ⟨(2234, 20487, 5), 17, 0x336096a8072400a09da5⟩,
  ⟨(2234, 20487, 8), 17, 0x584887282d5122481dc7⟩,
  ⟨(2234, 20487, 9), 17, 0x58488611aa61204544e4⟩,
  ⟨(2236, 33751, 0), 17, 0xf1a9ea0c1c443d8340171⟩,
  ⟨(2236, 33751, 2), 17, 0x243510534816262a72de6⟩,
  ⟨(2236, 33751, 3), 17, 0x4c0e048ce1699aa29849⟩,
  ⟨(2236, 33751, 8), 17, 0xa08d0b025a4685403c122⟩,
  ⟨(2236, 33751, 11), 17, 0x4c0e040d4182e072ac49⟩
]

private theorem aPrefixPointWords11_checked : aPrefixPointWords11.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords12 : List CosetSolutionWord := [
  ⟨(2241, 37969, 4), 17, 0x2226013120a1a4ad1ac66⟩,
  ⟨(2241, 37969, 10), 17, 0x2219cb7118971c90585a8⟩,
  ⟨(2244, 5901, 2), 16, 0x38222681e569c700a8a7⟩,
  ⟨(2244, 5901, 6), 17, 0x111c49103c61790e45382e⟩,
  ⟨(2244, 5901, 9), 17, 0xc1354370dc153941710ed⟩,
  ⟨(2244, 5901, 10), 16, 0x144ae505c38b44d50e05⟩,
  ⟨(2244, 5901, 11), 17, 0xe035408888c229e782a24⟩,
  ⟨(2244, 8877, 0), 17, 0x553448028461988d38490⟩,
  ⟨(2244, 8877, 2), 17, 0x43b52609cab21c062b450⟩,
  ⟨(2244, 8877, 6), 17, 0x82a08d1a02b111a12188d⟩,
  ⟨(2244, 8877, 10), 17, 0x7805ab689004c00781d20⟩,
  ⟨(2244, 8877, 11), 17, 0x48114050d302194449050⟩,
  ⟨(2244, 20132, 2), 17, 0x680ce1540ad490090adab⟩,
  ⟨(2244, 20132, 3), 17, 0x45c0a82ada34348d23470⟩,
  ⟨(2244, 20132, 4), 17, 0x2245614c5278a9b10b0c1⟩,
  ⟨(2244, 20132, 5), 17, 0x269d85705836048b69141⟩
]

private theorem aPrefixPointWords12_checked : aPrefixPointWords12.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords13 : List CosetSolutionWord := [
  ⟨(2244, 20132, 8), 17, 0x240ef1c42f2bd2481961⟩,
  ⟨(2244, 20132, 11), 17, 0x680ce1540ad49008819ab⟩,
  ⟨(2244, 33744, 6), 17, 0x33896d4010a0286780161⟩,
  ⟨(2244, 33744, 7), 17, 0x4914e43d44411a78ad89⟩,
  ⟨(2244, 33744, 9), 17, 0x4914e4bce1485aa89989⟩,
  ⟨(2244, 37968, 0), 17, 0xa81164534ad0a43030560⟩,
  ⟨(2244, 37968, 7), 17, 0x24352d591cb79e2972429⟩,
  ⟨(2244, 37968, 9), 17, 0x92a8cd2b50258dab6a08a⟩,
  ⟨(2244, 37968, 10), 17, 0x51208834901a4b011807⟩,
  ⟨(2244, 37968, 11), 17, 0x669105680cd0b4890ac70⟩,
  ⟨(2250, 14771, 4), 17, 0x4b606605a7605a13b8e4⟩,
  ⟨(2250, 14771, 6), 17, 0x3048b040876c0500c143⟩,
  ⟨(2250, 14771, 9), 17, 0x4048b61c2d2454d0b944⟩,
  ⟨(2250, 21821, 0), 17, 0xb29a0821ca911a092188d⟩,
  ⟨(2250, 21821, 1), 17, 0x72a8ad4010d3c026240a8⟩,
  ⟨(2250, 21821, 2), 17, 0x22246901c4b1c030305a9⟩
]

private theorem aPrefixPointWords13_checked : aPrefixPointWords13.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords14 : List CosetSolutionWord := [
  ⟨(2250, 21821, 8), 17, 0x2225c88a9e6706015c089⟩,
  ⟨(2250, 21821, 10), 17, 0x5800e411c4980d6d40208⟩,
  ⟨(2250, 36632, 5), 17, 0xc1314d1280c5c54e21c2e⟩,
  ⟨(2250, 36632, 7), 17, 0x650500800e030602500f0⟩,
  ⟨(2250, 36632, 8), 17, 0xa6ac6d38da3340e5440d0⟩,
  ⟨(2250, 36632, 10), 17, 0x981c8882caa040a603547⟩,
  ⟨(2250, 39628, 2), 17, 0x3828701a86b11c701ac26⟩,
  ⟨(2250, 39628, 5), 17, 0xb11c906a9a5414d05b52d⟩,
  ⟨(2250, 39628, 6), 17, 0x2a8ad2984a1c00a8202b⟩,
  ⟨(2250, 39628, 7), 16, 0x516058204d2242a6a068⟩,
  ⟨(2250, 39628, 10), 17, 0xb134e483545415643352d⟩,
  ⟨(2250, 39628, 11), 17, 0x10510e0381ab834c450200⟩,
  ⟨(2472, 8748, 2), 17, 0xe0404c19e05025a60ae0a⟩,
  ⟨(2472, 8750, 3), 17, 0x68244b1346919170584f0⟩,
  ⟨(2472, 8750, 9), 17, 0xb1a1a06a0a9028245c0eb⟩,
  ⟨(2472, 8750, 10), 17, 0x61a600824a802824590eb⟩
]

private theorem aPrefixPointWords14_checked : aPrefixPointWords14.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords15 : List CosetSolutionWord := [
  ⟨(2472, 14268, 3), 17, 0xc48d82689a55b94c390f0⟩,
  ⟨(2472, 18946, 0), 17, 0x981808034a61a206510ed⟩,
  ⟨(2472, 20571, 1), 17, 0x869da26920d340ed298a7⟩,
  ⟨(2472, 20571, 5), 17, 0x53a8092c0460242482da9⟩,
  ⟨(2472, 20571, 7), 17, 0x5808ac240ec404896a82e⟩,
  ⟨(2472, 20571, 9), 17, 0xa281a38092d12e082b50a⟩,
  ⟨(2472, 20571, 10), 17, 0x982a028120d5b5502aca7⟩,
  ⟨(2472, 20571, 11), 17, 0xb140455b560401a0689a3⟩,
  ⟨(2472, 26947, 1), 17, 0xd51161218470c0ad3c027⟩,
  ⟨(2472, 26947, 2), 17, 0x669da081d444b55012447⟩,
  ⟨(2472, 26947, 3), 17, 0x26a1a82220a0952038963⟩,
  ⟨(2472, 26947, 4), 16, 0x334ed040275b4ed1a46a⟩,
  ⟨(2472, 26947, 5), 17, 0xd51161218470c0ad5348a⟩,
  ⟨(2472, 26947, 6), 17, 0x10390c122c4a0b4b03c08a⟩,
  ⟨(2472, 26947, 7), 17, 0x2820896a2072010550cc2⟩,
  ⟨(2472, 26947, 8), 17, 0x282609225aa2010550cc2⟩
]

private theorem aPrefixPointWords15_checked : aPrefixPointWords15.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart1 : List CosetSolutionWord :=
  aPrefixPointWords8 ++
  aPrefixPointWords9 ++
  aPrefixPointWords10 ++
  aPrefixPointWords11 ++
  aPrefixPointWords12 ++
  aPrefixPointWords13 ++
  aPrefixPointWords14 ++
  aPrefixPointWords15

theorem aPrefixPointWordsPart1_checked : aPrefixPointWordsPart1.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart1,
    aPrefixPointWords8_checked,
    aPrefixPointWords9_checked,
    aPrefixPointWords10_checked,
    aPrefixPointWords11_checked,
    aPrefixPointWords12_checked,
    aPrefixPointWords13_checked,
    aPrefixPointWords14_checked,
    aPrefixPointWords15_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
