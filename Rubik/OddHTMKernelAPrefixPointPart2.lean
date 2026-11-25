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

def aPrefixPointWords16 : List CosetSolutionWord := [
  ⟨(2472, 26947, 9), 16, 0x5c1500342a341501a06a⟩,
  ⟨(2472, 26947, 10), 17, 0x10390c122c4a0b4b053427⟩,
  ⟨(2472, 26947, 11), 17, 0x929850415301c044690c4⟩,
  ⟨(2472, 28339, 0), 17, 0x80344609543119a80c130⟩,
  ⟨(2472, 28339, 2), 17, 0xd38521220070b4705348a⟩,
  ⟨(2472, 28339, 3), 17, 0x6119ab811705012401a0b⟩,
  ⟨(2472, 28339, 9), 17, 0xd385612184d511456aa0a⟩,
  ⟨(2748, 19234, 5), 17, 0x90184d580d050486240aa⟩,
  ⟨(2748, 19234, 7), 17, 0x91b524394c44816d4a1a9⟩,
  ⟨(2852, 25806, 0), 17, 0x6021a068d63589a368145⟩,
  ⟨(2852, 25806, 1), 17, 0x2411a9205a66c5310b8ce⟩,
  ⟨(2852, 25806, 3), 17, 0x8184cd22ced581658348a⟩,
  ⟨(2852, 25806, 4), 17, 0x24c0898348b6c5310b8ce⟩,
  ⟨(2852, 25806, 5), 17, 0x6a981804ee4102981c2e⟩,
  ⟨(2852, 25806, 6), 17, 0x9034c35b408112096c130⟩,
  ⟨(2852, 25806, 8), 17, 0x24c088205a66c5310b8ce⟩
]

private theorem aPrefixPointWords16_checked : aPrefixPointWords16.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords17 : List CosetSolutionWord := [
  ⟨(2852, 25806, 9), 17, 0x244028834266c5112396e⟩,
  ⟨(2852, 25806, 10), 17, 0x113b5426c1457898b8282c⟩,
  ⟨(2852, 25806, 11), 17, 0x244029205ab6c5112396e⟩,
  ⟨(2985, 38665, 0), 17, 0x25b5433014482607124ab⟩,
  ⟨(2985, 38665, 5), 17, 0x340cd3b48172dea62628⟩,
  ⟨(2985, 38665, 11), 17, 0x45c105699b00404a11161⟩,
  ⟨(3636, 33744, 0), 17, 0x434e5488e481a0a01868⟩,
  ⟨(3636, 33744, 4), 17, 0x2340cd3b48172dea62628⟩,
  ⟨(3636, 33744, 8), 17, 0x4441636a5b01400701101⟩,
  ⟨(4320, 8824, 0), 17, 0x33481391a61444d03c4b⟩,
  ⟨(4320, 8824, 1), 17, 0x140e01395a60a1a90b449⟩,
  ⟨(4320, 8824, 2), 17, 0x26a9848114f5b60669c2f⟩,
  ⟨(4320, 8824, 3), 17, 0x5b481505ab1c46d2bc66⟩,
  ⟨(4320, 8824, 4), 17, 0x33481386086098470186⟩,
  ⟨(4320, 8824, 5), 17, 0x148d44534061a209690c1⟩,
  ⟨(4320, 8824, 6), 17, 0x268144680d06ac87800ed⟩
]

private theorem aPrefixPointWords17_checked : aPrefixPointWords17.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords18 : List CosetSolutionWord := [
  ⟨(4320, 8824, 7), 17, 0x311b05348b781e4889eb⟩,
  ⟨(4320, 8824, 8), 17, 0x5b481512080381013006⟩,
  ⟨(4370, 14048, 4), 17, 0x23048b01e04815b050603⟩,
  ⟨(4370, 14048, 6), 17, 0x24048b61c2d2454d0b944⟩,
  ⟨(4370, 14048, 11), 17, 0x24048b61c2d391e48298a⟩,
  ⟨(4370, 21794, 0), 17, 0x55094440c501350d5110d⟩,
  ⟨(4370, 21794, 1), 17, 0x55094440c50134c1540cd⟩,
  ⟨(4370, 33867, 1), 17, 0x70340b19c5019e0722c26⟩,
  ⟨(4370, 33867, 8), 17, 0x72b4a6040101342921c89⟩,
  ⟨(4370, 33867, 9), 17, 0x70340b19c501a9aa219ab⟩,
  ⟨(4370, 33867, 10), 17, 0xb12205308ad4402968600⟩,
  ⟨(4377, 5896, 1), 16, 0x509e068a236a8b009c6a⟩,
  ⟨(4377, 5896, 6), 17, 0xe034e5615813b0e16114d⟩,
  ⟨(4377, 5896, 7), 16, 0x44ae505c38b44d50e05⟩,
  ⟨(4377, 5896, 8), 17, 0xc134e27808e21e2a81de4⟩,
  ⟨(4377, 5896, 9), 17, 0xf2bc8f144a1891443b02c⟩
]

private theorem aPrefixPointWords18_checked : aPrefixPointWords18.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords19 : List CosetSolutionWord := [
  ⟨(4377, 9568, 0), 17, 0x33c0a61a8a80209009150⟩,
  ⟨(4377, 9568, 1), 17, 0x4534c90a868228491b410⟩,
  ⟨(4377, 9568, 7), 17, 0xa805a8681623404a828c2⟩,
  ⟨(4377, 9568, 8), 17, 0x4810e2394d021d2431010⟩,
  ⟨(4377, 9568, 9), 17, 0xb1ac8d2ac28011a12248d⟩,
  ⟨(4377, 19313, 1), 17, 0xb6950d589a81a1a86a090⟩,
  ⟨(4377, 19313, 3), 17, 0x44406b1a1a55b48d234b0⟩,
  ⟨(4377, 19313, 4), 17, 0x53b4490286b1360882890⟩,
  ⟨(4377, 19313, 5), 17, 0x23d0133cca79daf0b921⟩,
  ⟨(4377, 19313, 8), 17, 0x9815413c06d3104b825a8⟩,
  ⟨(4377, 19313, 11), 17, 0x2241512bc311c4c482501⟩,
  ⟨(4377, 33049, 0), 17, 0x7811043b46d0983048502⟩,
  ⟨(4377, 33049, 6), 17, 0x619d2d1b560415a86ac87⟩,
  ⟨(4377, 33049, 7), 17, 0x251208834901a4b011807⟩,
  ⟨(4377, 33049, 8), 17, 0x96916368901805a6824b0⟩,
  ⟨(4377, 33049, 10), 17, 0x5b4cd411888a9e661826⟩
]

private theorem aPrefixPointWords19_checked : aPrefixPointWords19.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords20 : List CosetSolutionWord := [
  ⟨(4377, 38665, 6), 17, 0x2310ec34541305a77a5c6⟩,
  ⟨(4377, 38665, 9), 17, 0x55010d5896711caa80901⟩,
  ⟨(4377, 38665, 10), 17, 0x2310ec5c4e4591aa7a1c6⟩,
  ⟨(4380, 33048, 5), 17, 0x21a01492072986d2a0a9⟩,
  ⟨(4380, 33048, 7), 17, 0x22588611c662890405ab⟩,
  ⟨(4386, 3595, 1), 17, 0xf4454153cd1125a75b4cd⟩,
  ⟨(4386, 3595, 4), 17, 0x80289069da358d30434cd⟩,
  ⟨(4386, 3595, 7), 17, 0xf4454153cd10052d4116d⟩,
  ⟨(4386, 3595, 8), 17, 0x1039142509a88352438a02⟩,
  ⟨(4386, 3595, 9), 17, 0x219c6d1a4072c04782c28⟩,
  ⟨(4386, 3595, 10), 16, 0x38e0382c0d218276acab⟩,
  ⟨(4386, 13671, 4), 17, 0xe038ed01c4e43cec2282c⟩,
  ⟨(4386, 13671, 7), 17, 0x68288b8206714069134ea⟩,
  ⟨(4386, 13671, 10), 17, 0x938562809424860038950⟩,
  ⟨(4386, 13671, 11), 17, 0x76a0ad515a54c1435c130⟩,
  ⟨(4386, 19914, 0), 17, 0x81a60b22866026062248d⟩
]

private theorem aPrefixPointWords20_checked : aPrefixPointWords20.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords21 : List CosetSolutionWord := [
  ⟨(4386, 19914, 1), 17, 0x55014159410035213c12d⟩,
  ⟨(4386, 19914, 2), 17, 0x1013470595a141141818a6⟩,
  ⟨(4386, 19914, 7), 17, 0x380944028068150d58a0b⟩,
  ⟨(4386, 19914, 11), 17, 0x2198b79e296060144086⟩,
  ⟨(4386, 20518, 5), 17, 0x233609705aa705a153144⟩,
  ⟨(4386, 20518, 6), 17, 0x258488611aa61204544e4⟩,
  ⟨(4386, 20518, 9), 17, 0x243609040876c06d23543⟩,
  ⟨(4391, 38670, 0), 17, 0x1129e270c1845c5c55890f⟩,
  ⟨(4391, 38670, 1), 17, 0x5b5703b481719e762229⟩,
  ⟨(4391, 38670, 3), 17, 0x234142315416a5a71a406⟩,
  ⟨(4391, 38670, 8), 17, 0x234142594e18220a1a006⟩,
  ⟨(4391, 38670, 11), 17, 0x70950b119a4684e2540c0⟩,
  ⟨(4410, 21291, 0), 17, 0xb6a9a8801436a4862b564⟩,
  ⟨(4410, 21291, 9), 17, 0xd040ab11c4a2c08909824⟩,
  ⟨(4410, 21996, 0), 17, 0x869dab808e5698891b504⟩,
  ⟨(4410, 21996, 6), 17, 0xd14068028071c0860a424⟩
]

private theorem aPrefixPointWords21_checked : aPrefixPointWords21.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords22 : List CosetSolutionWord := [
  ⟨(4608, 25687, 1), 17, 0x81a024394c140170099a8⟩,
  ⟨(4608, 25687, 2), 17, 0x411a9205a66c5310b8ce⟩,
  ⟨(4608, 25687, 3), 17, 0x72b4a719c481287011a09⟩,
  ⟨(4608, 25687, 4), 17, 0x269de46914c4b60881c2c⟩,
  ⟨(4608, 25687, 8), 17, 0x44029205ab6c5112396e⟩,
  ⟨(4608, 25687, 10), 17, 0xd51510328291c12440609⟩,
  ⟨(4608, 25687, 11), 17, 0x4c088205a66c5310b8ce⟩,
  ⟨(4988, 9451, 0), 17, 0x1314e4540690117034170⟩,
  ⟨(4988, 9451, 8), 17, 0x1595443b4680116158570⟩,
  ⟨(4988, 19641, 7), 17, 0x82ada26ac6612824434d0⟩,
  ⟨(4988, 20572, 0), 17, 0x2238d009dcb89dc70c52e⟩,
  ⟨(4988, 20572, 1), 17, 0x102a1a14b4692208d30903⟩,
  ⟨(4988, 20572, 2), 17, 0x62a82d4b4e3481a123487⟩,
  ⟨(4988, 20572, 5), 17, 0x43052d49c8d1ac471402b⟩,
  ⟨(4988, 20572, 6), 17, 0x62aa06804e3481a123487⟩,
  ⟨(4988, 20572, 7), 17, 0xb29c3044143401a123487⟩
]

private theorem aPrefixPointWords22_checked : aPrefixPointWords22.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords23 : List CosetSolutionWord := [
  ⟨(4988, 20572, 8), 16, 0x224ad388e5588ed2184d⟩,
  ⟨(4988, 20572, 9), 17, 0x23b5eb7218a6408f5b10f⟩,
  ⟨(4988, 20572, 10), 17, 0xd505306a007240117122c⟩,
  ⟨(4988, 32361, 3), 17, 0x7690cd2b42a1416430486⟩,
  ⟨(4988, 32361, 6), 17, 0x8140ed522015156581e07⟩,
  ⟨(5164, 10100, 1), 17, 0x5b5703b481719e762228⟩,
  ⟨(5164, 10100, 3), 17, 0x24c0e048ce1699aa29848⟩,
  ⟨(5164, 10100, 7), 17, 0x310cd53481719e762228⟩,
  ⟨(5164, 10100, 11), 17, 0x238608206047a22472d87⟩,
  ⟨(5169, 1457, 1), 17, 0x2590c13860d12c6a024a8⟩,
  ⟨(5169, 1457, 3), 17, 0x5b4e2594e18220a1a006⟩,
  ⟨(5169, 1457, 7), 17, 0x2340cd540817adca8a589⟩,
  ⟨(5169, 1457, 8), 17, 0x385a6205a4619c48a5e7⟩,
  ⟨(5171, 9336, 3), 17, 0x2304cd304a8134e150163⟩,
  ⟨(5171, 9337, 0), 17, 0x1058e05140e05940823545⟩,
  ⟨(5171, 9337, 2), 17, 0xd14068028071c08b825b0⟩
]

private theorem aPrefixPointWords23_checked : aPrefixPointWords23.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart2 : List CosetSolutionWord :=
  aPrefixPointWords16 ++
  aPrefixPointWords17 ++
  aPrefixPointWords18 ++
  aPrefixPointWords19 ++
  aPrefixPointWords20 ++
  aPrefixPointWords21 ++
  aPrefixPointWords22 ++
  aPrefixPointWords23

theorem aPrefixPointWordsPart2_checked : aPrefixPointWordsPart2.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart2,
    aPrefixPointWords16_checked,
    aPrefixPointWords17_checked,
    aPrefixPointWords18_checked,
    aPrefixPointWords19_checked,
    aPrefixPointWords20_checked,
    aPrefixPointWords21_checked,
    aPrefixPointWords22_checked,
    aPrefixPointWords23_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
