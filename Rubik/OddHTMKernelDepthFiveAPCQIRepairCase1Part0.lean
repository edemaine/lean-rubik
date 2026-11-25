module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def depthFiveAPCQIRepairWordsCase1Group0 : List CosetSolutionWord := [
  ⟨(12, 12476, 10), 20, 0x6acaf14045699a721a0709829⟩,
  ⟨(12, 19385, 10), 20, 0x4914c2bc6e09c244356d219a8⟩,
  ⟨(12, 27953, 3), 19, 0x22013342b6910d43120708ed⟩,
  ⟨(23, 32751, 4), 20, 0x4914c2bc6e2408b0ae06534c1⟩,
  ⟨(163, 32499, 5), 20, 0x39130011c2334ca684c4440cd⟩,
  ⟨(183, 31127, 0), 20, 0x3240e1182c59204819a823509⟩,
  ⟨(183, 31127, 5), 20, 0x3240e1182c3060b6a1a180509⟩,
  ⟨(230, 12386, 5), 20, 0x3b54f495e3311b03282d4248d⟩,
  ⟨(230, 14548, 0), 19, 0x1daa7a4af2b4c14408a82c8b⟩,
  ⟨(230, 14548, 2), 20, 0x3b54f495e5698290c1415c10a⟩,
  ⟨(230, 14548, 4), 19, 0x1daa7a4af2b5704c08a82c8b⟩,
  ⟨(230, 14548, 5), 20, 0x3b54f495e56982882a0a2248b⟩,
  ⟨(230, 14548, 6), 20, 0x3b54f495e56ae075b42a699a6⟩,
  ⟨(230, 14548, 8), 19, 0x1daa7a4af2b4c1486072188b⟩,
  ⟨(430, 13588, 4), 20, 0x6c10d309e23b4e45920a6a5a1⟩,
  ⟨(430, 27060, 4), 19, 0x1165784a851142800e28020a⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group0_checked : depthFiveAPCQIRepairWordsCase1Group0.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group1 : List CosetSolutionWord := [
  ⟨(430, 27060, 9), 19, 0x1165784a8511a729c6d29c6d⟩,
  ⟨(430, 40014, 4), 20, 0x61d8b695e50b570404e48208a⟩,
  ⟨(430, 40014, 8), 20, 0x61d84595e5385013b6086a090⟩,
  ⟨(430, 40014, 9), 20, 0x61d84595e55116122a060a490⟩,
  ⟨(711, 12830, 7), 20, 0x3b54f495e33a601221a438606⟩,
  ⟨(885, 13194, 3), 20, 0x3240e1182c5b5046848b0c161⟩,
  ⟨(1116, 14349, 2), 20, 0x61d84595e55410d0a1a809150⟩,
  ⟨(1382, 15042, 6), 20, 0x6c10d309e08202b0a1a80a5a1⟩,
  ⟨(1447, 26050, 4), 20, 0x6440c881e08110d5b52d41144⟩,
  ⟨(1638, 25665, 0), 20, 0x3b54f495e3485ab240c15848d⟩,
  ⟨(1638, 27274, 6), 20, 0x4240e1202c435300914d30524⟩,
  ⟨(2080, 6050, 8), 20, 0x4240e1194489a070a48a0b4cd⟩,
  ⟨(2900, 23436, 0), 20, 0x6acac0b9e3591a4535043410d⟩,
  ⟨(2900, 23436, 4), 19, 0x36086984f11141821aa0a48b⟩,
  ⟨(2999, 14590, 1), 20, 0x61d84595e56c08882a0169124⟩,
  ⟨(2999, 14590, 6), 20, 0x3b54f495e3411245c16182db0⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group1_checked : depthFiveAPCQIRepairWordsCase1Group1.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group2 : List CosetSolutionWord := [
  ⟨(2999, 14590, 7), 20, 0x3b54f495e34110d3416182db0⟩,
  ⟨(2999, 14590, 8), 20, 0x6440e881e24060621da82202a⟩,
  ⟨(2999, 14605, 0), 19, 0x1daa7a4af18504535216ac90⟩,
  ⟨(2999, 23522, 10), 20, 0x3240e1182c81c2b8288b0adaa⟩,
  ⟨(3056, 29999, 1), 20, 0x6ada5611cf2c1645c02a0ac86⟩,
  ⟨(3056, 29999, 10), 20, 0x3b54f495e35b5046c0c1691a7⟩,
  ⟨(3070, 29998, 4), 20, 0x6acac0b9e5312070c1244b429⟩,
  ⟨(3084, 25832, 8), 19, 0x1920708c1610f03c02b0a48a⟩,
  ⟨(3084, 27267, 5), 19, 0x30ec22caf284d0229a909827⟩,
  ⟨(3095, 24657, 2), 20, 0x61d8b695e5585b0412090a1a9⟩,
  ⟨(3095, 24657, 8), 19, 0x3481541645856d315e35b428⟩,
  ⟨(3309, 23749, 5), 20, 0x6c10d309e0385a7091013c0cd⟩,
  ⟨(3309, 23749, 6), 20, 0x61d8b695e33912d5860782c90⟩,
  ⟨(3309, 29944, 4), 20, 0x3240e1182c0b564485a86a829⟩,
  ⟨(3309, 29944, 8), 20, 0x4240e1202c4c02669c905b510⟩,
  ⟨(3309, 29944, 9), 20, 0x61d84595e3335044120722824⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group2_checked : depthFiveAPCQIRepairWordsCase1Group2.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group3 : List CosetSolutionWord := [
  ⟨(3633, 12416, 6), 16, 0x5b8af1b0c13c12d5c026⟩,
  ⟨(3636, 8379, 4), 20, 0x61d84595e50aa06241105856d⟩,
  ⟨(3636, 11855, 11), 20, 0x6bd038ade30b56d8053054026⟩,
  ⟨(3647, 37791, 0), 20, 0x6bd038ade30b4c1234cd39164⟩,
  ⟨(3780, 21696, 2), 20, 0x4914c2bc6e40487690c468609⟩,
  ⟨(3783, 4956, 9), 20, 0x3b54f495e5685248242480550⟩,
  ⟨(3783, 21036, 4), 20, 0x3240e1182e3412d805a92242a⟩,
  ⟨(4137, 16772, 11), 19, 0x2486204c13408168dc50ac26⟩,
  ⟨(4211, 16227, 5), 20, 0xce450dc051164405645b510⟩,
  ⟨(4212, 20272, 1), 20, 0x4240e1202c406080aa0b69a08⟩,
  ⟨(4212, 20272, 3), 20, 0x4240e1202c4060669c2809889⟩,
  ⟨(4212, 20272, 5), 20, 0x4240e1202c4060b0a9a869a08⟩,
  ⟨(4212, 20272, 7), 20, 0x4240e1202c406066a88822e08⟩,
  ⟨(4212, 20272, 11), 20, 0x4240e1202c4060669c2969a08⟩,
  ⟨(4215, 22318, 5), 20, 0x4240e1202e0aa0a684c46a1a6⟩,
  ⟨(4391, 23476, 3), 20, 0x61d84809e25b561699a15c086⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group3_checked : depthFiveAPCQIRepairWordsCase1Group3.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group4 : List CosetSolutionWord := [
  ⟨(4391, 23476, 4), 19, 0x36060a04f0356d090c169c2b⟩,
  ⟨(4391, 23476, 10), 19, 0x36060a04f11e0a0b50d4c028⟩,
  ⟨(4519, 29998, 4), 19, 0x1204391e18288e0954578521⟩,
  ⟨(4542, 21772, 11), 19, 0x1920708c162a0149124490cd⟩,
  ⟨(4557, 18155, 1), 20, 0x3240e1182c391a88220432daa⟩,
  ⟨(4744, 8628, 4), 20, 0x6c0513a9a5690c14c0c444161⟩,
  ⟨(4806, 24963, 2), 20, 0x3b54f495e54c0270a9a144101⟩,
  ⟨(5164, 16661, 1), 20, 0x61d84809e25b5616ac30591a6⟩,
  ⟨(5164, 16661, 4), 19, 0x40c14b52d240d0409c402a0d⟩,
  ⟨(5164, 16661, 7), 19, 0x36060a04f0356d090c16a886⟩,
  ⟨(5164, 16661, 11), 20, 0x61d84809e23116d22da15c08b⟩,
  ⟨(5164, 31130, 2), 20, 0x5b0ed2bc6e09c8982da622888⟩,
  ⟨(5164, 31130, 11), 20, 0x82c29689e0511046a9a96916d⟩,
  ⟨(5169, 27045, 7), 20, 0x61d84595e35352d0ac8822024⟩,
  ⟨(5169, 30191, 3), 20, 0x6c0c1409e26a08d3b60623524⟩,
  ⟨(5169, 40036, 1), 20, 0x819a8689e02202d5410d491a7⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group4_checked : depthFiveAPCQIRepairWordsCase1Group4.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group5 : List CosetSolutionWord := [
  ⟨(5283, 2225, 4), 20, 0x4914c2bc6e3b4290b608804d0⟩,
  ⟨(5283, 5106, 4), 20, 0x4240e1202e220870a48880530⟩,
  ⟨(5384, 3960, 1), 20, 0x4240e1202c4060b09e08819a9⟩,
  ⟨(5384, 3960, 5), 20, 0x4240e1202c4060809dab819a9⟩,
  ⟨(5384, 3960, 7), 20, 0x4240e1202c406080aa0b6ac88⟩,
  ⟨(5384, 3960, 8), 20, 0x4240e1202c406066a889819a9⟩,
  ⟨(5384, 3960, 9), 20, 0x4240e1202c4060b0a9a86ac88⟩,
  ⟨(5384, 3960, 11), 20, 0x4240e1202c406096a826819a9⟩,
  ⟨(5643, 9289, 1), 20, 0x3240e1182e3412d805a92220a⟩,
  ⟨(5643, 9289, 4), 20, 0x3240e1182e3c0860c130225a6⟩,
  ⟨(5650, 27074, 4), 20, 0x3b54f495e3311102412122c87⟩,
  ⟨(6057, 7517, 5), 20, 0x3240e1182c5b5700a08b82c8a⟩,
  ⟨(6057, 8386, 1), 19, 0x2a0b0ae0d24101581e402204⟩,
  ⟨(6057, 8386, 5), 20, 0x61d8b695e5335103352d81e04⟩,
  ⟨(6099, 539, 2), 20, 0x3240e1182e411213c10d2402b⟩,
  ⟨(6106, 5320, 5), 20, 0x3c03038de34c08a8208d5b510⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group5_checked : depthFiveAPCQIRepairWordsCase1Group5.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group6 : List CosetSolutionWord := [
  ⟨(6387, 4987, 2), 19, 0x1920708c1618888050d3c161⟩,
  ⟨(6818, 24735, 4), 19, 0x1daa7a4af2b56d3a42d4b4ed⟩,
  ⟨(6818, 24735, 7), 19, 0x1daa7a4af2b4c45c026534ed⟩,
  ⟨(6862, 5500, 5), 20, 0x69c4f3c0e08a8262414d59150⟩,
  ⟨(6862, 5500, 11), 20, 0x22dc3691e37048981c2d0c029⟩,
  ⟨(7086, 4491, 5), 19, 0x1942199c881550111aa22850⟩,
  ⟨(7086, 17371, 6), 20, 0x61d84595e344121691a90a88d⟩,
  ⟨(7086, 25274, 5), 18, 0x891a9a57808a21e003b4a7⟩,
  ⟨(7101, 29437, 1), 20, 0x6c04f1a803485046a9a9825aa⟩,
  ⟨(7101, 33067, 0), 19, 0x348b695e3304ed4060880487⟩,
  ⟨(7101, 33067, 5), 19, 0x348b695e35c144434296848a⟩,
  ⟨(7101, 33067, 7), 19, 0x348b695e3304ed4b4296848a⟩,
  ⟨(7205, 19047, 5), 20, 0x61d8b695e50b570405416a5a7⟩,
  ⟨(7205, 19047, 7), 20, 0x61d84595e5385013b6086a601⟩,
  ⟨(7205, 32759, 4), 19, 0x1165784a969c2e3b94c3b887⟩,
  ⟨(7213, 19220, 5), 20, 0x61d8b695e3391015c08722da7⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group6_checked : depthFiveAPCQIRepairWordsCase1Group6.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Group7 : List CosetSolutionWord := [
  ⟨(7396, 1492, 0), 19, 0x248a615e371204334cd490cd⟩,
  ⟨(7401, 26126, 4), 19, 0x22040a6014c0f0381c2685a1⟩,
  ⟨(7401, 36151, 4), 19, 0x35e81c56f185a68202a821a4⟩,
  ⟨(7610, 38622, 9), 20, 0x61d84809e222c303a5a66914d⟩,
  ⟨(7893, 8569, 6), 20, 0x6acaf11c43485248288882604⟩,
  ⟨(7899, 4150, 0), 19, 0x1daa7a4af2b4c14408a82c86⟩,
  ⟨(7899, 4150, 1), 20, 0x3b54f495e56982881da722486⟩,
  ⟨(7899, 4150, 3), 20, 0x3b54f495e56a144491aa21886⟩,
  ⟨(7899, 4150, 4), 19, 0x1daa7a4af2b5704c08a82c86⟩,
  ⟨(7899, 4150, 5), 20, 0x3b54f495e56982882a0a22486⟩,
  ⟨(7899, 4150, 6), 19, 0x1daa7a4af2b570411a70ae0b⟩,
  ⟨(7899, 4150, 7), 20, 0x3c03038de3390c13408b80524⟩,
  ⟨(7899, 9750, 10), 20, 0x3240e1182e3b60b6988d591a6⟩,
  ⟨(8148, 27314, 5), 18, 0x16e2bc6e2410481e086a606⟩,
  ⟨(8582, 14785, 5), 20, 0x3b54f495e5385215c12d54026⟩,
  ⟨(8595, 27953, 6), 20, 0x4c4c2545407aa2a791ca0b150⟩,
]

private theorem depthFiveAPCQIRepairWordsCase1Group7_checked : depthFiveAPCQIRepairWordsCase1Group7.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  decide +kernel

def depthFiveAPCQIRepairWordsCase1Part0 : List CosetSolutionWord :=
  depthFiveAPCQIRepairWordsCase1Group0 ++
  depthFiveAPCQIRepairWordsCase1Group1 ++
  depthFiveAPCQIRepairWordsCase1Group2 ++
  depthFiveAPCQIRepairWordsCase1Group3 ++
  depthFiveAPCQIRepairWordsCase1Group4 ++
  depthFiveAPCQIRepairWordsCase1Group5 ++
  depthFiveAPCQIRepairWordsCase1Group6 ++
  depthFiveAPCQIRepairWordsCase1Group7

theorem depthFiveAPCQIRepairWordsCase1Part0_checked : depthFiveAPCQIRepairWordsCase1Part0.all (CosetSolutionWord.check ([16, 13, 0, 17, 2] : List (Fin 18)) 20) = true := by
  simp only [List.all_append, Bool.and_self, depthFiveAPCQIRepairWordsCase1Part0,
    depthFiveAPCQIRepairWordsCase1Group0_checked,
    depthFiveAPCQIRepairWordsCase1Group1_checked,
    depthFiveAPCQIRepairWordsCase1Group2_checked,
    depthFiveAPCQIRepairWordsCase1Group3_checked,
    depthFiveAPCQIRepairWordsCase1Group4_checked,
    depthFiveAPCQIRepairWordsCase1Group5_checked,
    depthFiveAPCQIRepairWordsCase1Group6_checked,
    depthFiveAPCQIRepairWordsCase1Group7_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
