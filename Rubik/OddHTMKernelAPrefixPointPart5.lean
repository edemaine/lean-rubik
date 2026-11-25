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

def aPrefixPointWords40 : List CosetSolutionWord := [
  ⟨(8399, 4515, 4), 17, 0x2385a882189611e67aa0b⟩,
  ⟨(8399, 4515, 6), 17, 0xb6a0260ac8b6950580d6d⟩,
  ⟨(8399, 19636, 4), 17, 0x88352159da0512038220a⟩,
  ⟨(8399, 19636, 6), 17, 0x25bc2c4b8e9686015c12c⟩,
  ⟨(8399, 19636, 8), 17, 0x1434298342a410090346b⟩,
  ⟨(8399, 19636, 10), 17, 0x868530685482012068d6d⟩,
  ⟨(8399, 19636, 11), 16, 0x592082260b0a0680284b⟩,
  ⟨(8487, 8185, 3), 17, 0xd2a8ab1a86d1188809c2a⟩,
  ⟨(8487, 19937, 0), 17, 0xc09dc77816e09e0789d21⟩,
  ⟨(8517, 9529, 5), 17, 0xa134502a60a0187050103⟩,
  ⟨(8517, 9529, 6), 17, 0xf2444c0bd645bc2a6982b⟩,
  ⟨(8517, 9529, 9), 17, 0x25862822dc14bcee0b491⟩,
  ⟨(8517, 9529, 10), 17, 0x82c8d4b60258ce548930⟩,
  ⟨(8517, 9529, 11), 17, 0x982145508ea2a1a33aca8⟩,
  ⟨(8517, 26569, 5), 17, 0x4395a56a4502202782468⟩,
  ⟨(8517, 26569, 6), 16, 0x5400780170298891b530⟩
]

private theorem aPrefixPointWords40_checked : aPrefixPointWords40.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords41 : List CosetSolutionWord := [
  ⟨(8517, 26569, 8), 17, 0x19cb02ac471b4076a206⟩,
  ⟨(8517, 26569, 10), 17, 0xa034b0489435096d33430⟩,
  ⟨(8517, 26569, 11), 17, 0x1228100186a134aa6a60b⟩,
  ⟨(8767, 7525, 0), 17, 0x5b6093b1446a82f0c0ec⟩,
  ⟨(8767, 7525, 4), 17, 0x5b60903430501413c067⟩,
  ⟨(8767, 7525, 6), 17, 0x3048809d8a811876a831⟩,
  ⟨(8767, 7525, 7), 17, 0x3048803430501413c067⟩,
  ⟨(8767, 7525, 9), 17, 0x5b6091343038ce13c0a7⟩,
  ⟨(8767, 8112, 1), 17, 0x222cab11c092b42d4b42b⟩,
  ⟨(8767, 8112, 3), 17, 0x3501443140d041643c0c1⟩,
  ⟨(8767, 13746, 0), 16, 0x38a02494e068ced429a8⟩,
  ⟨(8767, 13746, 1), 16, 0x38a02494e068ced3a429⟩,
  ⟨(8767, 13746, 3), 16, 0x38a02494e068d0921829⟩,
  ⟨(8767, 13746, 5), 17, 0x71404929c0d1aa07490eb⟩,
  ⟨(8767, 13746, 6), 16, 0x38a02494e068ced590eb⟩,
  ⟨(8788, 29157, 4), 17, 0x2348b0acf0621817ade8⟩
]

private theorem aPrefixPointWords41_checked : aPrefixPointWords41.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords42 : List CosetSolutionWord := [
  ⟨(8795, 7683, 0), 17, 0x2440815120b1305003848⟩,
  ⟨(8795, 7683, 1), 17, 0x24120d3c086701c4609c8⟩,
  ⟨(8795, 7683, 3), 17, 0x24c081506092b8b01b0a9⟩,
  ⟨(8795, 7683, 4), 17, 0x5545255b46f3c0503890d⟩,
  ⟨(8795, 7683, 7), 17, 0x1315a138e0809a0b0c006⟩,
  ⟨(8795, 7683, 10), 17, 0x21a1204950d221a7208c5⟩,
  ⟨(8795, 7683, 11), 17, 0x24860d3b4861305003848⟩,
  ⟨(8799, 35467, 4), 17, 0x101c04a2c00b29c0d2a026⟩,
  ⟨(8871, 25483, 4), 17, 0x8510cd394c4340e11ada8⟩,
  ⟨(8871, 25483, 5), 17, 0xa815a43892d0960438208⟩,
  ⟨(8871, 25483, 8), 17, 0x72344d511aa1ae0d5b544⟩,
  ⟨(8871, 28324, 4), 17, 0x780da4500cd08e0450a0b⟩,
  ⟨(8871, 28324, 5), 17, 0xb3912d50d244c1412a1ab⟩,
  ⟨(8871, 28324, 11), 17, 0xa2340d391a72a20d434e4⟩,
  ⟨(9025, 8808, 0), 17, 0x5410e5504c50260a68521⟩,
  ⟨(9025, 8808, 1), 17, 0xd5b4445912d11c4a0982b⟩
]

private theorem aPrefixPointWords42_checked : aPrefixPointWords42.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords43 : List CosetSolutionWord := [
  ⟨(9025, 8808, 2), 17, 0x981d212a0500b4b038cc1⟩,
  ⟨(9025, 8808, 5), 17, 0x31229099c443d4e23431⟩,
  ⟨(9025, 8808, 9), 17, 0xb6ac502bc0d1442a6982b⟩,
  ⟨(9025, 8808, 11), 17, 0x61ae02384c04952123561⟩,
  ⟨(9025, 26448, 1), 17, 0x219cb02ac471b4076a42b⟩,
  ⟨(9025, 26448, 7), 17, 0x45020030d42694cb2220b⟩,
  ⟨(9025, 26448, 8), 16, 0x228100186a134aa6a60b⟩,
  ⟨(9025, 26448, 10), 16, 0x228100186a134aa6a086⟩,
  ⟨(9025, 26448, 11), 17, 0x219cb02ac471b4076a206⟩,
  ⟨(9148, 3820, 1), 17, 0x512086a229885c671e0b⟩,
  ⟨(9148, 3820, 3), 17, 0x922c30205506a46902866⟩,
  ⟨(9148, 3820, 11), 17, 0x82188d5060d0a04829c4b⟩,
  ⟨(9148, 8739, 0), 17, 0x481130584f0698a611ca9⟩,
  ⟨(9148, 8739, 3), 17, 0x72344d51207024814b541⟩,
  ⟨(9148, 8739, 4), 17, 0x10515a150d101402a04170⟩,
  ⟨(9148, 8739, 6), 17, 0x481c4a0b40b68da1381ab⟩
]

private theorem aPrefixPointWords43_checked : aPrefixPointWords43.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords44 : List CosetSolutionWord := [
  ⟨(9148, 8739, 8), 17, 0x10240d0405440a4490346b⟩,
  ⟨(9148, 8739, 11), 17, 0xb0c0e1340290b4090346b⟩,
  ⟨(9148, 18939, 11), 16, 0x434298342a410090346b⟩,
  ⟨(9537, 8856, 0), 17, 0x64c0080a86b1409001c03⟩,
  ⟨(9537, 8856, 2), 17, 0x14c170380cd30d63824e5⟩,
  ⟨(9537, 8856, 3), 17, 0x581e033b4c2309a801850⟩,
  ⟨(9537, 8856, 4), 17, 0x36a9a53b4c2309a801850⟩,
  ⟨(9537, 8856, 6), 17, 0x2684e060a00700d068607⟩,
  ⟨(9537, 8856, 8), 17, 0x55016d400c080e0a08cd0⟩,
  ⟨(9537, 8856, 10), 17, 0x8040c45c0882986143606⟩,
  ⟨(9537, 20119, 3), 17, 0xa811a5389216994140470⟩,
  ⟨(9537, 20119, 4), 17, 0x822caa221a34008769d2d⟩,
  ⟨(9537, 20119, 8), 15, 0x2c8819c8b6956221e08⟩,
  ⟨(9537, 20119, 11), 17, 0x78352d0200d42c8b80d05⟩,
  ⟨(9540, 16, 3), 16, 0x440a72094382c8a3b4b0⟩,
  ⟨(9540, 16, 4), 17, 0x2188d4408a8ade18a628⟩
]

private theorem aPrefixPointWords44_checked : aPrefixPointWords44.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords45 : List CosetSolutionWord := [
  ⟨(9540, 16, 6), 17, 0x22da14c08a8ade18a628⟩,
  ⟨(9551, 35248, 11), 16, 0x94ed13cad1c4660aa0d⟩,
  ⟨(10080, 24913, 5), 17, 0x24b4a90286b018890b544⟩,
  ⟨(10087, 2209, 1), 17, 0x33c0044014230d3009da4⟩,
  ⟨(10087, 2209, 2), 17, 0x553448028461a4056a843⟩,
  ⟨(10087, 2209, 3), 17, 0x505a5480e259429804e4⟩,
  ⟨(10087, 2209, 7), 17, 0x33890d589228160709504⟩,
  ⟨(10087, 2209, 8), 17, 0x580545781a2888eb69144⟩,
  ⟨(10087, 2209, 11), 17, 0x711cad1c0281b44d1c124⟩,
  ⟨(10087, 12984, 1), 16, 0x411655110d1a00769c88⟩,
  ⟨(10087, 12984, 2), 17, 0xb2206722da55894d51161⟩,
  ⟨(10087, 12984, 3), 16, 0x591033916d2ac4453521⟩,
  ⟨(10087, 12984, 8), 17, 0xb2206722da55888782ce1⟩,
  ⟨(10087, 12984, 11), 17, 0x822caa221a3408ed38488⟩,
  ⟨(10096, 2208, 1), 17, 0x33b40b11c092984369c05⟩,
  ⟨(10096, 2208, 2), 17, 0x554044588e0494d00a9a4⟩
]

private theorem aPrefixPointWords45_checked : aPrefixPointWords45.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords46 : List CosetSolutionWord := [
  ⟨(10096, 2208, 3), 17, 0xb2260d018aa30c2b21828⟩,
  ⟨(10096, 2208, 8), 17, 0xa0286d2c02b2b40d2c0c4⟩,
  ⟨(10096, 2208, 10), 17, 0x55016d400c080e0a08d64⟩,
  ⟨(10096, 2208, 11), 17, 0x3804e3889a078148690e4⟩,
  ⟨(10096, 12985, 1), 17, 0x822caa221a3400ed39101⟩,
  ⟨(10096, 12985, 2), 16, 0x591033916d2ac4a6a88b⟩,
  ⟨(10096, 12985, 3), 15, 0x2c8819c8b69562229a9⟩,
  ⟨(10096, 12985, 8), 17, 0xb2206722da55814d5048b⟩,
  ⟨(10096, 12985, 11), 17, 0xb2206722da55894709da9⟩,
  ⟨(10100, 24216, 4), 17, 0x4b4a90286b018890b544⟩,
  ⟨(10878, 13074, 2), 17, 0x15342a2b44911c6780cc1⟩,
  ⟨(10878, 13074, 3), 17, 0x8128904c5aa01d4538228⟩,
  ⟨(10927, 8184, 0), 17, 0x86ac09040ab1a5a621e0a⟩,
  ⟨(10927, 14982, 0), 17, 0x5401015896d00e06225a9⟩,
  ⟨(10927, 14982, 1), 17, 0x86850468d01808e05b56d⟩,
  ⟨(10927, 14982, 3), 17, 0x16986a80c0d02ca0404e3⟩
]

private theorem aPrefixPointWords46_checked : aPrefixPointWords46.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords47 : List CosetSolutionWord := [
  ⟨(10927, 14982, 10), 17, 0x98052480d2168940340d0⟩,
  ⟨(10927, 14983, 0), 17, 0xd40da3040e04940a41145⟩,
  ⟨(10927, 14983, 1), 16, 0x390e0501486812130a08⟩,
  ⟨(10927, 14983, 2), 17, 0x2826092202a6c50c538cf⟩,
  ⟨(10927, 14983, 3), 17, 0x26a4890a48a831313bd6e⟩,
  ⟨(10927, 14983, 4), 17, 0xd59603041425940b28200⟩,
  ⟨(10927, 14983, 5), 17, 0x26a48882027831313bd6e⟩,
  ⟨(10927, 14983, 6), 17, 0x2820896a42a6c50c538cf⟩,
  ⟨(10927, 14983, 7), 17, 0x26a1a822427831313bd6e⟩,
  ⟨(10927, 14983, 8), 17, 0x26a1a982027831313bd6e⟩,
  ⟨(10927, 14983, 9), 17, 0x10315a3034e231406281a0⟩,
  ⟨(10927, 14983, 10), 16, 0x51140380e980101589a9⟩,
  ⟨(10927, 28230, 0), 17, 0x721c2d4b502310e049c48⟩,
  ⟨(10927, 28230, 3), 17, 0x68244b134692ae080aa07⟩,
  ⟨(10927, 28230, 11), 16, 0x34122589a3494c15b544⟩,
  ⟨(10927, 34062, 8), 17, 0x7095605156d315644056d⟩
]

private theorem aPrefixPointWords47_checked : aPrefixPointWords47.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart5 : List CosetSolutionWord :=
  aPrefixPointWords40 ++
  aPrefixPointWords41 ++
  aPrefixPointWords42 ++
  aPrefixPointWords43 ++
  aPrefixPointWords44 ++
  aPrefixPointWords45 ++
  aPrefixPointWords46 ++
  aPrefixPointWords47

theorem aPrefixPointWordsPart5_checked : aPrefixPointWordsPart5.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart5,
    aPrefixPointWords40_checked,
    aPrefixPointWords41_checked,
    aPrefixPointWords42_checked,
    aPrefixPointWords43_checked,
    aPrefixPointWords44_checked,
    aPrefixPointWords45_checked,
    aPrefixPointWords46_checked,
    aPrefixPointWords47_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
