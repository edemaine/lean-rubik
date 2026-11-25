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

def aPrefixPointWords48 : List CosetSolutionWord := [
  ⟨(10927, 39793, 3), 17, 0x103154d28a0258c4a304e3⟩,
  ⟨(10936, 8185, 0), 17, 0x86ac09040ab199443ae0a⟩,
  ⟨(10936, 8185, 3), 16, 0x435604820558d013ada7⟩,
  ⟨(10936, 13265, 2), 17, 0x2804a82c066190c46ac8b⟩,
  ⟨(10936, 13265, 3), 17, 0x28202822027726277adc1⟩,
  ⟨(10936, 13265, 5), 17, 0x2820298248a726277adc1⟩,
  ⟨(10936, 13265, 6), 17, 0x26a4286a0877a18a719e1⟩,
  ⟨(10936, 13265, 7), 17, 0x219a4411a48a18a71a26⟩,
  ⟨(10936, 14359, 0), 17, 0x71c0aa405ab40901589a9⟩,
  ⟨(10936, 14359, 3), 16, 0x6986a80c0d02ca0404e3⟩,
  ⟨(10936, 14359, 11), 16, 0x50d5011e086812130a08⟩,
  ⟨(10936, 34056, 4), 17, 0x22a407234486ada609561⟩,
  ⟨(10936, 34056, 5), 17, 0x40c0e438910020825b4a8⟩,
  ⟨(10936, 34056, 6), 17, 0x40b5445092d02482340a9⟩,
  ⟨(10936, 34056, 8), 17, 0xd511605b4ab29c1010d10⟩,
  ⟨(10936, 34056, 9), 17, 0x22a00a2404981a0b094c1⟩
]

private theorem aPrefixPointWords48_checked : aPrefixPointWords48.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords49 : List CosetSolutionWord := [
  ⟨(11268, 9723, 0), 17, 0x25c0815120b130500384b⟩,
  ⟨(11268, 9723, 2), 17, 0x71a5a330470434a982488⟩,
  ⟨(11268, 9723, 7), 17, 0x9040e9199a5414e054140⟩,
  ⟨(11279, 33874, 0), 17, 0x2440288342b0950568962⟩,
  ⟨(11279, 33874, 1), 16, 0x401a612da0489b02360a⟩,
  ⟨(11279, 33874, 2), 17, 0x4314e43b449298262412d⟩,
  ⟨(11279, 33874, 3), 17, 0x8034c25b4091b4ed10d50⟩,
  ⟨(11279, 33874, 4), 17, 0x2411a9205ab09525808c2⟩,
  ⟨(11279, 33874, 5), 17, 0x2411a88342609525808c2⟩,
  ⟨(11279, 33874, 6), 17, 0x8034c25b4092c0f01154d⟩,
  ⟨(11279, 33874, 7), 17, 0x8034a92b5226c0d04286d⟩,
  ⟨(11279, 33874, 8), 17, 0x230da04090a0b48d31100⟩,
  ⟨(11279, 33874, 10), 17, 0x8034c25b4091b60029db0⟩,
  ⟨(11279, 33874, 11), 17, 0x8034c25b4091c0f010d4d⟩,
  ⟨(11308, 39633, 1), 17, 0x72b4a719c481287012c89⟩,
  ⟨(11308, 39633, 3), 17, 0x72b4a719c481287011a08⟩
]

private theorem aPrefixPointWords49_checked : aPrefixPointWords49.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords50 : List CosetSolutionWord := [
  ⟨(11308, 39633, 4), 17, 0x411a88342609525808c2⟩,
  ⟨(11308, 39633, 5), 17, 0x411a9205ab09525808c2⟩,
  ⟨(11308, 39633, 8), 17, 0xd51510328291c10d48608⟩,
  ⟨(11308, 39633, 10), 17, 0xd51510328291c12440608⟩,
  ⟨(11308, 39633, 11), 17, 0x30da04090a0b48d31100⟩,
  ⟨(11313, 9004, 0), 17, 0x5c0815120b130500384b⟩,
  ⟨(11313, 9004, 2), 17, 0x3060d3c02860d8171586⟩,
  ⟨(11313, 9004, 3), 17, 0x34081506092b8b01b0a6⟩,
  ⟨(11313, 9004, 4), 17, 0x914587610e558c2e59880⟩,
  ⟨(11313, 9004, 6), 17, 0x140ce43c00b1a02823570⟩,
  ⟨(11313, 9004, 7), 16, 0x9963588cd099a709502⟩,
  ⟨(11313, 9004, 8), 17, 0x34081511a61444d03c46⟩,
  ⟨(11313, 9004, 10), 17, 0xb12481591204b4661c1aa⟩,
  ⟨(11313, 9004, 11), 17, 0x5920d3c08b1444d03c46⟩,
  ⟨(11524, 10931, 2), 17, 0xb2a4282ae062ac8a09c4d⟩,
  ⟨(11524, 10931, 8), 17, 0xb2b4ca1242850e006c00b⟩
]

private theorem aPrefixPointWords50_checked : aPrefixPointWords50.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords51 : List CosetSolutionWord := [
  ⟨(11524, 10931, 10), 17, 0x70ac8701c474b56458e05⟩,
  ⟨(11524, 30840, 0), 17, 0x23ba00711827416469c30⟩,
  ⟨(11524, 30840, 1), 17, 0x2401a1828684c026488c1⟩,
  ⟨(11524, 30840, 5), 17, 0x2718898856c3c43023948⟩,
  ⟨(11524, 30840, 6), 17, 0x35340b128a90360b0a9a1⟩,
  ⟨(11524, 30840, 7), 17, 0x269dc2611c0725b0240ed⟩,
  ⟨(11524, 30840, 8), 17, 0x2391a041543308eb80541⟩,
  ⟨(11524, 30840, 9), 16, 0x1204d09c500c0ed800c1⟩,
  ⟨(11524, 30840, 10), 17, 0x669525340691c02882889⟩,
  ⟨(11524, 30840, 11), 17, 0x102c0700348b040b0034c1⟩,
  ⟨(11524, 36582, 1), 16, 0x40e248202581a143541⟩,
  ⟨(11524, 36582, 2), 16, 0x40ec5b83143c8d3408a⟩,
  ⟨(11524, 36582, 3), 17, 0x81a2079222799a143541⟩,
  ⟨(11524, 36582, 5), 16, 0x5b52023522504678092d⟩,
  ⟨(11524, 36582, 7), 17, 0x81de8891cb606075c087⟩,
  ⟨(11524, 36582, 10), 17, 0x3ba05705837410181e04⟩
]

private theorem aPrefixPointWords51_checked : aPrefixPointWords51.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords52 : List CosetSolutionWord := [
  ⟨(11524, 36582, 11), 17, 0x81c490404b0342621daa⟩,
  ⟨(11524, 37206, 0), 17, 0x26c0ee1308e0392469c90⟩,
  ⟨(11524, 37206, 7), 17, 0x269dc2611c07248d38490⟩,
  ⟨(11529, 4393, 0), 17, 0x535e0792227b4c48282d⟩,
  ⟨(11529, 4393, 1), 17, 0x829e2891e07a1b023550⟩,
  ⟨(11529, 4393, 2), 17, 0x880d63434ab2b4266a88b⟩,
  ⟨(11529, 4393, 4), 17, 0x5540490286b136090aa01⟩,
  ⟨(11529, 4393, 5), 16, 0x181009c0d0b4f068901⟩,
  ⟨(11529, 4393, 7), 17, 0x30a016a8a65b42858101⟩,
  ⟨(11529, 4393, 8), 17, 0xd1b4ad140891346d14101⟩,
  ⟨(11529, 4393, 9), 17, 0x8a08b7052f3b82d24546⟩,
  ⟨(11529, 4393, 11), 17, 0x3920230d45400e968541⟩,
  ⟨(11529, 6608, 2), 17, 0x70a48711c075c124495a3⟩,
  ⟨(11529, 6608, 10), 17, 0x91ac261a5a81a48a09c10⟩,
  ⟨(11529, 6608, 11), 17, 0x91c10a02c26515a283449⟩,
  ⟨(11529, 13783, 0), 17, 0x834f103c911456481c8d⟩
]

private theorem aPrefixPointWords52_checked : aPrefixPointWords52.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords53 : List CosetSolutionWord := [
  ⟨(11529, 13783, 1), 17, 0x829e2891e07a0905048d⟩,
  ⟨(11529, 19303, 1), 17, 0x269d8671229785a74b487⟩,
  ⟨(11529, 19303, 2), 17, 0x33c0ab19ca90220453601⟩,
  ⟨(11529, 19303, 3), 17, 0x26a848034460402b21daa⟩,
  ⟨(11529, 19303, 7), 16, 0x13542401a2302014c0e1⟩,
  ⟨(11529, 19303, 8), 17, 0x26a848034460402b22a07⟩,
  ⟨(11529, 19303, 9), 16, 0x4c16224160504a768170⟩,
  ⟨(11529, 19303, 10), 16, 0x134ef4c42e330904348a⟩,
  ⟨(11531, 7608, 0), 17, 0x92986a1b4091984b434e4⟩,
  ⟨(11531, 7608, 2), 17, 0xd29c4980d6d4094181c89⟩,
  ⟨(11531, 7608, 3), 17, 0x61a600824a8021a443487⟩,
  ⟨(11531, 7608, 5), 17, 0x28116d0a20d1ac4702468⟩,
  ⟨(11531, 7608, 6), 17, 0xb1a1a06a0a90208d43427⟩,
  ⟨(11531, 7608, 7), 17, 0x102a84868cd0488e16a888⟩,
  ⟨(11531, 7608, 8), 17, 0x92986a1b4091984934144⟩,
  ⟨(11531, 9343, 0), 16, 0x4912d11cb05856582e01⟩
]

private theorem aPrefixPointWords53_checked : aPrefixPointWords53.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords54 : List CosetSolutionWord := [
  ⟨(11531, 9343, 1), 17, 0xd3a80a040c14020051530⟩,
  ⟨(11531, 9343, 3), 17, 0x1058e05140e05940823543⟩,
  ⟨(11531, 9343, 4), 17, 0xc01d843b0f12bcb033489⟩,
  ⟨(11531, 9343, 5), 17, 0x44122589a0494e22c088⟩,
  ⟨(11531, 9343, 6), 17, 0x4b50230a00415422b489⟩,
  ⟨(11531, 9343, 8), 17, 0x91a0860c1212ac8042430⟩,
  ⟨(11531, 9343, 9), 17, 0x1102a245454c2b8ad5c088⟩,
  ⟨(11531, 9343, 10), 17, 0x1051c0703561481a03950d⟩,
  ⟨(11531, 9343, 11), 17, 0xd3a80a041704820051530⟩,
  ⟨(11531, 14358, 3), 17, 0x1415626a4a869604680d0⟩,
  ⟨(11531, 14372, 0), 17, 0x282da6824e43b16f3c52c⟩,
  ⟨(11531, 22489, 0), 17, 0x61a4a72b4462a4085b544⟩,
  ⟨(11531, 22489, 1), 17, 0xd1a8068150d580e182886⟩,
  ⟨(11531, 22489, 3), 17, 0x82ada26ac6611a0434087⟩,
  ⟨(11531, 22489, 4), 17, 0x929a028186b1189034027⟩,
  ⟨(11531, 22489, 9), 17, 0x6913009a0d2a40712ca6⟩
]

private theorem aPrefixPointWords54_checked : aPrefixPointWords54.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords55 : List CosetSolutionWord := [
  ⟨(11531, 22489, 10), 17, 0x1019c0b695303014169c8b⟩,
  ⟨(11531, 22489, 11), 17, 0x61a4a72b4462a4064c0e4⟩,
  ⟨(11531, 37399, 3), 17, 0x158d006986b68e0468930⟩,
  ⟨(11531, 37409, 0), 17, 0x828d04b5045391153cce⟩,
  ⟨(11531, 39798, 0), 16, 0x310cd028704050382201⟩,
  ⟨(11531, 39798, 2), 17, 0xd51c471412158a0238cd0⟩,
  ⟨(11531, 39798, 3), 17, 0x10416030414240c4b234e5⟩,
  ⟨(11531, 39798, 4), 17, 0x25c0c0401a230d401c08b⟩,
  ⟨(11531, 39798, 5), 17, 0xe129c45394f1c4704b486⟩,
  ⟨(11531, 39798, 6), 17, 0xf11de43bcee1b06d4408b⟩,
  ⟨(11531, 39798, 7), 17, 0x103a84a13501309a250d6d⟩,
  ⟨(11531, 39798, 8), 17, 0xd51c471411030a0238cd0⟩,
  ⟨(11531, 39798, 9), 17, 0x2335604820258ce01b486⟩,
  ⟨(11531, 39798, 11), 17, 0x62ac890c0c11a08259830⟩,
  ⟨(11532, 3696, 0), 17, 0x2535e0792227b4c48282d⟩,
  ⟨(11532, 3696, 1), 17, 0xb815055b4681b4266a88b⟩
]

private theorem aPrefixPointWords55_checked : aPrefixPointWords55.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart6 : List CosetSolutionWord :=
  aPrefixPointWords48 ++
  aPrefixPointWords49 ++
  aPrefixPointWords50 ++
  aPrefixPointWords51 ++
  aPrefixPointWords52 ++
  aPrefixPointWords53 ++
  aPrefixPointWords54 ++
  aPrefixPointWords55

theorem aPrefixPointWordsPart6_checked : aPrefixPointWordsPart6.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart6,
    aPrefixPointWords48_checked,
    aPrefixPointWords49_checked,
    aPrefixPointWords50_checked,
    aPrefixPointWords51_checked,
    aPrefixPointWords52_checked,
    aPrefixPointWords53_checked,
    aPrefixPointWords54_checked,
    aPrefixPointWords55_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
