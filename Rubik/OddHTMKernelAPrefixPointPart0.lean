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

def aPrefixPointWords0 : List CosetSolutionWord := [
  ⟨(2, 7624, 4), 17, 0xd3910122ce2691403c02d⟩,
  ⟨(2, 7624, 9), 17, 0x105112121942810e053430⟩,
  ⟨(2, 19927, 3), 17, 0x7808671ac07234d03b448⟩,
  ⟨(2, 19927, 4), 17, 0x72344d511aa1ae0d310ed⟩,
  ⟨(2, 19927, 8), 17, 0x23c42782db03303054430⟩,
  ⟨(2, 19927, 9), 17, 0xa240503920719a0d59150⟩,
  ⟨(2, 22509, 5), 17, 0xd5116122140690e25402d⟩,
  ⟨(2, 22509, 6), 17, 0x10390c1224e0811423b430⟩,
  ⟨(2, 31062, 3), 17, 0x7680a72a4472410d3c006⟩,
  ⟨(2, 31062, 5), 17, 0xa2340d391a72a20d4914d⟩,
  ⟨(2, 31062, 6), 17, 0x7240105120a2a60d410f0⟩,
  ⟨(2, 31062, 11), 17, 0x3b08a6a4244389053830⟩,
  ⟨(18, 19326, 0), 17, 0x601a0a198681a9a722e09⟩,
  ⟨(18, 19326, 1), 17, 0xd0150d825a25054d01c90⟩,
  ⟨(18, 19326, 2), 17, 0x18140a688c5505ab029ab⟩,
  ⟨(18, 19326, 3), 16, 0x300d050cc340c2a6a028⟩
]

private theorem aPrefixPointWords0_checked : aPrefixPointWords0.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords1 : List CosetSolutionWord := [
  ⟨(18, 19326, 5), 17, 0x70b4ad385aa2ac8131150⟩,
  ⟨(18, 19326, 6), 17, 0xa0c0b05060729881590ed⟩,
  ⟨(18, 19326, 7), 17, 0x169407809653860601e06⟩,
  ⟨(18, 19326, 8), 17, 0x601a0a19868184f0410ca⟩,
  ⟨(18, 19326, 10), 17, 0x100152d82202384f00288d⟩,
  ⟨(18, 19326, 11), 17, 0x601a0a19868184f032828⟩,
  ⟨(18, 36079, 0), 17, 0x81184a818a6284ed3110a⟩,
  ⟨(18, 36079, 1), 17, 0x180c4768123385a811da8⟩,
  ⟨(18, 36079, 2), 17, 0xd10d6d819a0384ed12890⟩,
  ⟨(18, 36079, 3), 17, 0x81184a818a6284ed42826⟩,
  ⟨(18, 36079, 4), 17, 0xa0b46d505a71a081490f0⟩,
  ⟨(18, 36079, 7), 17, 0x1010ccd82e005055011c8d⟩,
  ⟨(18, 36079, 8), 16, 0x408c2540c53142a81826⟩,
  ⟨(18, 36079, 9), 17, 0x70c0703860a1a4814114d⟩,
  ⟨(18, 36079, 10), 17, 0x168c4a801035060912a09⟩,
  ⟨(18, 36079, 11), 17, 0x81184a818a62aa07225ab⟩
]

private theorem aPrefixPointWords1_checked : aPrefixPointWords1.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords2 : List CosetSolutionWord := [
  ⟨(48, 7432, 0), 17, 0x4b481511a903c0d14408⟩,
  ⟨(48, 7432, 3), 17, 0x43481385a82bcad1c4a9⟩,
  ⟨(48, 7432, 7), 17, 0x4920d3b48888a2478228⟩,
  ⟨(48, 7432, 10), 17, 0xb1a490304c4815614a010⟩,
  ⟨(92, 7413, 0), 17, 0x24b481511a903c0d14408⟩,
  ⟨(92, 7413, 1), 17, 0x6aa216854f490286a82f⟩,
  ⟨(92, 7413, 2), 17, 0x15960150da90ada60b406⟩,
  ⟨(92, 7413, 3), 17, 0x243481385a82bcad1c4a9⟩,
  ⟨(92, 7413, 4), 17, 0x1314e43b4492ae0669121⟩,
  ⟨(92, 7413, 5), 17, 0x24348139206715c160dc8⟩,
  ⟨(92, 7413, 9), 17, 0x688e46892d8208a8094d⟩,
  ⟨(92, 7413, 10), 17, 0x24920d3b48888a2478228⟩,
  ⟨(92, 7413, 11), 17, 0x24060d3c08803c0d14408⟩,
  ⟨(240, 23032, 0), 17, 0x5c0815120b1305003846⟩,
  ⟨(240, 23032, 2), 17, 0x5920d3c086701c4609c6⟩,
  ⟨(240, 23032, 3), 17, 0x34081386061b0702b86b⟩
]

private theorem aPrefixPointWords2_checked : aPrefixPointWords2.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords3 : List CosetSolutionWord := [
  ⟨(240, 23032, 5), 17, 0x2800e48016d8188a68150⟩,
  ⟨(240, 23032, 6), 17, 0x140ce43c00b1a5a881161⟩,
  ⟨(240, 23032, 7), 17, 0x281e24690ee341ab8282e⟩,
  ⟨(240, 23032, 8), 17, 0x3060d3b4861305003846⟩,
  ⟨(240, 23032, 9), 17, 0x340813860b701c4609c6⟩,
  ⟨(240, 23032, 10), 17, 0x148da15160b0a6080c048⟩,
  ⟨(620, 22893, 0), 17, 0x25c0815120b1305003846⟩,
  ⟨(620, 22893, 1), 17, 0x25920d3c086701c4609c6⟩,
  ⟨(620, 22893, 2), 17, 0x92ac8d4050468d215984d⟩,
  ⟨(620, 22893, 3), 17, 0x234081386061b0702b86b⟩,
  ⟨(720, 7609, 3), 17, 0xd0a60b09e0d314c239504⟩,
  ⟨(720, 9352, 2), 17, 0x71c02a02da3384ed14161⟩,
  ⟨(720, 9352, 7), 17, 0xa1b42701a0350550134c1⟩,
  ⟨(720, 13249, 3), 17, 0x481da922c305900e0404c⟩,
  ⟨(720, 13249, 8), 16, 0x69c88091205403019c2d⟩,
  ⟨(720, 13249, 11), 16, 0x69c896c100804e08120a⟩
]

private theorem aPrefixPointWords3_checked : aPrefixPointWords3.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords4 : List CosetSolutionWord := [
  ⟨(720, 18241, 0), 17, 0x81a48b241212ac4724150⟩,
  ⟨(720, 20929, 0), 17, 0x46916d484f06a06801c66⟩,
  ⟨(720, 20929, 1), 17, 0xd385405408d29a0d5854d⟩,
  ⟨(720, 20929, 4), 17, 0x105110d8246d3a88a2c027⟩,
  ⟨(720, 20929, 5), 17, 0xd385405408d2ac813054d⟩,
  ⟨(720, 20929, 6), 17, 0x724010511a711a0d5854d⟩,
  ⟨(720, 20929, 8), 16, 0x81c2b090c23c0302a82d⟩,
  ⟨(720, 20929, 9), 17, 0xd3912d820703a8872b42a⟩,
  ⟨(720, 20929, 10), 17, 0x724010511a712c813054d⟩,
  ⟨(720, 21889, 1), 17, 0xd510cd82cb03a88a1b48a⟩,
  ⟨(720, 21889, 8), 17, 0xd3852122007685a129c2d⟩,
  ⟨(720, 21889, 10), 17, 0x103916d818ad3a8871c087⟩,
  ⟨(720, 21889, 11), 17, 0xd3850d8240d0a8448120a⟩,
  ⟨(720, 22489, 3), 17, 0x622030204f0698a611ca8⟩,
  ⟨(720, 22489, 8), 16, 0x69c2b090c03b42d1a88d⟩,
  ⟨(740, 7608, 8), 17, 0xd391012240a0c00a10da7⟩
]

private theorem aPrefixPointWords4_checked : aPrefixPointWords4.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords5 : List CosetSolutionWord := [
  ⟨(740, 18240, 0), 17, 0x1054087024615c08922ca6⟩,
  ⟨(740, 20214, 8), 17, 0xd3916d818476860282827⟩,
  ⟨(740, 20229, 11), 17, 0x1038521219455408d1a890⟩,
  ⟨(740, 21888, 0), 17, 0x709c890a02d4904614008⟩,
  ⟨(740, 21888, 1), 17, 0xa0c0b0505aa12481410ed⟩,
  ⟨(740, 21888, 2), 17, 0x10390c122c6d3a88a0342a⟩,
  ⟨(740, 21888, 7), 17, 0xd51161218703a88704027⟩,
  ⟨(740, 21888, 8), 17, 0xd38521220070b407015a7⟩,
  ⟨(740, 21888, 10), 17, 0x10384e53b4902a20d490ed⟩,
  ⟨(740, 21888, 11), 17, 0xd3850d8244a812022282d⟩,
  ⟨(740, 22488, 0), 17, 0x1384c4341213b44614008⟩,
  ⟨(740, 22488, 11), 16, 0x69c266c1625409001c8d⟩,
  ⟨(740, 30336, 3), 17, 0x10015a248a070b570540a6⟩,
  ⟨(1032, 8404, 0), 17, 0xa1416d8200729e0080da5⟩,
  ⟨(1032, 8404, 2), 17, 0xc339415310e018274852d⟩,
  ⟨(1032, 8404, 3), 17, 0xb0a03059200491435b4a7⟩
]

private theorem aPrefixPointWords5_checked : aPrefixPointWords5.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords6 : List CosetSolutionWord := [
  ⟨(1032, 8404, 4), 16, 0x395a56a45022c8781849⟩,
  ⟨(1032, 8404, 6), 17, 0xc339415310e02e085052d⟩,
  ⟨(1032, 8404, 7), 17, 0x36a84d1284b19c4d12c86⟩,
  ⟨(1032, 8404, 10), 17, 0x822e08821a268cc080d67⟩,
  ⟨(1032, 8404, 11), 17, 0xc339415310e018268194d⟩,
  ⟨(1032, 14110, 2), 17, 0x62ada9228a812da98182d⟩,
  ⟨(1032, 14110, 3), 17, 0x9135703112438d6038c0d⟩,
  ⟨(1032, 14110, 4), 17, 0x4540a922904809701c00b⟩,
  ⟨(1032, 14110, 6), 17, 0x8128486a0692188d821a5⟩,
  ⟨(1032, 14110, 7), 17, 0x62ada9228a8118890ac2d⟩,
  ⟨(1032, 14110, 8), 17, 0x338ce44086d1c16d39170⟩,
  ⟨(1032, 14110, 11), 17, 0x2225e8629c6791a45b429⟩,
  ⟨(1032, 18541, 6), 17, 0xb82886818072c00b2a8f0⟩,
  ⟨(1032, 18541, 8), 17, 0xd595a438d426a46138505⟩,
  ⟨(1032, 18541, 9), 17, 0x10184e50a009034262c046⟩,
  ⟨(1032, 22651, 9), 17, 0x4360b605a7891a43c4e1⟩
]

private theorem aPrefixPointWords6_checked : aPrefixPointWords6.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords7 : List CosetSolutionWord := [
  ⟨(1052, 22425, 1), 17, 0x12284d120aa0406a81889⟩,
  ⟨(1052, 22425, 9), 17, 0xa68a053b56d1a08b2c0c4⟩,
  ⟨(1052, 22425, 11), 17, 0x229c6d1a4072c047819a9⟩,
  ⟨(1368, 20355, 1), 17, 0x330543391021adaa804cd⟩,
  ⟨(1368, 20355, 3), 17, 0x6a4905c1a0494e3580c4⟩,
  ⟨(1368, 20355, 5), 17, 0x6a42982d913b05123c0f⟩,
  ⟨(1368, 20355, 6), 17, 0xf02a2b89c0e139ea61151⟩,
  ⟨(1368, 20355, 10), 17, 0x822200801a33c086098aa⟩,
  ⟨(1368, 22402, 2), 17, 0x8809ab041026a49031122⟩,
  ⟨(1368, 22402, 4), 17, 0x711502800cd2ac2482089⟩,
  ⟨(1368, 22402, 5), 17, 0xd0a82d40523501254c0c4⟩,
  ⟨(1368, 22402, 6), 17, 0x4509a24154080ccb09a08⟩,
  ⟨(1368, 22402, 7), 16, 0x6a890404c03c0114b56f⟩,
  ⟨(1388, 8523, 0), 16, 0x40d215c0f0308c30a887⟩,
  ⟨(1388, 8523, 3), 16, 0x40d215c0f0308c309c2a⟩,
  ⟨(1388, 8523, 7), 16, 0x5020030d42694f0404e9⟩
]

private theorem aPrefixPointWords7_checked : aPrefixPointWords7.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart0 : List CosetSolutionWord :=
  aPrefixPointWords0 ++
  aPrefixPointWords1 ++
  aPrefixPointWords2 ++
  aPrefixPointWords3 ++
  aPrefixPointWords4 ++
  aPrefixPointWords5 ++
  aPrefixPointWords6 ++
  aPrefixPointWords7

theorem aPrefixPointWordsPart0_checked : aPrefixPointWordsPart0.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart0,
    aPrefixPointWords0_checked,
    aPrefixPointWords1_checked,
    aPrefixPointWords2_checked,
    aPrefixPointWords3_checked,
    aPrefixPointWords4_checked,
    aPrefixPointWords5_checked,
    aPrefixPointWords6_checked,
    aPrefixPointWords7_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
