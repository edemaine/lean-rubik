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

def ahPrefixRepairWords48 : List CosetSolutionWord := [
  ⟨(30503, 29833, 10), 18, 0xc5388c36ac24805100a1a7⟩,
  ⟨(30503, 40168, 9), 18, 0xc080d630b6066ac885114d⟩,
  ⟨(30503, 40168, 11), 18, 0xc080d630b60669a0982827⟩,
  ⟨(30528, 2959, 1), 18, 0xc0688c243428218880c130⟩,
  ⟨(30528, 2959, 10), 18, 0xc0688c2334268220623570⟩,
  ⟨(30572, 2332, 3), 18, 0xc0688c268561491a66aa0a⟩,
  ⟨(30572, 2332, 10), 18, 0xc5388c3099a86982b21890⟩,
  ⟨(30572, 13356, 0), 18, 0x10280100228904352d0a207⟩,
  ⟨(30842, 12540, 3), 18, 0x10269523411a70a426229aa⟩,
  ⟨(30842, 17451, 3), 18, 0xc080d65310e1535105c0e1⟩,
  ⟨(31032, 34121, 0), 18, 0x2749140821ab804e15b524⟩,
  ⟨(31032, 34121, 2), 18, 0xe081544681040a48a800f0⟩,
  ⟨(31032, 34121, 4), 18, 0x2b015a3699a88282b80524⟩,
  ⟨(31032, 34121, 5), 18, 0x2749140821ab804e131104⟩,
  ⟨(31220, 7260, 3), 18, 0x2749142405a4441213c124⟩,
  ⟨(31220, 7260, 9), 18, 0x102801026a2045916444028⟩,
]

private theorem ahPrefixRepairWords48_checked :
    ahPrefixRepairWords48.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords49 : List CosetSolutionWord := [
  ⟨(31220, 7260, 11), 18, 0x10351502804d0335646ada8⟩,
  ⟨(31220, 18148, 0), 18, 0xc550cc269c26534d05c027⟩,
  ⟨(31274, 20399, 1), 18, 0x1035150022e072357043430⟩,
  ⟨(31274, 20399, 4), 18, 0x10338105391700988b68601⟩,
  ⟨(31274, 20399, 9), 18, 0x860160582e0909c904352d⟩,
  ⟨(31274, 22428, 0), 18, 0x102801022182d411216a1a8⟩,
  ⟨(31274, 22428, 2), 18, 0x103381003806a0a0262352d⟩,
  ⟨(31274, 22428, 9), 18, 0x1028010222e01491216a1a8⟩,
  ⟨(31274, 22428, 10), 18, 0x10280102805a621e0a6a206⟩,
  ⟨(31281, 7368, 0), 18, 0x1009c6b21c678288909890⟩,
  ⟨(31281, 7368, 3), 18, 0x101481b049c101360a11148⟩,
  ⟨(31281, 7368, 4), 18, 0x1aa62e097152124170590f0⟩,
  ⟨(31281, 7368, 5), 18, 0x1028010033570385ab23490⟩,
  ⟨(31281, 7368, 9), 18, 0x1aa62e097150d81164310f0⟩,
  ⟨(31281, 7368, 10), 18, 0x103381054b48a09209221a1⟩,
  ⟨(31281, 7368, 11), 18, 0x6d0c145801646ae0181110⟩,
]

private theorem ahPrefixRepairWords49_checked :
    ahPrefixRepairWords49.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords50 : List CosetSolutionWord := [
  ⟨(31281, 18391, 2), 18, 0x1b0580e258ceb0c11023488⟩,
  ⟨(31281, 18391, 4), 18, 0x4d39145394c4684866ada1⟩,
  ⟨(31281, 18391, 8), 18, 0x10280100584d0385ab0b48d⟩,
  ⟨(31281, 39271, 1), 18, 0x1403244858a01514e15404b⟩,
  ⟨(31281, 39271, 9), 18, 0x10351502690cd490c1825a9⟩,
  ⟨(31281, 39271, 10), 18, 0x20758109234503b426684c0⟩,
  ⟨(31284, 30045, 0), 17, 0x1484e2684cd5911059141⟩,
  ⟨(31284, 30045, 5), 17, 0x1484e2684cd34101304e1⟩,
  ⟨(31284, 38493, 0), 17, 0x4310e26850143564490e1⟩,
  ⟨(31284, 38493, 2), 17, 0x4310e26850149170410e1⟩,
  ⟨(31284, 38493, 3), 18, 0x102695253b6098116d5350d⟩,
  ⟨(31284, 38493, 5), 17, 0x4310e268501434d0410e1⟩,
  ⟨(31284, 38493, 11), 18, 0x102695253b60b21da15c0cd⟩,
  ⟨(31290, 4012, 5), 18, 0x10351502511a4404eb0a48d⟩,
  ⟨(31290, 4012, 9), 18, 0xc5388c35c1100a1a682424⟩,
  ⟨(31290, 9009, 0), 18, 0x10280102406075c0eb691a1⟩,
]

private theorem ahPrefixRepairWords50_checked :
    ahPrefixRepairWords50.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords51 : List CosetSolutionWord := [
  ⟨(31290, 9009, 4), 18, 0xc0688c2311b043488219a8⟩,
  ⟨(31290, 9009, 7), 18, 0xc0688c25b4244b48822c29⟩,
  ⟨(31290, 9009, 8), 18, 0x102801023288d3ada9691a1⟩,
  ⟨(31290, 9009, 9), 18, 0xc0688c25b424405a9219a8⟩,
  ⟨(31290, 9009, 11), 18, 0xc0688c2311b04348982da8⟩,
  ⟨(31295, 30856, 2), 18, 0x102801006c029821a14c0e1⟩,
  ⟨(31295, 30856, 3), 18, 0x70b4aa2a164491ab8188d⟩,
  ⟨(31295, 30856, 9), 18, 0x102801006a42d2417022daa⟩,
  ⟨(31295, 30856, 11), 18, 0x2749142305a92182b69144⟩,
  ⟨(31295, 37217, 2), 18, 0x10280100685645860b81144⟩,
  ⟨(31295, 37217, 5), 18, 0x102695250b5643050438601⟩,
  ⟨(31295, 37217, 8), 18, 0x102695253402b092013b56d⟩,
  ⟨(31364, 7816, 11), 18, 0xc0688c03ada122da13c030⟩,
  ⟨(31634, 13358, 0), 18, 0xc550cc2684872260b69a0a⟩,
  ⟨(31634, 13358, 11), 18, 0xc0688c02288b0b4302248b⟩,
  ⟨(31634, 18153, 0), 18, 0xc0688c0540866988b69207⟩,
]

private theorem ahPrefixRepairWords51_checked :
    ahPrefixRepairWords51.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords52 : List CosetSolutionWord := [
  ⟨(31634, 18153, 8), 18, 0xc0688c03b4268182b805aa⟩,
  ⟨(31634, 30939, 7), 18, 0x102695230c0886988969c30⟩,
  ⟨(31634, 30940, 10), 18, 0x1033810509c2d82da609208⟩,
  ⟨(31634, 40092, 10), 18, 0x27584e06a1a4305a441164⟩,
  ⟨(31634, 40099, 7), 18, 0xc5388c53402a6ae0623544⟩,
  ⟨(31940, 35760, 0), 18, 0x102695250b608824880a9b0⟩,
  ⟨(32472, 21224, 4), 18, 0x4a11da068e055902609da3⟩,
  ⟨(32660, 17795, 6), 17, 0xa1b4e0804e24c1a821da3⟩,
  ⟨(33050, 14372, 11), 17, 0x1484e26ae090913044024⟩,
  ⟨(33050, 37409, 8), 17, 0x1584e0825ab0916d33424⟩,
  ⟨(33066, 9357, 5), 18, 0x27584e2235614c08d31170⟩,
  ⟨(33066, 9357, 6), 18, 0x102695235c08622c30511a1⟩,
  ⟨(33066, 19341, 0), 18, 0xc0688c23910481db00a1a9⟩,
  ⟨(33066, 19341, 2), 18, 0xc080d653913009124685a9⟩,
  ⟨(33066, 19341, 3), 18, 0xc0688c2505016a9b00a1a9⟩,
  ⟨(33066, 19341, 7), 18, 0x10351500440292242909c86⟩,
]

private theorem ahPrefixRepairWords52_checked :
    ahPrefixRepairWords52.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords53 : List CosetSolutionWord := [
  ⟨(33066, 19341, 8), 18, 0x10351500485a82242882a0b⟩,
  ⟨(33066, 36088, 0), 18, 0xc550cc2334268188681da9⟩,
  ⟨(33066, 36088, 1), 18, 0xc550cc23342b22c2b09c88⟩,
  ⟨(33066, 36088, 3), 18, 0xc550cc25860b6ae0609c88⟩,
  ⟨(33066, 36088, 10), 18, 0xc550cc23342682da622888⟩,
  ⟨(33066, 36088, 11), 18, 0xc550cc25860622c266a9a9⟩,
  ⟨(33066, 39808, 4), 18, 0xc080d654b4882242d51201⟩,
  ⟨(33066, 39808, 9), 18, 0x275914222424335103916d⟩,
  ⟨(33468, 16686, 3), 18, 0x70b40d12c27805b05c026⟩,
  ⟨(33479, 15125, 2), 18, 0x4d09ca90a870535300a5a1⟩,
  ⟨(33479, 15125, 10), 18, 0xc4405248282713545825aa⟩,
  ⟨(33479, 31649, 0), 18, 0x1a2811433c082341a16a209⟩,
  ⟨(33479, 31649, 11), 18, 0x702caa2c04882da7091a1⟩,
  ⟨(33479, 32297, 11), 18, 0x103381030a08b6a6044110d⟩,
  ⟨(33479, 40173, 5), 18, 0x7240a72b5414048d22609⟩,
  ⟨(33479, 40173, 7), 18, 0x4d09c4d1220b0a5a70c14d⟩,
]

private theorem ahPrefixRepairWords53_checked :
    ahPrefixRepairWords53.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords54 : List CosetSolutionWord := [
  ⟨(33479, 40173, 8), 18, 0x7240a72b4e4404900a028⟩,
  ⟨(33479, 40173, 11), 18, 0x4d09c4d12426225a7240f0⟩,
  ⟨(34608, 35527, 1), 18, 0x2910e058220669c8981161⟩,
  ⟨(34608, 35527, 10), 18, 0x275914269a080c0f043561⟩,
  ⟨(34800, 4351, 0), 18, 0x10338103335090a2016850d⟩,
  ⟨(34850, 17657, 3), 18, 0xc0688c05c0243b52469206⟩,
  ⟨(34852, 30861, 11), 18, 0x10280100334ca0920a23521⟩,
  ⟨(34857, 24216, 9), 18, 0x27484e2334286ac2b690f0⟩,
  ⟨(34860, 3717, 11), 18, 0x27591404b4260a089684ed⟩,
  ⟨(34871, 33048, 4), 18, 0x27584e24402682429810ed⟩,
  ⟨(34890, 4369, 4), 18, 0x8801603822066a88880504⟩,
  ⟨(34890, 4369, 5), 18, 0x88016038220b0a9a824124⟩,
  ⟨(34890, 4369, 7), 18, 0x24581a330c2b6a08d0c10a⟩,
  ⟨(34890, 4369, 9), 18, 0x8801603822096a82b80504⟩,
  ⟨(34890, 4369, 10), 18, 0xc5388c5586014351040521⟩,
  ⟨(35644, 29136, 3), 18, 0xc550cc2312060a49034164⟩,
]

private theorem ahPrefixRepairWords54_checked :
    ahPrefixRepairWords54.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWords55 : List CosetSolutionWord := [
  ⟨(35644, 29136, 11), 18, 0x10269525311702348709a01⟩,
  ⟨(36460, 2229, 0), 18, 0x2a22c1012c500b5616ae08⟩,
  ⟨(36460, 2229, 2), 18, 0xc5388c33060a6c086099a4⟩,
  ⟨(36460, 2229, 5), 18, 0xb00b5436890d224300b570⟩,
  ⟨(36460, 2229, 6), 18, 0x20a7a5ab88ccd8112441150⟩,
  ⟨(36460, 2229, 8), 18, 0xc0688c248524540880b430⟩,
  ⟨(36460, 2229, 11), 18, 0xc0688c24850d511a90b430⟩,
  ⟨(36460, 8080, 0), 18, 0x2448a054156d8056122a0b⟩,
  ⟨(36460, 8080, 4), 18, 0x4d2285013429219a968607⟩,
  ⟨(36460, 13000, 10), 18, 0x490a44901d60341090c101⟩,
  ⟨(36460, 13000, 11), 18, 0xc0688c24850d511a92342d⟩,
  ⟨(36460, 34965, 2), 18, 0x4d09c671a4288056d4348b⟩,
  ⟨(36460, 34965, 5), 18, 0xc550cc0811103410d22c26⟩,
  ⟨(36460, 34965, 7), 18, 0xc3392098202b2a00a0a4aa⟩,
  ⟨(36468, 10222, 3), 18, 0xc550cc04050d0a5a921827⟩,
  ⟨(36479, 849, 3), 17, 0x1584e280510490cd434ed⟩,
]

private theorem ahPrefixRepairWords55_checked :
    ahPrefixRepairWords55.all (CosetSolutionWord.check [7, 2] 18) = true := by
  decide +kernel

def ahPrefixRepairWordsPart6 : List CosetSolutionWord :=
  ahPrefixRepairWords48 ++
  ahPrefixRepairWords49 ++
  ahPrefixRepairWords50 ++
  ahPrefixRepairWords51 ++
  ahPrefixRepairWords52 ++
  ahPrefixRepairWords53 ++
  ahPrefixRepairWords54 ++
  ahPrefixRepairWords55

theorem ahPrefixRepairWordsPart6_checked : ahPrefixRepairWordsPart6.all (CosetSolutionWord.check [7, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, ahPrefixRepairWordsPart6,
    ahPrefixRepairWords48_checked,
    ahPrefixRepairWords49_checked,
    ahPrefixRepairWords50_checked,
    ahPrefixRepairWords51_checked,
    ahPrefixRepairWords52_checked,
    ahPrefixRepairWords53_checked,
    ahPrefixRepairWords54_checked,
    ahPrefixRepairWords55_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
