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

def amPrefixRepairWords48 : List CosetSolutionWord := [
  ⟨(30503, 29833, 10), 18, 0x1a2801c04b4296850d48521⟩,
  ⟨(30503, 40168, 9), 18, 0x1a5811471a80a3122803dab⟩,
  ⟨(30503, 40168, 11), 18, 0x1c2508e35186b0ac4d2c1a8⟩,
  ⟨(30528, 2959, 1), 18, 0xee544912c0245912d4c0f0⟩,
  ⟨(30528, 2959, 10), 17, 0x25c14d0a4b12c02b21826⟩,
  ⟨(30572, 2332, 3), 18, 0x1c84b56d82c070354d1286a⟩,
  ⟨(30572, 2332, 10), 18, 0x1ca22c243008a240ad53427⟩,
  ⟨(30572, 13356, 0), 17, 0x809804356d2408882486⟩,
  ⟨(30842, 12540, 3), 18, 0xc28010c0220b0c101240f0⟩,
  ⟨(30842, 17451, 3), 18, 0x1c7099b0584672406d3c150⟩,
  ⟨(31032, 34121, 0), 18, 0x1e1882026088781826819aa⟩,
  ⟨(31032, 34121, 2), 18, 0x1a03b4815340e1450d5408c⟩,
  ⟨(31032, 34121, 4), 18, 0x1e1882026088a6ada60adaa⟩,
  ⟨(31032, 34121, 5), 18, 0x6c240f12c40980489825a4⟩,
  ⟨(31220, 7260, 3), 18, 0x1c65b50d8200a034ed11c67⟩,
  ⟨(31220, 7260, 9), 18, 0x1ca0a5b040db05120281e07⟩,
]

private theorem amPrefixRepairWords48_checked :
    amPrefixRepairWords48.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords49 : List CosetSolutionWord := [
  ⟨(31220, 7260, 11), 18, 0x1c65b521224aa2c0f019c4a⟩,
  ⟨(31220, 18148, 0), 17, 0x8098222204811015c0e1⟩,
  ⟨(31274, 20399, 1), 18, 0x6f0c4ac020260a208825a1⟩,
  ⟨(31274, 20399, 4), 17, 0x378625609104852458501⟩,
  ⟨(31274, 20399, 9), 18, 0x6f0c4ac020260a2090a1a1⟩,
  ⟨(31274, 22428, 0), 18, 0x10334ac2a0303852d49206⟩,
  ⟨(31274, 22428, 2), 18, 0x1ca299a769a092a4286a427⟩,
  ⟨(31274, 22428, 9), 18, 0x1cb688868248930c2609c68⟩,
  ⟨(31274, 22428, 10), 18, 0x10334ac2a0305110441206⟩,
  ⟨(31281, 7368, 0), 18, 0x1ca6815050d2358da92ac70⟩,
  ⟨(31281, 7368, 3), 18, 0x1c2505a36957021d7043424⟩,
  ⟨(31281, 7368, 4), 18, 0x1c2505a369570219444b424⟩,
  ⟨(31281, 7368, 5), 18, 0x1098862b030471b54268d80⟩,
  ⟨(31281, 7368, 9), 18, 0x1013803395a8225a609da1⟩,
  ⟨(31281, 7368, 10), 18, 0x1c2505a3694c1821a653424⟩,
  ⟨(31281, 7368, 11), 18, 0x1013803395a98248b09da1⟩,
]

private theorem amPrefixRepairWords49_checked :
    amPrefixRepairWords49.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords50 : List CosetSolutionWord := [
  ⟨(31281, 18391, 2), 18, 0x4d2340c1416d5b42621e01⟩,
  ⟨(31281, 18391, 4), 18, 0x1c0690e0380cd0994448490⟩,
  ⟨(31281, 18391, 8), 18, 0x4d2340c140c4591ab21e01⟩,
  ⟨(31281, 39271, 1), 18, 0x1c9234692b5235404369c4b⟩,
  ⟨(31281, 39271, 9), 18, 0x16e0b6288989001a0921e04⟩,
  ⟨(31281, 39271, 10), 18, 0xe34b94c51da762ca760126⟩,
  ⟨(31284, 30045, 0), 18, 0x1c0385a568d6d5060b81164⟩,
  ⟨(31284, 30045, 5), 18, 0x1c0385a568cc43c08b234c4⟩,
  ⟨(31284, 38493, 0), 18, 0x1814c16259140509aa13564⟩,
  ⟨(31284, 38493, 2), 18, 0x1900a86d588e4814f03b40b⟩,
  ⟨(31284, 38493, 3), 18, 0x2f2442c1b40534144585a8⟩,
  ⟨(31284, 38493, 5), 18, 0x2e544f114005340e134029⟩,
  ⟨(31284, 38493, 11), 18, 0x1c049101514ea6a17021882⟩,
  ⟨(31290, 4012, 5), 18, 0x1310c0315b0465402d09c90⟩,
  ⟨(31290, 4012, 9), 18, 0x1310c0315b048500b0508a7⟩,
  ⟨(31290, 9009, 0), 18, 0x1c62b4496960a22486225a1⟩,
]

private theorem amPrefixRepairWords50_checked :
    amPrefixRepairWords50.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords51 : List CosetSolutionWord := [
  ⟨(31290, 9009, 4), 18, 0x1c35090a128472b550305a9⟩,
  ⟨(31290, 9009, 7), 18, 0x4d4c06c2a42d3b501311a8⟩,
  ⟨(31290, 9009, 8), 18, 0xc28010c111a13c0d04c088⟩,
  ⟨(31290, 9009, 9), 18, 0xc28010c111a13c164491a9⟩,
  ⟨(31290, 9009, 11), 18, 0x4d4c06c2a42d5413033429⟩,
  ⟨(31295, 30856, 2), 18, 0x1c4509aa1ac30391614104d⟩,
  ⟨(31295, 30856, 3), 18, 0x170141300b8a8010cd34102⟩,
  ⟨(31295, 30856, 9), 18, 0x18a0286d2c02b2b40d2c16d⟩,
  ⟨(31295, 30856, 11), 18, 0x1c880943308f0484aa010ea⟩,
  ⟨(31295, 37217, 2), 18, 0x1c450ced11da90c0c15900d⟩,
  ⟨(31295, 37217, 5), 18, 0x8c131310a5c18a8303c089⟩,
  ⟨(31295, 37217, 8), 17, 0x111298a781904914d3b8d0⟩,
  ⟨(31364, 7816, 11), 18, 0x2006058a0a8f0018b029d8a⟩,
  ⟨(31634, 13358, 0), 18, 0x4d2340c01c288248669141⟩,
  ⟨(31634, 13358, 11), 18, 0x4d2340c01888491a624110⟩,
  ⟨(31634, 18153, 0), 18, 0x1ca219b058d41695a16aa04⟩,
]

private theorem amPrefixRepairWords51_checked :
    amPrefixRepairWords51.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords52 : List CosetSolutionWord := [
  ⟨(31634, 18153, 8), 18, 0x1c82c0254c046805703120a⟩,
  ⟨(31634, 30939, 7), 18, 0x1c709c070b44d0a0814b544⟩,
  ⟨(31634, 30940, 10), 18, 0xc26952c1c02b825b00a1a7⟩,
  ⟨(31634, 40092, 10), 18, 0x1ca0a84a0b40d0ac81334e4⟩,
  ⟨(31634, 40099, 7), 18, 0x1c72286a0b4ad0a48144144⟩,
  ⟨(31940, 35760, 0), 18, 0x6f0c4ac12c8b236066aa01⟩,
  ⟨(32472, 21224, 4), 18, 0x1a2801c2535104920169d30⟩,
  ⟨(32660, 17795, 6), 18, 0xcc3898961daa819ab0ac8d⟩,
  ⟨(33050, 14372, 11), 18, 0x1a2801c2591b03ada868607⟩,
  ⟨(33050, 37409, 8), 17, 0x80980411b0429ab6860a⟩,
  ⟨(33066, 9357, 5), 18, 0x1c21adb0434ad0b5433b490⟩,
  ⟨(33066, 9357, 6), 18, 0x1c21a0244c0b00c0e254030⟩,
  ⟨(33066, 19341, 0), 18, 0x1c0299b05b44d386072b427⟩,
  ⟨(33066, 19341, 2), 18, 0x1c02a1b04c0100b4e11c08a⟩,
  ⟨(33066, 19341, 3), 18, 0x1c802846688896988d4860a⟩,
  ⟨(33066, 19341, 7), 18, 0x60b4ac185a682426240c1⟩,
]

private theorem amPrefixRepairWords52_checked :
    amPrefixRepairWords52.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords53 : List CosetSolutionWord := [
  ⟨(33066, 19341, 8), 18, 0x1c70150d8260581c2729c90⟩,
  ⟨(33066, 36088, 0), 18, 0x1c21a5b04340d5060a1b42a⟩,
  ⟨(33066, 36088, 1), 18, 0x1c21adb0340500b5412c087⟩,
  ⟨(33066, 36088, 3), 18, 0x1cb11c09680866a48d30607⟩,
  ⟨(33066, 36088, 10), 18, 0x1c21a02449da26860713427⟩,
  ⟨(33066, 36088, 11), 18, 0x1ca10d6d81a038282a1a890⟩,
  ⟨(33066, 39808, 4), 18, 0x1c02a1b05b46d0b4e553490⟩,
  ⟨(33066, 39808, 9), 18, 0x1c02ac24340700c1403c030⟩,
  ⟨(33468, 16686, 3), 18, 0x1a2801c0440ed4110d4848b⟩,
  ⟨(33479, 15125, 2), 17, 0x79da13c02d3958388182⟩,
  ⟨(33479, 15125, 10), 18, 0x9111dd15142f511b12442e⟩,
  ⟨(33479, 31649, 0), 18, 0x1c2691425092d0ac274b604⟩,
  ⟨(33479, 31649, 11), 18, 0x1c269142508eb811645b604⟩,
  ⟨(33479, 32297, 11), 18, 0x10134500380d4b50d0a42a⟩,
  ⟨(33479, 40173, 5), 18, 0x2c5c448729d132a0b09c28⟩,
  ⟨(33479, 40173, 7), 18, 0xe47a9e13c087715213b448⟩,
]

private theorem amPrefixRepairWords53_checked :
    amPrefixRepairWords53.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords54 : List CosetSolutionWord := [
  ⟨(33479, 40173, 8), 18, 0x1c62c068680f0234c46ac89⟩,
  ⟨(33479, 40173, 11), 18, 0x1c0385a568cca68564585b0⟩,
  ⟨(34608, 35527, 1), 18, 0x2c5c4487a024385a6819a4⟩,
  ⟨(34608, 35527, 10), 18, 0x2e544f12b424311104354d⟩,
  ⟨(34800, 4351, 0), 18, 0xcc12585614c181e0980489⟩,
  ⟨(34850, 17657, 3), 17, 0x80982226013ac2b81da1⟩,
  ⟨(34852, 30861, 11), 18, 0x1430a8501a8c2381e802209⟩,
  ⟨(34857, 24216, 9), 18, 0x1aa7b54f128e05018181568⟩,
  ⟨(34860, 3717, 11), 17, 0x305a5615013b48d825b0⟩,
  ⟨(34871, 33048, 4), 17, 0x305a56152d21da768561⟩,
  ⟨(34890, 4369, 4), 18, 0x1e164451439502242a23171⟩,
  ⟨(34890, 4369, 5), 18, 0xac0b86c01da16c0c131164⟩,
  ⟨(34890, 4369, 7), 18, 0xb13bc6c01da16c0c15b4c4⟩,
  ⟨(34890, 4369, 9), 18, 0x11408cc045ab8182621829⟩,
  ⟨(34890, 4369, 10), 18, 0xe3b4071390e5348c09c8f⟩,
  ⟨(35644, 29136, 3), 18, 0xcb2a621781a929de1884f0⟩,
]

private theorem amPrefixRepairWords54_checked :
    amPrefixRepairWords54.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords55 : List CosetSolutionWord := [
  ⟨(35644, 29136, 11), 18, 0x100501e062c2769e0154488⟩,
  ⟨(36460, 2229, 0), 17, 0x809806a0266c0e46a1a7⟩,
  ⟨(36460, 2229, 2), 17, 0x809806a5ab6c1418220a⟩,
  ⟨(36460, 2229, 5), 17, 0x809806a5a6090f02260a⟩,
  ⟨(36460, 2229, 6), 17, 0x809806a5a621e044c150⟩,
  ⟨(36460, 2229, 8), 17, 0x26912360da14910923530⟩,
  ⟨(36460, 2229, 11), 17, 0x809806a028240ed819a7⟩,
  ⟨(36460, 8080, 0), 17, 0x80982241104b488540f0⟩,
  ⟨(36460, 8080, 4), 18, 0x4d2246c2a9a1220890a089⟩,
  ⟨(36460, 13000, 10), 17, 0x8098069d704408881db0⟩,
  ⟨(36460, 13000, 11), 17, 0x809806a026511a981db0⟩,
  ⟨(36460, 34965, 2), 18, 0x101300434024512098056d⟩,
  ⟨(36460, 34965, 5), 17, 0x809806a608241015b60b⟩,
  ⟨(36460, 34965, 7), 18, 0x10334ac1a8290b50430486⟩,
  ⟨(36468, 10222, 3), 18, 0xc3922a3b4e13962770220⟩,
  ⟨(36479, 849, 3), 18, 0x1a2801c0335615b48d4c161⟩,
]

private theorem amPrefixRepairWords55_checked :
    amPrefixRepairWords55.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWordsPart6 : List CosetSolutionWord :=
  amPrefixRepairWords48 ++
  amPrefixRepairWords49 ++
  amPrefixRepairWords50 ++
  amPrefixRepairWords51 ++
  amPrefixRepairWords52 ++
  amPrefixRepairWords53 ++
  amPrefixRepairWords54 ++
  amPrefixRepairWords55

theorem amPrefixRepairWordsPart6_checked : amPrefixRepairWordsPart6.all (CosetSolutionWord.check [14, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, amPrefixRepairWordsPart6,
    amPrefixRepairWords48_checked,
    amPrefixRepairWords49_checked,
    amPrefixRepairWords50_checked,
    amPrefixRepairWords51_checked,
    amPrefixRepairWords52_checked,
    amPrefixRepairWords53_checked,
    amPrefixRepairWords54_checked,
    amPrefixRepairWords55_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
