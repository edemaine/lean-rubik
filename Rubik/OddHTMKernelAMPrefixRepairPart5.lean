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

def amPrefixRepairWords40 : List CosetSolutionWord := [
  ⟨(26226, 13367, 3), 18, 0x1a2801c06854d09826819a7⟩,
  ⟨(26226, 13367, 4), 17, 0x661c4c4b20151121334c4⟩,
  ⟨(26226, 13367, 5), 17, 0x809805342b81101590e1⟩,
  ⟨(26226, 13367, 7), 18, 0xcc38989640e13353053504⟩,
  ⟨(26226, 13367, 8), 17, 0x661c4c4b2013850d5b4c4⟩,
  ⟨(26226, 13367, 11), 17, 0x809803c08623510310e1⟩,
  ⟨(26226, 18154, 0), 18, 0x1a2801c23b4290c16d484e1⟩,
  ⟨(26226, 18154, 1), 17, 0x8098268550221a90a1aa⟩,
  ⟨(26226, 18154, 3), 17, 0x80982684ed0a429825aa⟩,
  ⟨(26226, 18154, 4), 17, 0x80982684ed0a42822207⟩,
  ⟨(26226, 18154, 5), 18, 0x10130aa00d2d82c886ac28⟩,
  ⟨(26226, 18154, 8), 17, 0x8098268550224896a607⟩,
  ⟨(26226, 18154, 10), 18, 0xc28010c01c266914d40530⟩,
  ⟨(26226, 18154, 11), 17, 0x661c4c4b204691100a608⟩,
  ⟨(26226, 34452, 1), 18, 0x1a2801c5540055c1014b48a⟩,
  ⟨(26226, 34452, 3), 18, 0x101302369c435c0c458607⟩,
]

private theorem amPrefixRepairWords40_checked :
    amPrefixRepairWords40.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords41 : List CosetSolutionWord := [
  ⟨(26226, 34452, 8), 17, 0x809805b42d3c02b6c088⟩,
  ⟨(26226, 34452, 10), 17, 0x80980311a45120b091a9⟩,
  ⟨(26226, 35835, 2), 18, 0x4d2340c02daa0c16d23428⟩,
  ⟨(26226, 35835, 3), 18, 0x4d2340c02da7234c168609⟩,
  ⟨(26226, 35835, 7), 18, 0x1a2801c069144411104342a⟩,
  ⟨(26226, 35835, 11), 18, 0x1a2801c24342d540286c08b⟩,
  ⟨(26520, 7267, 3), 18, 0xd390e360d70090cd81124⟩,
  ⟨(26520, 7267, 7), 18, 0x1c72182458a0721c2382a0a⟩,
  ⟨(26520, 18147, 0), 18, 0x1a2801c25b50d2408b81889⟩,
  ⟨(26570, 4731, 0), 17, 0x9799a88ad808188b0ada4⟩,
  ⟨(26570, 4731, 1), 18, 0x12f335115b01042826819a4⟩,
  ⟨(26570, 4731, 6), 18, 0xcc389897402d429a823609⟩,
  ⟨(26570, 4731, 7), 18, 0xcc389897402d590eb23609⟩,
  ⟨(26570, 9730, 2), 18, 0x81b46d09da2605655954c⟩,
  ⟨(26570, 9730, 5), 18, 0x1a5885e370170304c440561⟩,
  ⟨(26570, 9730, 6), 18, 0x1a5885e3700e15911048541⟩,
]

private theorem amPrefixRepairWords41_checked :
    amPrefixRepairWords41.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords42 : List CosetSolutionWord := [
  ⟨(26572, 32300, 1), 18, 0x1c43954d029a60c1214104d⟩,
  ⟨(26572, 32300, 4), 18, 0x480980c02601810c181a0a⟩,
  ⟨(26572, 32300, 11), 18, 0x1133cc3894ed591a70b826⟩,
  ⟨(26572, 35781, 1), 18, 0x4e315458a626686062248d⟩,
  ⟨(26572, 35781, 3), 18, 0x9140877aa058a0902302f⟩,
  ⟨(26572, 35781, 6), 18, 0x10221e272448a614d12a8e4⟩,
  ⟨(26572, 35781, 8), 18, 0x142396053916578d41838cd⟩,
  ⟨(26577, 29440, 0), 18, 0x4d2246c2c087698880ac8b⟩,
  ⟨(26577, 29440, 1), 18, 0x19009cad4014480d5053448⟩,
  ⟨(26577, 29440, 3), 18, 0x4d2246c2c08a8182982da6⟩,
  ⟨(26577, 29440, 4), 18, 0xf133c916a8e46a5ed1c166⟩,
  ⟨(26577, 29440, 8), 18, 0x103811a25b0ad510e482090⟩,
  ⟨(26577, 33472, 0), 18, 0x4d2246c2a5a441161540c1⟩,
  ⟨(26577, 33472, 4), 18, 0x101306d00d0d3351034161⟩,
  ⟨(26580, 7369, 0), 18, 0x4682030130086c0c4425a8⟩,
  ⟨(26580, 7369, 3), 18, 0x1c62c0686814d0c17022e09⟩,
]

private theorem amPrefixRepairWords42_checked :
    amPrefixRepairWords42.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords43 : List CosetSolutionWord := [
  ⟨(26580, 7369, 4), 18, 0x468203013007584866a9a8⟩,
  ⟨(26580, 7369, 5), 18, 0x1c0385a568d1021d2433424⟩,
  ⟨(26580, 7369, 6), 18, 0x2c5c448729d1434d03c0ca⟩,
  ⟨(26580, 7369, 7), 18, 0xe47a9e13c087715213b449⟩,
  ⟨(26580, 7369, 8), 18, 0x1c62c0686814d0c0c182c28⟩,
  ⟨(26580, 18390, 1), 18, 0x1c0385a569608690c1311b0⟩,
  ⟨(26580, 18390, 5), 18, 0x1c2691425092d09d2430490⟩,
  ⟨(26580, 18390, 11), 18, 0x1c269142508eb810d058490⟩,
  ⟨(26580, 23718, 2), 18, 0xe151229111b03ae0709848⟩,
  ⟨(26580, 23718, 6), 18, 0x6c09de47a882505e439526⟩,
  ⟨(26580, 23718, 7), 18, 0x1884960240d700154053560⟩,
  ⟨(26586, 20366, 0), 18, 0xcc3898961e0a22da148530⟩,
  ⟨(26586, 20366, 5), 18, 0xcc38989604f03288d40530⟩,
  ⟨(26586, 20366, 6), 18, 0xcc38989604f04b42653510⟩,
  ⟨(26586, 20366, 8), 18, 0xcc38989604cb2220443510⟩,
  ⟨(26586, 20366, 10), 18, 0xcc38989605090a1a148530⟩,
]

private theorem amPrefixRepairWords43_checked :
    amPrefixRepairWords43.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords44 : List CosetSolutionWord := [
  ⟨(26586, 20366, 11), 18, 0xcc38989604f04060981950⟩,
  ⟨(26586, 22411, 4), 18, 0x1113402c5c4066c16d3914d⟩,
  ⟨(26586, 22411, 6), 18, 0x1c1306035b6012a82548961⟩,
  ⟨(26610, 2256, 4), 18, 0x1e93b88f0bcc14922c308ce⟩,
  ⟨(26610, 2256, 5), 18, 0x221881a62b103801a851130⟩,
  ⟨(26610, 2256, 6), 18, 0x1c250da7684eb80901581a8⟩,
  ⟨(26610, 2256, 7), 18, 0x1c62ac26218a1390f0219a2⟩,
  ⟨(26610, 2256, 10), 17, 0xe31564591654340581e03⟩,
  ⟨(27240, 30841, 0), 18, 0x1c161222305500b1e70456c⟩,
  ⟨(27452, 30486, 0), 18, 0xee544911b4245b5044b54d⟩,
  ⟨(27690, 30600, 1), 17, 0x6134a9615614060881c24⟩,
  ⟨(27690, 30600, 2), 18, 0xc26952c299a8685613c0e4⟩,
  ⟨(27690, 30600, 5), 18, 0xc26952c299a9234c13b541⟩,
  ⟨(27690, 30600, 6), 18, 0xc26952c299a9234c1540e1⟩,
  ⟨(27690, 30600, 9), 18, 0xc26952c29d244c08981c24⟩,
  ⟨(27980, 3630, 2), 18, 0x6e5348f2c4098048822201⟩,
]

private theorem amPrefixRepairWords44_checked :
    amPrefixRepairWords44.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords45 : List CosetSolutionWord := [
  ⟨(27980, 3630, 7), 18, 0x1e1882026088782e0622e0a⟩,
  ⟨(28034, 20948, 3), 18, 0x1a2801c021a0142828829a1⟩,
  ⟨(28036, 37969, 5), 18, 0x1a2485a370ccd229aa68501⟩,
  ⟨(28041, 4408, 8), 18, 0x1a2485a370d615348d819b0⟩,
  ⟨(28044, 24913, 6), 17, 0x78b4f1028e2389c180d68⟩,
  ⟨(28055, 35776, 8), 18, 0x1d042e011a08a12c4439601⟩,
  ⟨(29428, 738, 1), 18, 0x1e780cee788f05406d38180⟩,
  ⟨(29428, 738, 7), 18, 0x512386a70e0a811e12346c⟩,
  ⟨(29428, 34552, 4), 18, 0x10130233806d5b4d04c0f0⟩,
  ⟨(29428, 34552, 8), 18, 0x1c2505a3694e968504405b0⟩,
  ⟨(29428, 34552, 10), 18, 0x1013803395a9821ab81c30⟩,
  ⟨(29428, 34552, 11), 18, 0x1c25120380e060b5304b424⟩,
  ⟨(29428, 36596, 0), 18, 0x1c0690e0380cd0a02653604⟩,
  ⟨(29428, 36596, 8), 18, 0x1c0690e03810a8110443604⟩,
  ⟨(29428, 37220, 8), 18, 0x10138ea8160822604490e4⟩,
  ⟨(29433, 16687, 3), 17, 0x809825c14d5916d30488⟩,
]

private theorem amPrefixRepairWords45_checked :
    amPrefixRepairWords45.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords46 : List CosetSolutionWord := [
  ⟨(29568, 9739, 0), 17, 0x809825410d41101585a8⟩,
  ⟨(29568, 9739, 2), 17, 0x809823b52149101585a8⟩,
  ⟨(29568, 9739, 10), 17, 0x809823b5104b5105c029⟩,
  ⟨(29588, 21203, 4), 17, 0xb810c48316d53050514c5⟩,
  ⟨(29588, 31826, 0), 18, 0x1c22acb0118080b5414c028⟩,
  ⟨(29834, 9928, 5), 18, 0x10130a7680705c10d40607⟩,
  ⟨(29834, 9928, 6), 17, 0x80982590cd591100b608⟩,
  ⟨(29834, 19936, 0), 18, 0x1a2801c243424511a9091a9⟩,
  ⟨(29834, 19936, 1), 18, 0x1c02a1b04b4670aa0281c87⟩,
  ⟨(29834, 19936, 3), 18, 0x1a2801c2491b054088091a9⟩,
  ⟨(29834, 19936, 10), 18, 0x1c02ac2442a02805aa14087⟩,
  ⟨(29834, 31077, 0), 17, 0x809805b424391a6091a6⟩,
  ⟨(29834, 31077, 2), 18, 0x1c21adb0334aa09e008288a⟩,
  ⟨(29834, 31077, 3), 17, 0x80980311b03c08b091a6⟩,
  ⟨(29834, 31077, 7), 18, 0x1c21a02459e00805a70408a⟩,
  ⟨(29834, 34077, 4), 18, 0x1c70c0e0385a05c1ab6acd0⟩,
]

private theorem amPrefixRepairWords46_checked :
    amPrefixRepairWords46.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWords47 : List CosetSolutionWord := [
  ⟨(29834, 34077, 9), 18, 0x1a2801c04112d411700b60b⟩,
  ⟨(29850, 14993, 1), 18, 0x4d4c06c1a1a60a8298242d⟩,
  ⟨(29850, 14993, 10), 18, 0x4d4c06c1a4866a9a90a02d⟩,
  ⟨(29850, 32276, 2), 18, 0x1c0299b059e05806072b48a⟩,
  ⟨(29850, 32276, 7), 18, 0x6d384e060cc433430225a4⟩,
  ⟨(30120, 14669, 0), 18, 0x1c33814d2b5653352233470⟩,
  ⟨(30120, 17912, 6), 18, 0x1a2801c0229a8224300c12d⟩,
  ⟨(30140, 33900, 0), 18, 0x1c02a4b00a84a041018188a⟩,
  ⟨(30140, 33900, 2), 18, 0x1310c0315b04669144685a7⟩,
  ⟨(30140, 33900, 10), 18, 0x1310c0315b0465402d0a82d⟩,
  ⟨(30498, 12794, 3), 18, 0x1cb6ac89689a702da68220a⟩,
  ⟨(30498, 12794, 4), 18, 0x4d2340c0414d4b6045b56d⟩,
  ⟨(30498, 12794, 5), 18, 0x1a91ba0550186604e981c24⟩,
  ⟨(30503, 24217, 11), 18, 0x1a2801c24b4eb6a42d405a8⟩,
  ⟨(30503, 29833, 6), 18, 0x60a04c02208240244c02a⟩,
  ⟨(30503, 29833, 8), 18, 0x1a2801c0406090c12d48521⟩,
]

private theorem amPrefixRepairWords47_checked :
    amPrefixRepairWords47.all (CosetSolutionWord.check [14, 2] 18) = true := by
  decide +kernel

def amPrefixRepairWordsPart5 : List CosetSolutionWord :=
  amPrefixRepairWords40 ++
  amPrefixRepairWords41 ++
  amPrefixRepairWords42 ++
  amPrefixRepairWords43 ++
  amPrefixRepairWords44 ++
  amPrefixRepairWords45 ++
  amPrefixRepairWords46 ++
  amPrefixRepairWords47

theorem amPrefixRepairWordsPart5_checked : amPrefixRepairWordsPart5.all (CosetSolutionWord.check [14, 2] 18) = true := by
  simp only [List.all_append, Bool.and_self, amPrefixRepairWordsPart5,
    amPrefixRepairWords40_checked,
    amPrefixRepairWords41_checked,
    amPrefixRepairWords42_checked,
    amPrefixRepairWords43_checked,
    amPrefixRepairWords44_checked,
    amPrefixRepairWords45_checked,
    amPrefixRepairWords46_checked,
    amPrefixRepairWords47_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
