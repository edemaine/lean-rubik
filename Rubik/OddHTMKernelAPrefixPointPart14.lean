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

def aPrefixPointWords112 : List CosetSolutionWord := [
  ⟨(22917, 40009, 9), 17, 0x2411cb0a224331512402e⟩,
  ⟨(22917, 40009, 10), 17, 0xb69d611980d0c06d39501⟩,
  ⟨(23273, 7393, 0), 17, 0x1889a0794e502c28225a4⟩,
  ⟨(23273, 7393, 1), 17, 0x6819411ac100b47051521⟩,
  ⟨(23273, 7393, 2), 17, 0xd43404410cd028070a428⟩,
  ⟨(23273, 7393, 4), 17, 0x2491e60a5845c4ec2342f⟩,
  ⟨(23273, 7393, 6), 17, 0x86a0101c44d03c276a428⟩,
  ⟨(23273, 7393, 8), 17, 0x92a2005052230cc123501⟩,
  ⟨(23273, 31273, 2), 17, 0x2a8701a00a2b44a69828⟩,
  ⟨(23273, 31273, 7), 16, 0x21c50124a7034676ac89⟩,
  ⟨(23273, 31273, 8), 17, 0x2a8701a00a2b44a6ae09⟩,
  ⟨(23273, 31273, 10), 17, 0x438a02494e068d2822e08⟩,
  ⟨(23273, 31273, 11), 16, 0x21c50124a70346769a08⟩,
  ⟨(23388, 20685, 2), 17, 0x304881343038ce13c0aa⟩,
  ⟨(23388, 20685, 4), 17, 0x5b60903430501413c06a⟩,
  ⟨(23388, 20685, 5), 17, 0x304880a9876922a8288e⟩
]

private theorem aPrefixPointWords112_checked : aPrefixPointWords112.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords113 : List CosetSolutionWord := [
  ⟨(23388, 20685, 6), 17, 0x404888a890244243c02e⟩,
  ⟨(23388, 20685, 9), 17, 0x5b6091343038ce13c0aa⟩,
  ⟨(23388, 20685, 11), 17, 0x304885388d09dc76a831⟩,
  ⟨(23388, 25696, 5), 17, 0x3501443140d040d051164⟩,
  ⟨(23388, 25696, 6), 17, 0x3501443140d0412d38504⟩,
  ⟨(23388, 25696, 11), 17, 0x3501443140d041013c124⟩,
  ⟨(23388, 31399, 2), 17, 0x71404929c0d199615b4ca⟩,
  ⟨(23388, 31399, 6), 15, 0x1c50124a7034676ac89⟩,
  ⟨(23388, 31399, 8), 17, 0x71c0681344d0402b22826⟩,
  ⟨(23388, 31399, 11), 15, 0x1c50124a70346769a08⟩,
  ⟨(23572, 2493, 4), 17, 0x4b60b0402d394e13b46a⟩,
  ⟨(23572, 2493, 8), 17, 0x304867282d511e72408e⟩,
  ⟨(23572, 2493, 9), 17, 0x4b60b1402d509413b4aa⟩,
  ⟨(23572, 2968, 6), 17, 0x3388e140c501350d51124⟩,
  ⟨(23572, 2968, 8), 17, 0x3388e140c501352454104⟩,
  ⟨(23572, 2968, 9), 17, 0x43b4a821d24688cd1b40b⟩
]

private theorem aPrefixPointWords113_checked : aPrefixPointWords113.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords114 : List CosetSolutionWord := [
  ⟨(23572, 2968, 10), 17, 0xb29a0821ca912c880ae04⟩,
  ⟨(23572, 19255, 4), 17, 0x62c0cd44068110cd4356d⟩,
  ⟨(23572, 19255, 5), 17, 0x115bce13c52f02c274c104⟩,
  ⟨(23572, 19255, 6), 17, 0x115bce13c52f02c2b69944⟩,
  ⟨(23572, 19255, 7), 16, 0x516058204d2242a6a069⟩,
  ⟨(23572, 19255, 8), 17, 0xb134e46c145414d031124⟩,
  ⟨(23572, 19255, 11), 16, 0x8ade709e29780cd34104⟩,
  ⟨(23572, 27135, 7), 17, 0x929da2594ed4154338945⟩,
  ⟨(23572, 27135, 8), 17, 0xa6ac6d38da3340e5484c1⟩,
  ⟨(23609, 19225, 1), 17, 0x7040ad408e3388d05c02d⟩,
  ⟨(23609, 19225, 5), 16, 0x3b40a680cd2ac881c10d⟩,
  ⟨(23609, 19225, 6), 17, 0x4516058204d2242a6a069⟩,
  ⟨(23609, 19225, 8), 17, 0x1a8ad2984a1c00a825ab⟩,
  ⟨(23609, 19225, 11), 17, 0x121c0d02c67140a7821a6⟩,
  ⟨(23609, 22873, 1), 17, 0x69890441a230d454090d⟩,
  ⟨(23609, 22873, 4), 17, 0x230589219e14394f0c08c⟩
]

private theorem aPrefixPointWords114_checked : aPrefixPointWords114.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords115 : List CosetSolutionWord := [
  ⟨(23609, 22873, 5), 17, 0xe230510b8c43382782c26⟩,
  ⟨(23609, 22873, 6), 17, 0x71404d2a1a702c6d38123⟩,
  ⟨(23609, 22873, 11), 17, 0x86a4e5389472a603518a9⟩,
  ⟨(23618, 3137, 1), 17, 0x61a600824a80212d81888⟩,
  ⟨(23618, 3137, 3), 17, 0x68244b13469298274c141⟩,
  ⟨(23618, 3137, 8), 16, 0x34122589a3494c15b4e1⟩,
  ⟨(23618, 3137, 10), 16, 0x30d30041254014122c88⟩,
  ⟨(23618, 4217, 8), 17, 0x2688861400811944821a8⟩,
  ⟨(23618, 4821, 0), 17, 0x53a8092c0460242481889⟩,
  ⟨(23618, 4821, 4), 17, 0xb226082402702c6a14026⟩,
  ⟨(23618, 4821, 9), 17, 0x6221a92342a018671342b⟩,
  ⟨(23618, 25240, 0), 17, 0x86ac09040ab1a0275b544⟩,
  ⟨(23618, 25240, 11), 17, 0x43c49109c2e53829189a0⟩,
  ⟨(23618, 36089, 0), 17, 0x2820880a08a8311153cce⟩,
  ⟨(23618, 36089, 1), 17, 0x2820896a4278311153cce⟩,
  ⟨(23618, 36089, 3), 17, 0x704050128688152430da8⟩
]

private theorem aPrefixPointWords115_checked : aPrefixPointWords115.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords116 : List CosetSolutionWord := [
  ⟨(23618, 36089, 4), 17, 0x26a1a82242a6c52c3b96f⟩,
  ⟨(23618, 36089, 9), 17, 0x282609220278311153cce⟩,
  ⟨(23618, 36089, 10), 17, 0x26a4888202a6c52c3b96f⟩,
  ⟨(23618, 36089, 11), 17, 0x2826086a4278311153cce⟩,
  ⟨(23618, 36092, 3), 17, 0x6119ab811705012401a06⟩,
  ⟨(23618, 36092, 5), 17, 0xb1182b690cd5150509826⟩,
  ⟨(23618, 36092, 6), 17, 0x612c2681170395250ac2b⟩,
  ⟨(23620, 5881, 7), 17, 0x80260d0a20968c4711861⟩,
  ⟨(23620, 5881, 8), 17, 0x505a6205a4619c48a5e7⟩,
  ⟨(23620, 5881, 9), 17, 0x3c08b8348d2ac6d02047⟩,
  ⟨(23620, 10101, 3), 17, 0x819a4485a70185002008⟩,
  ⟨(23620, 12304, 5), 17, 0xb1ac8d2ac28011a121950⟩,
  ⟨(23620, 13005, 7), 17, 0x269d8570583604862414d⟩,
  ⟨(23620, 13005, 8), 17, 0x4899a62350d3922709c25⟩,
  ⟨(23620, 13005, 11), 17, 0x4899a60c164539e723825⟩,
  ⟨(23625, 22749, 1), 17, 0x33c0111b4af1b4890c150⟩
]

private theorem aPrefixPointWords116_checked : aPrefixPointWords116.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords117 : List CosetSolutionWord := [
  ⟨(23625, 22749, 7), 17, 0x53c06829c461b608229a1⟩,
  ⟨(23625, 26225, 6), 17, 0x100a1aa205055b4662a4a8⟩,
  ⟨(23625, 26225, 7), 17, 0x305aa80524024aa12c68⟩,
  ⟨(23625, 26225, 8), 17, 0x650944481703348709ca8⟩,
  ⟨(23625, 26225, 9), 17, 0x5c0270b504024aa12c68⟩,
  ⟨(23628, 1461, 3), 17, 0x6ae044b42a62dc462588⟩,
  ⟨(23628, 16681, 2), 17, 0x9021b00a5a880c4a12c61⟩,
  ⟨(23628, 16681, 4), 17, 0x3b489834901a4b011807⟩,
  ⟨(23628, 16681, 8), 17, 0x50608206047a22472d87⟩,
  ⟨(23628, 21976, 6), 17, 0x619890298290120121d6d⟩,
  ⟨(23628, 26901, 2), 17, 0x281de3885e57848823550⟩,
  ⟨(23628, 26901, 8), 17, 0x462e0b241305118a0a825⟩,
  ⟨(23628, 26901, 11), 17, 0x46182b691643b9ea23c25⟩,
  ⟨(23634, 3136, 11), 16, 0x34122589a34950a22e0a⟩,
  ⟨(23634, 18241, 3), 17, 0x698262182a62de78a584⟩,
  ⟨(23634, 19937, 0), 17, 0x282c8b0ac878396f3c52c⟩
]

private theorem aPrefixPointWords117_checked : aPrefixPointWords117.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords118 : List CosetSolutionWord := [
  ⟨(23634, 20224, 11), 17, 0x43c49109c2e5382b189a0⟩,
  ⟨(23634, 30353, 8), 17, 0x280088034460214469a06⟩,
  ⟨(23634, 30357, 8), 17, 0xd4286a80c0d02ca040542⟩,
  ⟨(23634, 35373, 1), 17, 0x9099aa311a54014080521⟩,
  ⟨(23634, 35373, 4), 17, 0x4484cd5188d2a00a04029⟩,
  ⟨(23634, 35373, 9), 17, 0x44057059c902a40703428⟩,
  ⟨(23634, 35373, 10), 17, 0x80ae0b39205480e068501⟩,
  ⟨(23639, 7389, 2), 17, 0x5534692a84b1b60921e01⟩,
  ⟨(23639, 7389, 10), 17, 0x35340c1c0ae1c0880b4ed⟩,
  ⟨(23639, 18401, 2), 17, 0x4060a6856412c6a024a6⟩,
  ⟨(23639, 18401, 4), 17, 0x4c08a234c412c6a024a6⟩,
  ⟨(23639, 18401, 5), 17, 0xd0a607205253406b2a0a9⟩,
  ⟨(23639, 18401, 8), 17, 0x7588e4400cd5c08a0a8a9⟩,
  ⟨(23644, 26582, 2), 17, 0x81c10451564400d042608⟩,
  ⟨(23644, 26582, 6), 17, 0x802c503016d3848b234a7⟩,
  ⟨(23956, 2731, 0), 17, 0x233481391a61444d03c46⟩
]

private theorem aPrefixPointWords118_checked : aPrefixPointWords118.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords119 : List CosetSolutionWord := [
  ⟨(23956, 2731, 2), 17, 0x8035481ae05495403b4e0⟩,
  ⟨(23956, 2731, 7), 17, 0xa1a2035846d4c0a86a089⟩,
  ⟨(23961, 25430, 0), 17, 0x24b4298342609525808c2⟩,
  ⟨(23961, 25430, 1), 17, 0x904162340081b6002a9b0⟩,
  ⟨(23961, 25430, 2), 17, 0x9040a82c1028356d49c70⟩,
  ⟨(23961, 25430, 3), 17, 0x904162340081c15010ced⟩,
  ⟨(23961, 25430, 5), 17, 0x904162340082b4ed114ed⟩,
  ⟨(23961, 25430, 6), 17, 0x243489206060950568962⟩,
  ⟨(23961, 25430, 7), 17, 0x459544540482ac2b23510⟩,
  ⟨(23961, 25430, 8), 17, 0x258e00488e90c09059120⟩,
  ⟨(23961, 25430, 9), 17, 0x249208206060950568962⟩,
  ⟨(23961, 25430, 10), 16, 0x4820b11a00409b023607⟩,
  ⟨(23961, 25430, 11), 17, 0x904162340081b54d10cf0⟩,
  ⟨(24028, 3455, 0), 17, 0x5c02b8342808d6368100⟩,
  ⟨(24028, 3455, 1), 17, 0x448d44534061a429240cd⟩,
  ⟨(24028, 3455, 2), 16, 0x589a9021a2301b023607⟩
]

private theorem aPrefixPointWords119_checked : aPrefixPointWords119.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart14 : List CosetSolutionWord :=
  aPrefixPointWords112 ++
  aPrefixPointWords113 ++
  aPrefixPointWords114 ++
  aPrefixPointWords115 ++
  aPrefixPointWords116 ++
  aPrefixPointWords117 ++
  aPrefixPointWords118 ++
  aPrefixPointWords119

theorem aPrefixPointWordsPart14_checked : aPrefixPointWordsPart14.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart14,
    aPrefixPointWords112_checked,
    aPrefixPointWords113_checked,
    aPrefixPointWords114_checked,
    aPrefixPointWords115_checked,
    aPrefixPointWords116_checked,
    aPrefixPointWords117_checked,
    aPrefixPointWords118_checked,
    aPrefixPointWords119_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
