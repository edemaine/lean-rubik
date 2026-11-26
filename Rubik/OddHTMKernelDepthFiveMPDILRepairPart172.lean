module

public import Rubik.OddHTMKernelDepthFiveMPDILRepairModel
public import Rubik.OddHTMProjectedCosetWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMPDILProjectedRepairs172 : List CosetProjectedSolutionColumn := [
  ⟨⟨14035, 10819, #v[
    (20, 0x42c71729a88052d591ab0a208), (20, 0x42c7171e08691305860682089), (20, 0x42c7171e09241105860682089),
    (20, 0x42c7171e08691043060682089), (20, 0x42c7171e08691045c08622489), (20, 0x42c7171e0869130334260a208),
    (20, 0x42c71729a90b50d591ab0a208), (20, 0x42c7171e0924110334260a208), (20, 0x42c7171e08691303342b82608),
    (20, 0x42c7171e08691303342b82089), (20, 0x42c7171e08691043060682608), (20, 0x42c6f719a8240c4490c16a090)
  ]⟩, #v[28, 49, 41, 52, 31, 44, 20, 23], #v[8, 3, 5, 10, 47, 26, 18, 39]⟩,
  ⟨⟨14035, 15969, #v[
    (20, 0x42caf720268050d3120680561), (20, 0x42caf720268050d3120b240c1), (20, 0x42caf725a60b5045920b240c1),
    (20, 0x42caf725a60b5043402b80561), (20, 0x42caf72026805245920b240c1), (20, 0x42caf72026805245920680561),
    (20, 0x5a0b16202b0a5a62360909208), (20, 0x42caf7202b2412d3120680561), (20, 0x42caf720268050d5b486240c1),
    (20, 0x42caf7202b2412d5b486240c1), (20, 0x42caf725ab8050d5b486240c1), (20, 0x22d058b088099a869a0158530)
  ]⟩, #v[28, 49, 41, 52, 31, 44, 20, 23], #v[10, 8, 3, 5, 26, 39, 47, 18]⟩,
  ⟨⟨14035, 23616, #v[
    (20, 0x42caf7288822c278120458564), (20, 0x42c7171c88218286850482609), (20, 0x42c7171c8982c29235100a209),
    (20, 0x42c7171c8821828685300a209), (20, 0x42c7171c90335215911059209), (20, 0x42c7171c89819a8235216a028),
    (20, 0x42c7171c8821829235100a209), (20, 0x42c7171c8822e09685300a209), (20, 0x42c7171c8982c28685300a428),
    (20, 0x42c7171c8821828685300a428), (20, 0x42c7171c8821829235216a028), (20, 0x42c7171c89819a8235100a428)
  ]⟩, #v[28, 49, 41, 52, 31, 44, 20, 23], #v[18, 26, 39, 47, 3, 5, 8, 10]⟩,
  ⟨⟨14035, 39175, #v[
    (20, 0x42caf720266c0262248b69161), (20, 0x42caf711100a4866848881888), (20, 0x42caf711100a486684890ac88),
    (20, 0x42caf711100a48b0b60981888), (20, 0x42caf711100a1a60b60981888), (20, 0x42caf711100a1a60b608219a9),
    (20, 0x42caf711216a086684890ac88), (20, 0x42caf711100a4866848882da9), (20, 0x42caf711100a1a60b60982da9),
    (20, 0x42caf7220622086821a13402d), (20, 0x42caf711216a0866848882da9), (20, 0x42caa8b904440cd491103b42b)
  ]⟩, #v[28, 49, 41, 52, 31, 44, 20, 23], #v[47, 39, 18, 26, 10, 8, 3, 5]⟩,
  ⟨⟨14067, 18190, #v[
    (19, 0x2d037b0e44048d434e148501), (19, 0x2d037b0e44b6044c14144121), (19, 0x2d037b0e44048d5c1445c121),
    (19, 0x2d037b10d405a4819a86a026), (19, 0x2d037b0e44048d3055058501), (19, 0x2d037b0e44048d304ed34121),
    (19, 0x2d037b0e44048d491504c121), (19, 0x2d037b0e44048d434e144121), (19, 0x2d037b0e44048d5c14430501),
    (19, 0x2d037b10d305a7092080982a), (19, 0x2d037b10d304ed591b0410e1), (19, 0x2d037b10d4342a22c2d81887)
  ]⟩, #v[28, 49, 44, 41, 31, 23, 52, 20], #v[10, 26, 3, 5, 47, 18, 39, 8]⟩
]

def depthFiveMPDILRepairs172 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs172.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs172_checked :
    depthFiveMPDILProjectedRepairs172.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs172_checked :
    depthFiveMPDILRepairs172.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs172_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
