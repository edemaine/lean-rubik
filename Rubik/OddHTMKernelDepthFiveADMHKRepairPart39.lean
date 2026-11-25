module

public import Rubik.OddHTMKernelDepthFiveADMHKRepairModel
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveADMHKRepairs39 : List CosetSolutionColumn := [
  ⟨40023, 8883, #v[
    (20, 0x51dc01a024699a86ada622026), (20, 0x51dc01a024699a86ada6225ab), (20, 0x3a9c51242469889218862242b),
    (20, 0x51dc01a024699a86988b225ab), (20, 0x51dc01a024699a86988b22026), (20, 0x51dc01a0246ac280ac266a426),
    (20, 0x3a9c5121b00ac290ae0b2242b), (20, 0x51dc01a0246ac296ada622026), (20, 0x51dc01a0246ac296ada6225ab),
    (20, 0x51dc01a024699a869886821ab), (20, 0x51dc01a5b02188821a0b821ab), (20, 0x51dc01a024699a922c86821ab)
  ]⟩,
  ⟨40023, 17802, #v[
    (20, 0x51d83018246a1a66a5a809888), (20, 0x51d83018246a486224886ac88), (20, 0x51d83018246a1a66a028819a9),
    (20, 0x51d83018246a1a66a0290ada9), (20, 0x51d83018246a48b6a5a809888), (20, 0x51d83018246a1a66a5a80ada9),
    (20, 0x51d8302db00a0260a209819a9), (20, 0x51d83018246a1a66a02909888), (20, 0x51d83018246a48b6a5a80ada9),
    (20, 0x3a9822ac246a02b0a0280ac89), (20, 0x3a982299b02248b226090ac89), (20, 0x51d83018246a1ab0a428819a9)
  ]⟩,
  ⟨40262, 22681, #v[
    (20, 0x92201a08721886685645b501), (20, 0x92201a08722dab810cd58521), (20, 0x92201a0872188b0c16d33501),
    (20, 0x206251242a099a6804c434110), (20, 0x92201a08a0ae0b685645b501), (20, 0x20625122076ada6804c459130),
    (20, 0x92201a08722da60c16d33501), (20, 0x92201a08722da60c16d58521), (20, 0x92201a60a699a60c0c45b501),
    (20, 0x92201a08a09826810cd58521), (20, 0x92201a0872188b0c0c45b501), (20, 0x2062512207698860b4d05c110)
  ]⟩
]

theorem depthFiveADMHKRepairs39_checked :
    depthFiveADMHKRepairs39.all (CosetSolutionColumn.check depthFiveADMHKUndo 20) = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
