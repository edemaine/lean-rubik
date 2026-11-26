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

def depthFiveMPDILProjectedRepairs32 : List CosetProjectedSolutionColumn := [
  ⟨⟨2234, 25427, #v[
    (20, 0x5a06f61104805a709a072242a), (20, 0x5a06f610d0385a182c878188a), (20, 0x5a06f610d0385a1825a70a027),
    (20, 0x5a06f61104805a70a6070982a), (20, 0x5a06f610d0385a181a070ac8a), (20, 0x5a06f610d0385a182c8a69827),
    (20, 0x5a06f610d0385a18202a6a48a), (20, 0x5a06f61104805a70a08782c87), (20, 0x5a06f611643c030222072208a),
    (20, 0x5a06f61104805a70ac876a087), (20, 0x5a06f610d0385a18202782427), (20, 0x5a06f611645348d0a1a70a027)
  ]⟩, #v[20, 41, 28, 49, 23, 31, 44, 52], #v[26, 5, 10, 47, 3, 8, 18, 39]⟩,
  ⟨⟨2234, 30512, #v[
    (20, 0x5a06f6208681170410d048501), (20, 0x5a06f62086810c14417048501), (20, 0x5a06f6208b234d0411644c121),
    (20, 0x5a06f621a60a209219a882da4), (20, 0x5a06f62086811704c17048501), (20, 0x5a06f6248b0a20922c28219a4),
    (20, 0x5a06f6208b23564491644c121), (20, 0x5a06f6208681170410d044121), (20, 0x5a06f6208b234d04c17048501),
    (20, 0x5a06f621a60a42982da882da4), (20, 0x5a06f621ab826086ae09219a4), (20, 0x5a06f62086810c1440c140501)
  ]⟩, #v[20, 41, 28, 49, 23, 31, 44, 52], #v[39, 5, 18, 8, 26, 3, 10, 47]⟩,
  ⟨⟨2234, 30754, #v[
    (20, 0x42cb1740cd391a182daa81110), (20, 0x42cb174101540900a20a8052d), (20, 0x42cb1740d0505a46a42a0c0d0),
    (20, 0x42cb1741043b42d098872416d), (20, 0x42cb1740cd391a18188723530), (20, 0x42cb1741045409022e0a690cd),
    (20, 0x42cb1741043b42d0ada7690cd), (20, 0x42cb1740d039201824870c0d0), (20, 0x42cb17412d391a48260a8052d),
    (20, 0x42cb1740cd506046982a23530), (20, 0x42cb1741013b42d221a78052d), (20, 0x42cb1740d039201821aa68570)
  ]⟩, #v[20, 41, 28, 49, 23, 31, 44, 52], #v[39, 5, 3, 18, 26, 47, 8, 10]⟩,
  ⟨⟨2234, 36792, #v[
    (20, 0x5a06f605014c0cd0ae0b6a086), (20, 0x5a06f60501411702188b0a486), (20, 0x5a06f6052d440cd0982b2220b),
    (20, 0x5a06f6052d4416181a0b6a60b), (20, 0x5a06f60501410c182c866a60b), (20, 0x5a06f6050141170218866a60b),
    (20, 0x5a06f60501410c182c866a086), (20, 0x5a06f60501410c181a0b6a086), (20, 0x5a06f619a88188b8260b6ada4),
    (20, 0x5a06f60501410c182c8b0a486), (20, 0x5a06f60501410c181a062220b), (20, 0x5a06f60501410c181a0b6a60b)
  ]⟩, #v[20, 41, 28, 49, 23, 31, 44, 52], #v[47, 10, 8, 39, 18, 26, 5, 3]⟩
]

def depthFiveMPDILRepairs32 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs32.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs32_checked :
    depthFiveMPDILProjectedRepairs32.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs32_checked :
    depthFiveMPDILRepairs32.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs32_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
