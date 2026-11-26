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

def depthFiveMPDILProjectedRepairs396 : List CosetProjectedSolutionColumn := [
  ⟨⟨33351, 22584, #v[
    (20, 0x5a06f604c4818286a02722c90), (20, 0x5a06f604c482e096a02722c90), (20, 0x5a06f6050482da90ac8b81144),
    (20, 0x5a06f60504818896982b684e4), (20, 0x5a06f604c482e080a20769890), (20, 0x5a06f6053009a086ae06684e4),
    (20, 0x5a06f604c481829221aa69890), (20, 0x5a06f6050481c880a1a622490), (20, 0x5a06f604c4818286a5aa69890),
    (20, 0x5a06f604c482e080a42722c90), (20, 0x5a06f604c482e096a5aa69890), (20, 0x5a06f6050481c880a48682090)
  ]⟩, #v[49, 44, 31, 52, 20, 41, 28, 23], #v[18, 3, 5, 8, 10, 26, 39, 47]⟩,
  ⟨⟨33351, 27593, #v[
    (20, 0x5a06f611043112d0a6012188d), (20, 0x5a06f611045b5102202d82c8d), (20, 0x5a06f6220869c8822890405a9),
    (20, 0x5a06f6220621dab69e0143488), (20, 0x5a06f62208684e441150405a9), (20, 0x5a06f6220622a0609c904b488),
    (20, 0x5a06f61130341246a2012188d), (20, 0x5a06f622086a82969e0143488), (20, 0x5a06f61130341246a42d82c8d),
    (20, 0x5a06f61209219a1311b0434d0), (20, 0x5a06f62208684e44c14143488), (20, 0x5a06f6120869830334244b4d0)
  ]⟩, #v[49, 44, 31, 52, 20, 41, 28, 23], #v[26, 18, 10, 47, 39, 8, 3, 5]⟩,
  ⟨⟨33374, 34809, #v[
    (20, 0x5a06f612086850d5c12458487), (20, 0x5a06f6120923504585303048a), (20, 0x5a06f6188a6988d819a90c10d),
    (20, 0x5a06f6120868524335103048a), (20, 0x5a06f6202880486829b0304cd), (20, 0x5a06f612086850d305303048a),
    (20, 0x5a06f61209235305b5103048a), (20, 0x5a06f612086850d3050458487), (20, 0x5a06f6120923504335215848a),
    (20, 0x5a06f612086850d5c10d30487), (20, 0x5a06f6202880489091414356d), (20, 0x5a06f61208685245850458487)
  ]⟩, #v[49, 44, 41, 31, 20, 28, 23, 52], #v[39, 47, 18, 10, 26, 3, 5, 8]⟩
]

def depthFiveMPDILRepairs396 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs396.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs396_checked :
    depthFiveMPDILProjectedRepairs396.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs396_checked :
    depthFiveMPDILRepairs396.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs396_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
