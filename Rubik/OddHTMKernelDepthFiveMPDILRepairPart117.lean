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

def depthFiveMPDILProjectedRepairs117 : List CosetProjectedSolutionColumn := [
  ⟨⟨9537, 18767, #v[
    (20, 0x42cb1704d0591a76ac8b690c1), (20, 0x42cb1704d03408a0988624161), (20, 0x42cb170564311a76ac8b690c1),
    (20, 0x42cb1705645b4270988624161), (20, 0x42cb1704d03408a0988b690c1), (20, 0x42cb170564311a76ac8624161),
    (20, 0x42cb1705645b4270988b690c1), (20, 0x42cb1704d03408722e0b24161), (20, 0x42cb1704d03408a0ada6690c1),
    (20, 0x5a0af606066ae070a6090b530), (20, 0x5a0af606066982a821a869110), (20, 0x42cb1704d0591a769a0b24161)
  ]⟩, #v[23, 52, 31, 44, 28, 49, 20, 41], #v[10, 39, 8, 18, 47, 3, 26, 5]⟩,
  ⟨⟨9537, 30871, #v[
    (20, 0x5a06f61c28819aa225a821890), (20, 0x5a06f61c28820276988882c90), (20, 0x5a06f61c29098876a42921890),
    (20, 0x5a06f61c28825aa099a821890), (20, 0x5a06f61c290a1aa099a821890), (20, 0x5a06f61c28819aa2202921890),
    (20, 0x5a06f61c28819aa225a982c90), (20, 0x5a06f61c28819a70a08882c90), (20, 0x5a06f61c2882c27821a982c90),
    (20, 0x5a06f61c28825a722c8882c90), (20, 0x5a06f61c28825aa099a982c90), (20, 0x5a06f61c28820276ada982c90)
  ]⟩, #v[23, 52, 31, 44, 28, 49, 20, 41], #v[39, 5, 47, 18, 26, 10, 8, 3]⟩,
  ⟨⟨9537, 32572, #v[
    (20, 0x5a0af621a821c305c1500ac88), (20, 0x5a0af621a982a045914481888), (20, 0x5a0af621a981da1334f00ac88),
    (20, 0x5a0af621a981da13354d219a9), (20, 0x5a0af621a821c30304e481888), (20, 0x5a0af621a82288d5b54d219a9),
    (20, 0x5a0af621a821c305c0ed219a9), (20, 0x5a0af621a982a045914482da9), (20, 0x5a0af621a821c30304e482da9),
    (20, 0x5a0af624890a8305c0ed219a9), (20, 0x5a0af6248881da13354d219a9), (20, 0x5a0af621a82288d5b4f00ac88)
  ]⟩, #v[23, 52, 31, 44, 28, 49, 20, 41], #v[39, 18, 10, 26, 5, 47, 3, 8]⟩
]

def depthFiveMPDILRepairs117 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs117.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs117_checked :
    depthFiveMPDILProjectedRepairs117.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs117_checked :
    depthFiveMPDILRepairs117.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs117_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
