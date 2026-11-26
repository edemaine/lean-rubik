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

def depthFiveMPDILProjectedRepairs12 : List CosetProjectedSolutionColumn := [
  ⟨⟨676, 31228, #v[
    (20, 0x5a06f619a9684ed220876a428), (20, 0x5a06f619a80c14482daa0ac28), (20, 0x5a06f619a80c0e16a1a70a609),
    (20, 0x5a06f619a809c2d4354d22028), (20, 0x5a06f619a809c2d490e16a428), (20, 0x5a06f619a809c2d434f00a609),
    (20, 0x5a06f619a80a890441500a609), (20, 0x5a06f619a80c1448220a0a609), (20, 0x5a06f619a80a890440ed22028),
    (20, 0x5a06f619a80c0e16982a81828), (20, 0x5a06f619a80c0e16a1aa22028), (20, 0x5a06f619a809c2d490e16a209)
  ]⟩, #v[20, 23, 52, 49, 41, 28, 31, 44], #v[39, 8, 18, 5, 10, 47, 3, 26]⟩,
  ⟨⟨678, 9623, #v[
    (20, 0x5a06f60488819a76a60130504), (20, 0x5a06f60488819a76a6015c124), (20, 0x5a06f6048909887222015c124),
    (20, 0x5a06f604890ada76a09034124), (20, 0x5a06f60488821a8240e444124), (20, 0x5a06f60488821a8240e448504),
    (20, 0x5a06f60488821a9804f040504), (20, 0x5a06f60489098872242d58504), (20, 0x5a06f604890a6080b54444124),
    (20, 0x5a06f60488819a76a09034124), (20, 0x5a06f60488819aa8202d58504), (20, 0x5a06f6048882488804f040504)
  ]⟩, #v[20, 23, 52, 49, 44, 41, 31, 28], #v[5, 47, 18, 10, 3, 8, 26, 39]⟩,
  ⟨⟨678, 18878, #v[
    (20, 0x5a06f604c46a2015410d22c86), (20, 0x5a06f604cd5849009dab0ae0b), (20, 0x5a06f604c46a2013b52169886),
    (20, 0x5a06f6050d31161391303342d), (20, 0x5a06f604cd585448182d4352d), (20, 0x5a06f604d0311446ac304050d),
    (20, 0x5a06f604c46a2015412482e0b), (20, 0x5a06f604cd335500ac2d4910d), (20, 0x5a06f6050d310cd3c1103342d),
    (20, 0x5a06f604c46a2015410d21a0b), (20, 0x5a06f604c46a42d5050482e0b), (20, 0x5a06f604c46a42d3912d22c86)
  ]⟩, #v[20, 23, 52, 49, 44, 41, 31, 28], #v[10, 39, 3, 18, 5, 8, 26, 47]⟩,
  ⟨⟨678, 20880, #v[
    (20, 0x5a06f60606698266a8280c0c4), (20, 0x5a06f606066ae0921dab68564), (20, 0x5a06f606066ae0b81c2968564),
    (20, 0x5a06f6060b0ac8b21e090c0c4), (20, 0x5a06f6060b09a0609da868564), (20, 0x5a06f60606698266a82968564),
    (20, 0x5a06f606066ae0609da868564), (20, 0x5a06f606066982b0aa090c0c4), (20, 0x5a06f60606698298282b0c0c4),
    (20, 0x5a06f606066982822a060c0c4), (20, 0x5a06f60606698298282668564), (20, 0x5a06f606066982821dab68564)
  ]⟩, #v[20, 23, 52, 49, 44, 41, 31, 28], #v[18, 8, 5, 10, 3, 26, 39, 47]⟩
]

def depthFiveMPDILRepairs12 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs12.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs12_checked :
    depthFiveMPDILProjectedRepairs12.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs12_checked :
    depthFiveMPDILRepairs12.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs12_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
