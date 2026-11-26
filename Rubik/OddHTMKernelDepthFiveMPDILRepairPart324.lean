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

def depthFiveMPDILProjectedRepairs324 : List CosetProjectedSolutionColumn := [
  ⟨⟨27240, 16172, #v[
    (20, 0x42cb1711618188a0b4d04b561), (20, 0x42cb1710cd0ac8a0b4d0404c1), (20, 0x42cb1710cd09a0a690c143561),
    (20, 0x5a0af605a9820260a42881da1), (20, 0xad057b02922e0b21c2d41161), (20, 0x42cb1710cd09a07804c4484c1),
    (20, 0x5a0b161da44b50d228296ac29), (20, 0x42cb1710cd0ac8a0b564484c1), (20, 0x42cb1710cd0ac872416143561),
    (20, 0x42cb17116182da7691704b561), (20, 0x42cb1710cd09a0a691704b561), (20, 0x42cb1710cd09a0a69170404c1)
  ]⟩, #v[44, 31, 52, 23, 41, 20, 49, 28], #v[10, 8, 18, 39, 47, 3, 26, 5]⟩,
  ⟨⟨27240, 21971, #v[
    (20, 0x5a0af60608698290b60b8220a), (20, 0x42cb1710c44120a0b56d41164), (20, 0x42cb17116d4348a8056149164),
    (20, 0x42cb1710c44c027804cd41164), (20, 0x42cb1710c441207241704b4c4), (20, 0x42cb1710c44c0278056149164),
    (20, 0x5a071619a8240c44416130606), (20, 0x42cb1710c44c02780561434c4), (20, 0x42cb1710c441207240c1434c4),
    (20, 0x42cb1710c441207240c149164), (20, 0x42cb1710c44c02a690d04b4c4), (20, 0x5a0af60609219a96848b0a5a7)
  ]⟩, #v[44, 31, 52, 23, 41, 20, 49, 28], #v[18, 10, 26, 5, 8, 47, 3, 39]⟩,
  ⟨⟨27240, 25014, #v[
    (20, 0x5a06f640e43110d591a682c2a), (20, 0x5a06f640e4311245c08609887), (20, 0x5a06f640e43110d3408609887),
    (20, 0x5a06f640e4311245c08b82c2a), (20, 0x5a06f641415c1045c08b82c2a), (20, 0x5a06f640e43110d591ab2182a),
    (20, 0x5a06f640e43110d3408b82c2a), (20, 0x5a06f640e45b5015b42b6ac87), (20, 0x5a06f640e4311243060b09887),
    (20, 0x5a06f6414130510334262182a), (20, 0x42cb1710f0335013c0c46ac89), (20, 0x5a06f640e45b52d591ab2182a)
  ]⟩, #v[44, 31, 52, 23, 41, 20, 49, 28], #v[18, 47, 39, 26, 10, 3, 8, 5]⟩,
  ⟨⟨27240, 31462, #v[
    (20, 0x42cb1718866a601434d04b4d0), (20, 0x42cb172c266a0904b5645b530), (20, 0x42cb1718866a0904b4d04b4d0),
    (20, 0x42cb1719a62242d4c0cd33530), (20, 0x42cb1719ab6a090404c431110), (20, 0x42cb1718866a601491704b4d0),
    (20, 0x42cb1718866a0904056d41170), (20, 0x42cb17188b0a1a44416149170), (20, 0x42cb1719a6222014917059110),
    (20, 0x42cb172c266a090404c45b530), (20, 0x42cb1718866a601490c149170), (20, 0x42cb1718866a601490c1434d0)
  ]⟩, #v[44, 31, 52, 23, 41, 20, 49, 28], #v[39, 8, 3, 10, 47, 18, 5, 26]⟩,
  ⟨⟨27247, 14852, #v[
    (20, 0x42cb1705ab0a60a811105b510), (20, 0x42cb170510221a76853033426), (20, 0x42cb170510221aa811015b426),
    (20, 0x42cb170521826078112d591ab), (20, 0x42cb170510221aa8112d591ab), (20, 0x42cb1710c16848609e0882e09),
    (20, 0x42cb1705218208a0c10d591ab), (20, 0x42cb170510224872351033426), (20, 0x42cb170510221aa81101311ab),
    (20, 0x42cb1705218260a6853033426), (20, 0x42cb17110482c8a0b5705920b), (20, 0x42cb17051022487235215b426)
  ]⟩, #v[44, 31, 52, 23, 20, 41, 28, 49], #v[8, 47, 26, 39, 5, 10, 3, 18]⟩
]

def depthFiveMPDILRepairs324 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs324.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs324_checked :
    depthFiveMPDILProjectedRepairs324.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs324_checked :
    depthFiveMPDILRepairs324.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs324_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
