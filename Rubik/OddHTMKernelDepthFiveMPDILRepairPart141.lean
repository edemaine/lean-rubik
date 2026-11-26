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

def depthFiveMPDILProjectedRepairs141 : List CosetProjectedSolutionColumn := [
  ⟨⟨11531, 13517, #v[
    (19, 0x2d037b10d305a6822060a1a8), (20, 0x5a06f619505b48b8220b82029), (20, 0x5a06f61950312066a48b22429),
    (19, 0x2d037b10d5c02622086825a8), (19, 0x2d037b10d305a68220b82029), (19, 0x2d037b10d305a68220b825a8),
    (19, 0x2d037b10d305ab2208b22429), (19, 0x2d037b1243348b8220b82029), (19, 0x2d037b10d305ab2260b825a8),
    (19, 0x2d037b10d5c0262260b825a8), (20, 0x5a06f61c2981c2d2412d38510), (19, 0x2d037b10d5c0262208b22429)
  ]⟩, #v[28, 31, 20, 23, 44, 52, 41, 49], #v[8, 26, 39, 3, 18, 47, 5, 10]⟩,
  ⟨⟨11531, 17214, #v[
    (20, 0x5a06f61170405a882e0809a06), (20, 0x5a06f610c14920921a096982b), (20, 0x42cb1704d02288b6a83024130),
    (20, 0x5a06f611704b4880ac286ae06), (20, 0x5a06f610c1434880ac2922c2b), (20, 0x5a06f610c1492086988909a06),
    (20, 0x5a06f610c1434880ac286982b), (20, 0x5a06f610c14920922c8909a06), (20, 0x5a06f610c14920921a0809a06),
    (20, 0x5a06f610c1434880ac286ae06), (20, 0x42cb1705013c12d5343024130), (20, 0x5a06f610c143488099a822c2b)
  ]⟩, #v[28, 31, 20, 23, 44, 52, 41, 49], #v[10, 3, 47, 26, 5, 18, 39, 8]⟩,
  ⟨⟨11531, 28562, #v[
    (20, 0x5a06f611a9811413060a6ac8a), (20, 0x5a06f611a60b4f03060782c2a), (20, 0x5a06f611a8234ed334270988a),
    (20, 0x5a06f611a9810e4311aa82c27), (20, 0x5a06f611a60b4f05c0872182a), (20, 0x5a06f611a60b4f03060a6ac87),
    (20, 0x5a06f611a8234ed5860a6ac8a), (20, 0x5a06f611a60b54d5b42709887), (20, 0x5a06f611a9810e4311a76ac8a),
    (20, 0x5a06f611a8235503408721827), (20, 0x5a06f611a8234ed5860782c27), (20, 0x5a06f611a9811413060782c27)
  ]⟩, #v[28, 31, 20, 23, 44, 52, 41, 49], #v[26, 3, 39, 10, 18, 8, 5, 47]⟩,
  ⟨⟨11531, 36783, #v[
    (20, 0x42caf71829811243412434124), (20, 0x42caf72e09235013351030504), (20, 0x42caf72e0923501335105c124),
    (20, 0x42caf71828235013351030504), (20, 0x42caf72e0868521585305c124), (20, 0x42caf7182823501335105c124),
    (20, 0x5a0b1611616ac280adab225a9), (20, 0x42caf71828235015853030504), (20, 0x42caf7182823501585305c124),
    (20, 0x42caf718282352d3110158504), (20, 0x42caf71828235015850434124), (20, 0x42caf718298110d3110158504)
  ]⟩, #v[28, 31, 20, 23, 44, 52, 41, 49], #v[47, 10, 8, 26, 39, 18, 3, 5]⟩
]

def depthFiveMPDILRepairs141 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs141.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs141_checked :
    depthFiveMPDILProjectedRepairs141.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs141_checked :
    depthFiveMPDILRepairs141.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs141_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
