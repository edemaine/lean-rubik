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

def depthFiveMPDILProjectedRepairs23 : List CosetProjectedSolutionColumn := [
  ⟨⟨1447, 5951, #v[
    (20, 0x42caf718260a60b234244b487), (20, 0x42caf718260a606811b043487), (20, 0x42caf7182b821ab0c0244c02a),
    (20, 0x42caf7182609c90304cd23606), (20, 0x42caf72e0b21c2d5b56d23606), (20, 0x42caf718260a82d5b56d23606),
    (20, 0x5a0b160486226060b4d0490e1), (20, 0x42caf718260a086234244b487), (20, 0x42caf72e06821ab0c0244c02a),
    (20, 0x42caf7182b8248b685b04402a), (20, 0x42caf72e0b21c2d5b4c48048b), (20, 0x42caf718260a08b685b04402a)
  ]⟩, #v[20, 31, 28, 23, 44, 41, 52, 49], #v[5, 8, 10, 26, 47, 18, 3, 39]⟩,
  ⟨⟨1447, 28422, #v[
    (20, 0x5a06f61e0881887821a66c088), (20, 0x5a06f61e0882da7225a66c088), (20, 0x5a06f61e088220a0ac8b6c088),
    (20, 0x5a06f61e088242782da66c088), (20, 0x5a06f61e0882da7225ab091a9), (20, 0x5a06f61e090a5aa219ab091a9),
    (20, 0x5a06f61e0882207219a66c088), (20, 0x5a06f61e088242a69826091a9), (20, 0x5a06f61e088220722c26091a9),
    (20, 0x5a06f61e088188a6a426091a9), (20, 0x5a06f61e0881887821ab091a9), (20, 0x5a06f61e0909a0a225a66c088)
  ]⟩, #v[20, 31, 28, 23, 44, 41, 52, 49], #v[26, 3, 18, 47, 5, 8, 39, 10]⟩,
  ⟨⟨1447, 39275, #v[
    (20, 0x5a0af619a6684d03c0268260a), (20, 0x5a0af619ab0c16d540268260a), (20, 0x5a0af619a668564505a60a20a),
    (20, 0x5a0af619ab0c0c4505a60a20a), (20, 0x5a0af619a66856439206221a7), (20, 0x5a0af619a6684d03c02b221a7),
    (20, 0x5a0af62088685303b489699aa), (20, 0x5a0af619ab0c16d3b48b0a20a), (20, 0x5a0af619a6684d0534866a5a7),
    (20, 0x5a0af619ab0c0c4505ab8260a), (20, 0x5a0af619a6685643920b6a5a7), (20, 0x5a0af619ab0c0c439206221a7)
  ]⟩, #v[20, 31, 28, 23, 44, 41, 52, 49], #v[47, 39, 26, 18, 8, 3, 10, 5]⟩
]

def depthFiveMPDILRepairs23 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs23.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs23_checked :
    depthFiveMPDILProjectedRepairs23.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs23_checked :
    depthFiveMPDILRepairs23.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs23_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
