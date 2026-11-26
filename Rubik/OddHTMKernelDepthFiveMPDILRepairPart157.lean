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

def depthFiveMPDILProjectedRepairs157 : List CosetProjectedSolutionColumn := [
  ⟨⟨12563, 12144, #v[
    (20, 0x5a06f610c15854d4060b0b501), (20, 0x5a06f610c14b4e43060b0b501), (20, 0x5a06f610c14b541311a680521),
    (20, 0x5a06f610c1334e14408b80521), (20, 0x5a06f610c1404e18249043521), (20, 0x5a06f610c1584f0411a680521),
    (20, 0x5a06f610c1404e1821a44b521), (20, 0x5a06f610c1334e1440860b501), (20, 0x5a06f610c14b4e45c08b80521),
    (20, 0x5a06f610c133544491a680521), (20, 0x5a06f610c1334e14860b0b501), (20, 0x5a06f610c1405446a20141101)
  ]⟩, #v[28, 41, 23, 49, 44, 52, 20, 31], #v[8, 10, 47, 18, 5, 26, 39, 3]⟩,
  ⟨⟨12600, 2495, #v[
    (20, 0x5a06f60504484ed3348682201), (20, 0x5a06f605304b4e43120b82201), (20, 0x5a06f60530334e14348682201),
    (20, 0x5a06f60504441443120b82201), (20, 0x5a06f60504441445b48b22601), (20, 0x5a06f60504304f04b48b22601),
    (20, 0x5a06f60504441445b48682201), (20, 0x5a06f605043054d4120b82201), (20, 0x5a06f605045c1414920b82201),
    (20, 0x5a06f60530584f04b48b22601), (20, 0x5a06f606066a42a81a066a42d), (20, 0x5a06f60504304f0405a622601)
  ]⟩, #v[28, 41, 44, 31, 23, 20, 49, 52], #v[3, 18, 5, 39, 47, 8, 26, 10]⟩,
  ⟨⟨12600, 24091, #v[
    (20, 0x5a06f605a96a02b2208b81e01), (20, 0x5a06f605a80a42b2208b81e01), (20, 0x5a06f605a96a5a60a5a681e01),
    (20, 0x5a06f605a80a4268242b6aa01), (20, 0x5a06f605a80a2062208b81e01), (20, 0x5a06f605a96a02b226066aa01),
    (20, 0x42c71710c4698290ae0b09da4), (20, 0x5a06f605a80a42b226066aa01), (20, 0x5a06f605a80a206226066aa01),
    (20, 0x5a06f605a96a0268242b6aa01), (20, 0x5a06f605a80a20b6a48b81e01), (20, 0x42c71710c46982881a0b09da4)
  ]⟩, #v[28, 41, 44, 31, 23, 20, 49, 52], #v[18, 39, 3, 5, 47, 26, 8, 10]⟩,
  ⟨⟨12600, 36027, #v[
    (20, 0x5a06f626080a2044b4cd33504), (20, 0x5a06f620890a430434cd58524), (20, 0x5a06f626096a0304916d58524),
    (20, 0x5a06f6208882604404c130524), (20, 0x5a071604d05c150218304b570), (20, 0x5a06f626096a0304916d33504),
    (20, 0x5a06f620890a2044b4cd33504), (20, 0x5a06f626096a5a14116d33504), (20, 0x5a06f620888208d441645b504),
    (20, 0x5a06f620888208d484c130524), (20, 0x5a06f626080a204404c130524), (20, 0x5a06f620890a430434cd33504)
  ]⟩, #v[28, 41, 44, 31, 23, 20, 49, 52], #v[47, 8, 5, 18, 10, 39, 3, 26]⟩,
  ⟨⟨12600, 40299, #v[
    (20, 0x5a0af61da8826076988b0a48a), (20, 0x5a0af61da8820870ac2682027), (20, 0x5a0af61da882087099a60a48a),
    (20, 0x5a0af61da882087099ab82027), (20, 0x5a0af61da90a2076988b0a48a), (20, 0x5a0af61da88208a22c866a08a),
    (20, 0x5a0af61da90a42a099a60a48a), (20, 0x5a0af61da90a20a82e0b6a08a), (20, 0x5a0af61da8820870ac2b22427),
    (20, 0x5a0af61da88208a21a0622427), (20, 0x5a0af61da882607698866a08a), (20, 0x5a0af61da88260a8182b22427)
  ]⟩, #v[28, 41, 44, 31, 23, 20, 49, 52], #v[47, 3, 5, 8, 18, 39, 10, 26]⟩
]

def depthFiveMPDILRepairs157 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs157.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs157_checked :
    depthFiveMPDILProjectedRepairs157.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs157_checked :
    depthFiveMPDILRepairs157.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs157_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
