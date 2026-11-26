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

def depthFiveMPDILProjectedRepairs122 : List CosetProjectedSolutionColumn := [
  ⟨⟨9942, 5131, #v[
    (20, 0x5a06f6348b0ac880ac2d404ed), (20, 0x5a06f634866982821a01484ed), (20, 0x5a06f6348b0ac88099a44914d),
    (20, 0x5a06f634866ae0922c904114d), (20, 0x5a06f634866982822c904114d), (20, 0x5a06f635013120a69a0133524),
    (20, 0x5a06f634866ae086ada44914d), (20, 0x5a06f634866ae08698904114d), (20, 0x5a06f6350131207819a459104),
    (20, 0x5a06f634866ae0921a01484ed), (20, 0x5a06f635013120782c2d31104), (20, 0x5a06f634866982982e01484ed)
  ]⟩, #v[23, 52, 49, 20, 44, 41, 28, 31], #v[5, 3, 8, 39, 47, 26, 18, 10]⟩,
  ⟨⟨9942, 6365, #v[
    (20, 0x5a06f610c4405043c029221aa), (20, 0x5a06f610c44b510512096a5aa), (20, 0x5a06f610c440530512096a5aa),
    (20, 0x5a06f6116d4410d505a8221aa), (20, 0x5a06f610c44b510512080a207), (20, 0x5a06f610c44b521540286a5aa),
    (20, 0x5a06f610c44b510385a982607), (20, 0x5a06f610c4405045348882607), (20, 0x5a06f610c440530512080a207),
    (20, 0x5a06f610c4405043c0286a5aa), (20, 0x5a06f6188b8188821828819a1), (20, 0x5a06f6116d4410d392080a207)
  ]⟩, #v[23, 52, 49, 20, 44, 41, 28, 31], #v[5, 8, 47, 10, 18, 3, 26, 39]⟩,
  ⟨⟨9942, 14580, #v[
    (20, 0x5a06f619a60a6076912449150), (20, 0x5a06f618904c0ed2182a69a0b), (20, 0x5a06f61890410e169a0722e0b),
    (20, 0x5a06f618904c150098876ac86), (20, 0x5a06f618904c0ed222070a486), (20, 0x5a06f61890410e169a0a09886),
    (20, 0x5a06f61a01404d0490cd4b4d0), (20, 0x5a06f61890410e16a08a6a086), (20, 0x5a06f618904c0ed2182a6ac86),
    (20, 0x5a06f61a014056440564434d0), (20, 0x5a06f6189041144819a709886), (20, 0x5a06f61890410e16a08a6a60b)
  ]⟩, #v[23, 52, 49, 20, 44, 41, 28, 31], #v[8, 47, 10, 26, 39, 3, 18, 5]⟩
]

def depthFiveMPDILRepairs122 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs122.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs122_checked :
    depthFiveMPDILProjectedRepairs122.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs122_checked :
    depthFiveMPDILRepairs122.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs122_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
