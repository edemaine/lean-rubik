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

def depthFiveMPDILProjectedRepairs244 : List CosetProjectedSolutionColumn := [
  ⟨⟨21054, 2504, #v[
    (20, 0x5a06f6188681a0a691614c02a), (20, 0x5a06f6188b2188a0b4c14c02a), (20, 0x5a06f6188b218872416d4402a),
    (20, 0x5a06f6188681a07805644b487), (20, 0x5a06f61a0b0a0304b4c16ae08), (20, 0x5a06f6188681a07804d043487),
    (20, 0x5a06f6188681a0a690cd4402a), (20, 0x5a06f6188682c8a0b4c14c02a), (20, 0x5a06f6188682c872416d4402a),
    (20, 0x5a06f6188682c87240c44b487), (20, 0x5a06f6188b21887240c44b487), (20, 0x5a06f61a0b0a0304b5700ac89)
  ]⟩, #v[41, 28, 31, 44, 23, 20, 49, 52], #v[3, 18, 5, 47, 26, 39, 8, 10]⟩,
  ⟨⟨21054, 3871, #v[
    (20, 0x5a06f61a04404d022c296a60b), (20, 0x5a06f61a0440564698280a486), (20, 0x5a06f61a04405646ae090a486),
    (20, 0x5a06f61a044b570219a86a60b), (20, 0x5a06f61a04404d0219a92220b), (20, 0x5a06f61a04404d0219a86a60b),
    (20, 0x5a06f6209030570534866a207), (20, 0x5a06f61a044b57022c296a60b), (20, 0x5a06f62090304c151206225aa),
    (20, 0x5a06f62090304c1385ab821aa), (20, 0x5a06f620905c164505ab821aa), (20, 0x5a06f61a04404d0219a86a086)
  ]⟩, #v[41, 28, 31, 44, 23, 20, 49, 52], #v[3, 39, 18, 8, 26, 10, 47, 5]⟩,
  ⟨⟨21054, 12508, #v[
    (20, 0x5a06f605a88182a6a60809c86), (20, 0x5a06f605a8822070982922886), (20, 0x5a06f605a8818278202869e0b),
    (20, 0x5a06f605a881827825a822886), (20, 0x5a06f605a8818278202922886), (20, 0x5a06f605a882e072242869e0b),
    (20, 0x5a06f605a88220a2188909c86), (20, 0x5a06f605a8822070ae0809c86), (20, 0x5a06f605a88242a81a0809c86),
    (20, 0x5a06f605a88182a6a08909c86), (20, 0x5a06f605a8822070982869e0b), (20, 0x5a06f605a88182a6a60969e0b)
  ]⟩, #v[41, 28, 31, 44, 23, 20, 49, 52], #v[8, 18, 5, 3, 10, 47, 39, 26]⟩,
  ⟨⟨21054, 14784, #v[
    (20, 0x5a06f63504812068248b219a7), (20, 0x5a06f611105b48721a015c12d), (20, 0x5a06f604cd220303b52d4116d),
    (20, 0x5a06f604cd22030541304b4cd), (20, 0x5a06f605616a204385104b4cd), (20, 0x5a06f604cd220303b501434cd),
    (20, 0x5a06f605616a4303b5014916d), (20, 0x5a06f604cd225a150521434cd), (20, 0x5a06f635300c02b821a6219a7),
    (20, 0x5a06f611103120782e015c12d), (20, 0x5a06f604cd225a1505104b4cd), (20, 0x5a06f604cd220303b5014916d)
  ]⟩, #v[41, 28, 31, 44, 23, 20, 49, 52], #v[8, 47, 26, 18, 10, 3, 39, 5]⟩,
  ⟨⟨21054, 15465, #v[
    (20, 0x5a06f6056d5914181826240d0), (20, 0x5a06f6110169a045117030530), (20, 0x5a06f604c4304e181826240d0),
    (20, 0x5a06f604c4305446988b80570), (20, 0x5a06f6056d340f022c8b80570), (20, 0x5a06f604c45c14d099ab240d0),
    (20, 0x5a06f604c45c0f022c8b80570), (20, 0x5a06f604c45c14d099a680570), (20, 0x5a06f604c45c14d0ac26240d0),
    (20, 0x42c71704c1591ab0b4c134150), (20, 0x5a06f604c4305446ada680570), (20, 0x42c7170570311ab0b4c134150)
  ]⟩, #v[41, 28, 31, 44, 23, 20, 49, 52], #v[10, 5, 18, 47, 26, 39, 3, 8]⟩
]

def depthFiveMPDILRepairs244 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs244.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs244_checked :
    depthFiveMPDILProjectedRepairs244.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs244_checked :
    depthFiveMPDILRepairs244.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs244_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
