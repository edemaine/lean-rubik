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

def depthFiveMPDILProjectedRepairs302 : List CosetProjectedSolutionColumn := [
  ⟨⟨25276, 6798, #v[
    (20, 0x5a06f6220869829098896ae01), (20, 0x5a06f6242822c290ada909a01), (20, 0x5a06f62209219a96ac896ae01),
    (20, 0x5a06f621a96a1a60b4d0404cd), (20, 0x5a06f621a96a1a60b4d04b56d), (20, 0x5a06f621a80a5a60b564484cd),
    (20, 0x5a06f621a80a02b241614356d), (20, 0x5a06f621a96a1a60b564484cd), (20, 0x5a06f621a80a5ab804c4484cd),
    (20, 0x5a06f621a80a5a60b4d0404cd), (20, 0x5a06f621a80a026804c4484cd), (20, 0x5a06f621a96a48b0b4d04b56d)
  ]⟩, #v[44, 23, 28, 49, 41, 52, 31, 20], #v[5, 10, 18, 39, 26, 8, 3, 47]⟩,
  ⟨⟨25276, 10358, #v[
    (20, 0x42cb1710d033544341443052d), (20, 0x42cb1710d0404ed435415b50d), (20, 0x42cb1710d0334e1335415b50d),
    (20, 0x42cb1710d0335444b4e14852d), (20, 0x42cb1710d0334e1410ed4052d), (20, 0x42cb1710d0334e1410ed4b50d),
    (20, 0x42cb1710d0404ed5b5444350d), (20, 0x42cb1710d0335444b5444350d), (20, 0x42cb1710d0334e14c1414852d),
    (20, 0x42cb1710d0334e1585505852d), (20, 0x42cb1710d0334e1585503350d), (20, 0x42cb1710d0334e1334e43052d)
  ]⟩, #v[44, 23, 28, 49, 41, 52, 31, 20], #v[8, 5, 18, 3, 39, 10, 26, 47]⟩,
  ⟨⟨25276, 28769, #v[
    (20, 0x5a06f610c44b50d30521699a9), (20, 0x5a06f610c44052d30521699a9), (20, 0x5a06f619a60c0e46a60a099a6),
    (20, 0x5a06f6116d441105b501699a9), (20, 0x5a06f610c4405015912482c88), (20, 0x5a06f610c4405015910d21888),
    (20, 0x5a06f610c4405013410482c88), (20, 0x5a06f6116d485013410482c88), (20, 0x5a06f619a609c8d584e46a1a6),
    (20, 0x5a06f610c4405015910d22da9), (20, 0x5a06f610c44b52433501699a9), (20, 0x5a06f6116d441103112482c88)
  ]⟩, #v[44, 23, 28, 49, 41, 52, 31, 20], #v[26, 3, 47, 39, 10, 8, 5, 18]⟩,
  ⟨⟨25276, 33016, #v[
    (20, 0x5a06f6188d440f02202a8242b), (20, 0x5a06f6188d4414d0a08782206), (20, 0x5a0af6182681c29240f058608),
    (20, 0x5a0af6182681c28690e430608), (20, 0x5a06f6188d484e18188a8182b), (20, 0x5a06f62da14c0f0219aa21a06),
    (20, 0x5a06f6188d484e1821aa0a02b), (20, 0x5a06f62da141141821aa0a02b), (20, 0x5a06f6188d440f0219aa21a06),
    (20, 0x5a06f6188d440f0219a70ac2b), (20, 0x5a06f6188d440f02202a82206), (20, 0x5a06f6188d4414d0a0878242b)
  ]⟩, #v[44, 23, 28, 49, 41, 52, 31, 20], #v[39, 18, 47, 10, 3, 8, 5, 26]⟩,
  ⟨⟨25281, 28422, #v[
    (20, 0x42c71705645860a0988b82c8a), (20, 0x42c71704d0311aa2182b6ac27), (20, 0x42c71704d0311a70988609827),
    (20, 0x42c6f7048669a01504c43112d), (20, 0x42c6f7048b09890541615c10d), (20, 0x42c71704d05b42a6ac8b82c8a),
    (20, 0x42c71705643342782c262188a), (20, 0x42c71704d0311a70ada682c8a), (20, 0x42c71704d0311aa22e0b09827),
    (20, 0x42c71704d05b42782c262188a), (20, 0x42c71704d0311a70988b82c8a), (20, 0x42c71704d0311a70adab2188a)
  ]⟩, #v[44, 23, 28, 49, 20, 31, 52, 41], #v[26, 3, 18, 47, 5, 8, 39, 10]⟩
]

def depthFiveMPDILRepairs302 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs302.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs302_checked :
    depthFiveMPDILProjectedRepairs302.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs302_checked :
    depthFiveMPDILRepairs302.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs302_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
