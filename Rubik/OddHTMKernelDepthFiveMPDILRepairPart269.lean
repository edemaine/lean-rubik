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

def depthFiveMPDILProjectedRepairs269 : List CosetProjectedSolutionColumn := [
  ⟨⟨22887, 9260, #v[
    (20, 0x42caf719a4504c1584860c0d0), (20, 0x42caf719a43916d3048b68570), (20, 0x42caf719a450570304860c0d0),
    (20, 0x42c6f71130391103b42969c30), (20, 0x42caf719a4390c45848b68570), (20, 0x42caf719a43916d5b60668570),
    (20, 0x42caf72c2d540d0304860c0d0), (20, 0x42caf719a43916d5b60b0c0d0), (20, 0x42caf719a4504c13360b0c0d0),
    (20, 0x42caf719a4504c13360668570), (20, 0x42caf71a045b60622da769170), (20, 0x42caf72c2d3b4cd5b60668570)
  ]⟩, #v[41, 20, 49, 28, 31, 23, 52, 44], #v[5, 39, 47, 10, 8, 3, 26, 18]⟩,
  ⟨⟨22887, 13959, #v[
    (20, 0x42c71718303110d4c170490cd), (20, 0x42c7172e04335014356d4416d), (20, 0x42c71718303110d4c0c1410cd),
    (20, 0x42c71718305b52d410d0490cd), (20, 0x42c71718305b501490d0490cd), (20, 0x42c71718303110d4c0c14c16d),
    (20, 0x42c717183031124485614c16d), (20, 0x42c7172e04585214356d4416d), (20, 0x5a0b1618866c16d412072412d),
    (20, 0x42c71718303112444170490cd), (20, 0x42c71718303110d410d0490cd), (20, 0x42c71718305b5014356d4416d)
  ]⟩, #v[41, 20, 49, 28, 31, 23, 52, 44], #v[8, 39, 18, 3, 5, 10, 47, 26]⟩,
  ⟨⟨22887, 27252, #v[
    (20, 0x5a06f61da621da90c0e4699a4), (20, 0x5a06f61da621da88115022da4), (20, 0x5a06f61da6240ed4408a22da4),
    (20, 0x5a06f61da6240ed48607699a4), (20, 0x5a06f61da969c29234e481a04), (20, 0x5a06f61da80a9a9810f00ae04),
    (20, 0x5a06f61da809e09685500ae04), (20, 0x5a06f61da6241504342722da4), (20, 0x5a06f61da809e080c14481a04),
    (20, 0x5a06f61da96a8890c14481a04), (20, 0x5a06f61da622a08684f022da4), (20, 0x5a06f61da80c0f04060a81a04)
  ]⟩, #v[41, 20, 49, 28, 31, 23, 52, 44], #v[26, 10, 47, 5, 39, 3, 18, 8]⟩,
  ⟨⟨22887, 33866, #v[
    (20, 0x42cb174161434305916453570), (20, 0x42cb1740c43b5045c08d4112d), (20, 0x42cb1740c45412d3408d4112d),
    (20, 0x42cb1740cd411a15c10d51130), (20, 0x42cb1740c43b504306044410d), (20, 0x42cb1741243c1645c08d4112d),
    (20, 0x42cb17412453561311a14912d), (20, 0x42cb1740cd411a15c0c13b570), (20, 0x42cb1740c43b530586044410d),
    (20, 0x42cb1740cd411a1304cd504d0), (20, 0x42cb1740c454101311a14912d), (20, 0x42cb17410d390c45c08d4112d)
  ]⟩, #v[41, 20, 49, 28, 31, 23, 52, 44], #v[39, 3, 8, 18, 10, 5, 26, 47]⟩
]

def depthFiveMPDILRepairs269 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs269.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs269_checked :
    depthFiveMPDILProjectedRepairs269.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs269_checked :
    depthFiveMPDILRepairs269.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs269_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
