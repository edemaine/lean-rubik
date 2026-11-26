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

def depthFiveMPDILProjectedRepairs9 : List CosetProjectedSolutionColumn := [
  ⟨⟨565, 4213, #v[
    (20, 0x42cb17188b21c90484e16a027), (20, 0x42cb17188b21c90440f00a427), (20, 0x42cb171886829a4410e48208a),
    (20, 0x42cb17188681e014b5500a427), (20, 0x42cb172dab69da44c0f00a427), (20, 0x42cb17188b2282d435500a427),
    (20, 0x42cb17188b2282d434ed2248a), (20, 0x5a071605b031110221a60a608), (20, 0x42cb172da621c904414d2248a),
    (20, 0x42cb17188681e01404e16a027), (20, 0x42cb17188b21c904414d2248a), (20, 0x42cb17188681e014b4ed2248a)
  ]⟩, #v[20, 23, 49, 28, 31, 44, 52, 41], #v[3, 39, 47, 10, 5, 26, 8, 18]⟩,
  ⟨⟨565, 11527, #v[
    (20, 0x5a0af61c88235305913033428), (20, 0x5a0af61c8823530341215b428), (20, 0x5a0af61c88235045b52430609),
    (20, 0x5a0af61c88235043110430609), (20, 0x5a0af61c88235305913058609), (20, 0x5a0af61c88235043113058609),
    (20, 0x5a0af628280c101305015b428), (20, 0x5a0af61c88235043113033428), (20, 0x42caa8b8f0484c181e0682427),
    (20, 0x5a0af61c89811215c1215b428), (20, 0x5a0af61c89811105913058609), (20, 0x5a0af61c89811103411058609)
  ]⟩, #v[20, 23, 49, 28, 31, 44, 52, 41], #v[8, 10, 3, 5, 26, 18, 47, 39]⟩,
  ⟨⟨565, 11536, #v[
    (20, 0x5a071604ed0a1a80c1504c16d), (20, 0x5a0716055022208234f0410cd), (20, 0x5a07162a04590cd09da4490cd),
    (20, 0x5a0b162da9236098112d304cd), (20, 0x5a071604ed0a488685414416d), (20, 0x5a071604ed0a1a9685414416d),
    (20, 0x5a071604ed0a489234f04c16d), (20, 0x5a071604ed0a1a9684e4490cd), (20, 0x5a07162a043416d09da4490cd),
    (20, 0x5a071604ed0a489234f0410cd), (20, 0x5a071604ed0a1a80c150410cd), (20, 0x5a0716055022208234f04c16d)
  ]⟩, #v[20, 23, 49, 28, 31, 44, 52, 41], #v[8, 10, 3, 5, 39, 47, 18, 26]⟩,
  ⟨⟨565, 11540, #v[
    (20, 0x42cb172a0821a045c0866a209), (20, 0x42cb171da80ac305860b6a209), (20, 0x42cb172a0821a043060b6a209),
    (20, 0x42caf719a80b6088050d59170), (20, 0x42cb171da96988d340866a428), (20, 0x42cb171da80ac305860622028),
    (20, 0x42cb171da96988d3408b0a609), (20, 0x42cb172a0821a043060622028), (20, 0x42cb171da8099a1311a60a609),
    (20, 0x42cb171da80ac303342b22028), (20, 0x42cb172a0982e045c0866a209), (20, 0x42cb171da8099a15b42b22028)
  ]⟩, #v[20, 23, 49, 28, 31, 44, 52, 41], #v[8, 10, 3, 5, 47, 39, 26, 18]⟩,
  ⟨⟨576, 10084, #v[
    (20, 0x5a06f6050d540286a2070988a), (20, 0x5a06f6050d3b488818876a027), (20, 0x5a06f6050d3b4890ac876a027),
    (20, 0x5a06f6050d540286ae072248a), (20, 0x5a06f6050d3b4890ac8a8208a), (20, 0x5a06f6050d3b4888248782c27),
    (20, 0x5a06f6050d3b4888248a6ac8a), (20, 0x5a06f6050d3b4890a08782c27), (20, 0x5a06f6050d3b488821a721827),
    (20, 0x5a06f6050d3b4890a08a6ac8a), (20, 0x5a06f6050d3b4888188a8208a), (20, 0x5a06f6050d3b48882da70a427)
  ]⟩, #v[20, 23, 49, 52, 41, 44, 28, 31], #v[8, 5, 3, 10, 18, 47, 39, 26]⟩,
  ⟨⟨582, 5053, #v[
    (20, 0x5a06f628890b524485500a428), (20, 0x5a06f62888221a43c12d43489), (20, 0x5a06f61c296a5a43c12d43489),
    (20, 0x5a06f61c260ac30504d0591a6), (20, 0x5a06f61c26099a13c0c4311a6), (20, 0x5a06f61c260ac30504d03408b),
    (20, 0x5a06f61c26099a1535703408b), (20, 0x5a06f61c29241104b4e482609), (20, 0x5a06f61c26099a1534c15c08b),
    (20, 0x5a06f61c260ac3050564311a6), (20, 0x5a06f6288621a043b5703408b), (20, 0x5a06f61c260ac30391615c08b)
  ]⟩, #v[20, 23, 49, 52, 44, 41, 28, 31], #v[5, 3, 8, 10, 39, 26, 47, 18]⟩
]

def depthFiveMPDILRepairs9 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs9.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs9_checked :
    depthFiveMPDILProjectedRepairs9.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs9_checked :
    depthFiveMPDILRepairs9.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs9_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
