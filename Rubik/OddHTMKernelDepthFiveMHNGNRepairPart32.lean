module

public import Rubik.OddHTMKernelDepthFiveMHNGNRepairModel
public import Rubik.OddHTMProjectedCosetWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHNGNProjectedRepairs32 : List CosetProjectedSolutionColumn := [
  ⟨⟨27256, 22948, #v[
    (20, 0x505280b1444b4ed0a5a430530), (20, 0x505280b0e14c0f02209033510), (20, 0x505280b0e14c0c46982b0b4f0),
    (20, 0x505280b0e1410e46a49058530), (20, 0x505280b0e1410cd0ac8b24150), (20, 0x51166230d051124699a80ae06),
    (20, 0x505280b0e1410e46a1a430530), (20, 0x505280b0e1410e46a49033510), (20, 0x505280b0e14c14d0a5a430530),
    (20, 0x51166230d03851022da80982b), (20, 0x505280b0e1410cd09a060b4f0), (20, 0x505280b0e141141822015b510)
  ]⟩, #v[44, 31, 52, 23, 49, 28, 41, 20], #v[18, 3, 47, 5, 10, 8, 39, 26]⟩,
  ⟨⟨27256, 40020, #v[
    (20, 0x699a761c2923524585015860a), (20, 0x699a761c2868501341215860a), (20, 0x699a761c286852d5c1215860a),
    (20, 0x699a761c2868501591303060a), (20, 0x699a761c2868501341103060a), (20, 0x699a761c286852d3052d311a7),
    (20, 0x699a761c292350d305015860a), (20, 0x699a761c286850159104591a7), (20, 0x699a761c286852d305015860a),
    (20, 0x699a761c292350d3052d311a7), (20, 0x699a761c29235245852d311a7), (20, 0x505280b0e44b6043410148550)
  ]⟩, #v[44, 31, 52, 23, 49, 28, 41, 20], #v[47, 3, 26, 8, 39, 10, 18, 5]⟩
]

def depthFiveMHNGNRepairs32 : List CosetSolutionColumn := depthFiveMHNGNProjectedRepairs32.map CosetProjectedSolutionColumn.column

private theorem depthFiveMHNGNProjectedRepairs32_checked :
    depthFiveMHNGNProjectedRepairs32.all (CosetProjectedSolutionColumn.check depthFiveMHNGNUndo 20) = true := by
  decide +kernel

theorem depthFiveMHNGNRepairs32_checked :
    depthFiveMHNGNRepairs32.all (CosetSolutionColumn.check depthFiveMHNGNUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMHNGNProjectedRepairs32_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
