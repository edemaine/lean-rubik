module

public import Rubik.OddHTMKernelDepthFiveMHNGQRepairModel
public import Rubik.OddHTMProjectedCosetWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHNGQProjectedRepairs32 : List CosetProjectedSolutionColumn := [
  ⟨⟨27256, 22948, #v[
    (20, 0x385280b026825a9685444c0e1), (20, 0x39166239444b5502220b0a604), (20, 0x385280b08921a0b21e0981c24),
    (20, 0x385280b026825a9684e14b541), (20, 0x385280b02b22209810e44c0e1), (20, 0x385280b02682028810e44c0e1),
    (20, 0x385280b02b22208234ed43541), (20, 0x385280b02b22209811414b541), (20, 0x385280b026820290c0f0440e1),
    (20, 0x385280b026825a80c0f0440e1), (20, 0x385280b02682028811414b541), (20, 0x385280b02b22428810e44c0e1)
  ]⟩, #v[44, 31, 52, 23, 49, 28, 41, 20], #v[18, 3, 47, 5, 10, 8, 39, 26]⟩,
  ⟨⟨27256, 40020, #v[
    (20, 0x819a761c2923524585015860a), (20, 0x819a761c2868501341215860a), (20, 0x819a761c286852d5c1215860a),
    (20, 0x819a761c2868501591303060a), (20, 0x819a761c2868501341103060a), (20, 0x819a761c286852d3052d311a7),
    (20, 0x819a761c292350d305015860a), (20, 0x819a761c286850159104591a7), (20, 0x819a761c286852d305015860a),
    (20, 0x819a761c292350d3052d311a7), (20, 0x819a761c29235245852d311a7), (20, 0x385280b8e44351022206819a9)
  ]⟩, #v[44, 31, 52, 23, 49, 28, 41, 20], #v[47, 3, 26, 8, 39, 10, 18, 5]⟩
]

def depthFiveMHNGQRepairs32 : List CosetSolutionColumn := depthFiveMHNGQProjectedRepairs32.map CosetProjectedSolutionColumn.column

private theorem depthFiveMHNGQProjectedRepairs32_checked :
    depthFiveMHNGQProjectedRepairs32.all (CosetProjectedSolutionColumn.check depthFiveMHNGQUndo 20) = true := by
  decide +kernel

theorem depthFiveMHNGQRepairs32_checked :
    depthFiveMHNGQRepairs32.all (CosetSolutionColumn.check depthFiveMHNGQUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMHNGQProjectedRepairs32_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
