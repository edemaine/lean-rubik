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

def depthFiveMHNGNProjectedRepairs1 : List CosetProjectedSolutionColumn := [
  ⟨⟨1460, 22361, #v[
    (20, 0x505280b88a0b5615b530334ed), (20, 0x505280b887241645c1015b4ed), (20, 0x505280b88a0b4cd591215b4ed),
    (20, 0x505280b88724164305245c14d), (20, 0x505280b887240d0585245c14d), (20, 0x505280b887240d05850d3414d),
    (20, 0x2288d499c80ac29699a982c2d), (20, 0x505280b887240d033530334ed), (20, 0x505280b887240d0335045c14d),
    (20, 0x505280b88a0b4cd3412d3414d), (20, 0x2288d499c80ac296ac292182d), (20, 0x505280b887241645c12d3414d)
  ]⟩, #v[20, 31, 28, 23, 52, 49, 44, 41], #v[18, 3, 8, 5, 39, 47, 26, 10]⟩,
  ⟨⟨1460, 30487, #v[
    (20, 0x6a20a62c886ada78056d22c87), (20, 0x6a20a61a098182a0b5648182a), (20, 0x6a20a61a098182a0b4d00ac2a),
    (20, 0x6a20a62c886988a2416169887), (20, 0x6a20a61a0821a07691700ac2a), (20, 0x6a20a61a0821a07690c169887),
    (20, 0x6a20a61a0982e07691700ac2a), (20, 0x6a4cd3b8f0225a60a2012208a), (20, 0x6a20a61a0822c8a240cd22c87),
    (20, 0x6a20a61a0822c870b5648182a), (20, 0x6a20a61a0821a0a804c48182a), (20, 0x6a20a61a0822c870b4d00ac2a)
  ]⟩, #v[20, 31, 28, 23, 52, 49, 44, 41], #v[39, 5, 18, 10, 26, 8, 47, 3]⟩,
  ⟨⟨1460, 31943, #v[
    (20, 0x69a0a72c886ada78056d22c87), (20, 0x69a0a71a098182a0b5648182a), (20, 0x69a0a71a098182a0b4d00ac2a),
    (20, 0x69a0a72c886988a2416169887), (20, 0x69a0a71a0821a07691700ac2a), (20, 0x69a0a71a0821a07690c169887),
    (20, 0x69a0a71a0982e07691700ac2a), (20, 0x51166230f0225a60a2012208a), (20, 0x69a0a71a0822c8a240cd22c87),
    (20, 0x69a0a71a0822c870b5648182a), (20, 0x69a0a71a0821a0a804c48182a), (20, 0x69a0a71a0822c870b4d00ac2a)
  ]⟩, #v[20, 31, 28, 23, 52, 49, 44, 41], #v[39, 10, 18, 5, 47, 8, 26, 3]⟩,
  ⟨⟨1460, 37218, #v[
    (20, 0x6a1a76188882601484d0311a6), (20, 0x6a1a7618890a201484d0311a6), (20, 0x6a1a762da982090411613408b),
    (20, 0x6a1a76188882090410cd5c08b), (20, 0x6a1a7618890a42d404d0311a6), (20, 0x6a1a761888820904c16d5c08b),
    (20, 0x6a1a762da82249041161591a6), (20, 0x699a7704e434104305100a027), (20, 0x6a1a761888826014416d5c08b),
    (20, 0x6a1a7618888209041161591a6), (20, 0x6a1a76188882090411613408b), (20, 0x6a1a762da8221a449161591a6)
  ]⟩, #v[20, 31, 28, 23, 52, 49, 44, 41], #v[47, 10, 39, 5, 3, 26, 8, 18]⟩
]

def depthFiveMHNGNRepairs1 : List CosetSolutionColumn := depthFiveMHNGNProjectedRepairs1.map CosetProjectedSolutionColumn.column

private theorem depthFiveMHNGNProjectedRepairs1_checked :
    depthFiveMHNGNProjectedRepairs1.all (CosetProjectedSolutionColumn.check depthFiveMHNGNUndo 20) = true := by
  decide +kernel

theorem depthFiveMHNGNRepairs1_checked :
    depthFiveMHNGNRepairs1.all (CosetSolutionColumn.check depthFiveMHNGNUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMHNGNProjectedRepairs1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
