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

def depthFiveMHNGQProjectedRepairs1 : List CosetProjectedSolutionColumn := [
  ⟨⟨1460, 22361, #v[
    (20, 0x82ccd3b88a0b5615b530334ed), (20, 0x82ccd3b887241645c1015b4ed), (20, 0x82ccd3b88a0b4cd591215b4ed),
    (20, 0x82ccd3b88724164305245c14d), (20, 0x82ccd3b887240d0585245c14d), (20, 0x82ccd3b887240d05850d3414d),
    (20, 0x391280bc270b5615b5045c14d), (20, 0x82ccd3b887240d033530334ed), (20, 0x82ccd3b887240d0335045c14d),
    (20, 0x82ccd3b88a0b4cd3412d3414d), (20, 0x391280bc270b4cd59110334ed), (20, 0x82ccd3b887241645c12d3414d)
  ]⟩, #v[20, 31, 28, 23, 52, 49, 44, 41], #v[18, 3, 8, 5, 39, 47, 26, 10]⟩,
  ⟨⟨1460, 30487, #v[
    (20, 0x8220a62c886ada78056d22c87), (20, 0x8220a61a098182a0b5648182a), (20, 0x8220a61a098182a0b4d00ac2a),
    (20, 0x8220a62c886988a2416169887), (20, 0x8220a61a0821a07691700ac2a), (20, 0x8220a61a0821a07690c169887),
    (20, 0x8220a61a0982e07691700ac2a), (20, 0x39166232070ada4385643408b), (20, 0x8220a61a0822c8a240cd22c87),
    (20, 0x8220a61a0822c870b5648182a), (20, 0x8220a61a0821a0a804c48182a), (20, 0x8220a61a0822c870b4d00ac2a)
  ]⟩, #v[20, 31, 28, 23, 52, 49, 44, 41], #v[39, 5, 18, 10, 26, 8, 47, 3]⟩,
  ⟨⟨1460, 31943, #v[
    (20, 0x81a0a72c886ada78056d22c87), (20, 0x81a0a71a098182a0b5648182a), (20, 0x81a0a71a098182a0b4d00ac2a),
    (20, 0x81a0a72c886988a2416169887), (20, 0x81a0a71a0821a07691700ac2a), (20, 0x81a0a71a0821a07690c169887),
    (20, 0x81a0a71a0982e07691700ac2a), (20, 0x39166230f00a606221a122027), (20, 0x81a0a71a0822c8a240cd22c87),
    (20, 0x81a0a71a0822c870b5648182a), (20, 0x81a0a71a0821a0a804c48182a), (20, 0x81a0a71a0822c870b4d00ac2a)
  ]⟩, #v[20, 31, 28, 23, 52, 49, 44, 41], #v[39, 10, 18, 5, 47, 8, 26, 3]⟩,
  ⟨⟨1460, 37218, #v[
    (20, 0x821a76188882601484d0311a6), (20, 0x821a7618890a201484d0311a6), (20, 0x821a762da982090411613408b),
    (20, 0x821a76188882090410cd5c08b), (20, 0x821a7618890a42d404d0311a6), (20, 0x821a761888820904c16d5c08b),
    (20, 0x821a762da82249041161591a6), (20, 0x819a7704e434104305100a027), (20, 0x821a761888826014416d5c08b),
    (20, 0x821a7618888209041161591a6), (20, 0x821a76188882090411613408b), (20, 0x821a762da8221a449161591a6)
  ]⟩, #v[20, 31, 28, 23, 52, 49, 44, 41], #v[47, 10, 39, 5, 3, 26, 8, 18]⟩
]

def depthFiveMHNGQRepairs1 : List CosetSolutionColumn := depthFiveMHNGQProjectedRepairs1.map CosetProjectedSolutionColumn.column

private theorem depthFiveMHNGQProjectedRepairs1_checked :
    depthFiveMHNGQProjectedRepairs1.all (CosetProjectedSolutionColumn.check depthFiveMHNGQUndo 20) = true := by
  decide +kernel

theorem depthFiveMHNGQRepairs1_checked :
    depthFiveMHNGQRepairs1.all (CosetSolutionColumn.check depthFiveMHNGQUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMHNGQProjectedRepairs1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
