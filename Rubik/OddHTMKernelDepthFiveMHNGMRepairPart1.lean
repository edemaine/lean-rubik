module

public import Rubik.OddHTMKernelDepthFiveMHNGMRepairModel
public import Rubik.OddHTMProjectedCosetWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHNGMProjectedRepairs1 : List CosetProjectedSolutionColumn := [
  ⟨⟨1460, 22361, #v[
    (20, 0x438ce338280a1aa6ac860a48b), (20, 0x438ce3382809a0669e090a1a6), (20, 0x438ce3382809a088220a82da6),
    (20, 0x438ce3382809a088220a8188b), (20, 0x438ce3382809a0882427219a6), (20, 0x438ce3382809a090a027219a6),
    (20, 0x438ce3382809a0b0a8280a1a6), (20, 0x438ce3382809a0669e08825a6), (20, 0x438ce338280a1aa6ac8b825a6),
    (20, 0x438ce3382809a0669e090a48b), (20, 0x438ce3382809a090a5a782da6), (20, 0x438ce3382809a066a9a86a08b)
  ]⟩, #v[20, 31, 28, 23, 52, 49, 44, 41], #v[18, 3, 8, 5, 39, 47, 26, 10]⟩,
  ⟨⟨1460, 30487, #v[
    (20, 0x6220a62c886ada78056d22c87), (20, 0x6220a61a098182a0b5648182a), (20, 0x6220a61a098182a0b4d00ac2a),
    (20, 0x6220a62c886988a2416169887), (20, 0x6220a61a0821a07691700ac2a), (20, 0x6220a61a0821a07690c169887),
    (20, 0x6220a61a0982e07691700ac2a), (20, 0x62510532070ada4385643408b), (20, 0x6220a61a0822c8a240cd22c87),
    (20, 0x6220a61a0822c870b5648182a), (20, 0x6220a61a0821a0a804c48182a), (20, 0x6220a61a0822c870b4d00ac2a)
  ]⟩, #v[20, 31, 28, 23, 52, 49, 44, 41], #v[39, 5, 18, 10, 26, 8, 47, 3]⟩,
  ⟨⟨1460, 31943, #v[
    (20, 0x61a0a72c886ada78056d22c87), (20, 0x61a0a71a098182a0b5648182a), (20, 0x61a0a71a098182a0b4d00ac2a),
    (20, 0x61a0a72c886988a2416169887), (20, 0x61a0a71a0821a07691700ac2a), (20, 0x61a0a71a0821a07690c169887),
    (20, 0x61a0a71a0982e07691700ac2a), (20, 0x6250d3b0f0225a60a2012208a), (20, 0x61a0a71a0822c8a240cd22c87),
    (20, 0x61a0a71a0822c870b5648182a), (20, 0x61a0a71a0821a0a804c48182a), (20, 0x61a0a71a0822c870b4d00ac2a)
  ]⟩, #v[20, 31, 28, 23, 52, 49, 44, 41], #v[39, 10, 18, 5, 47, 8, 26, 3]⟩,
  ⟨⟨1460, 37218, #v[
    (20, 0x621a76188882601484d0311a6), (20, 0x621a7618890a201484d0311a6), (20, 0x621a762da982090411613408b),
    (20, 0x621a76188882090410cd5c08b), (20, 0x621a7618890a42d404d0311a6), (20, 0x621a761888820904c16d5c08b),
    (20, 0x621a762da82249041161591a6), (20, 0x619a7704e434104305100a027), (20, 0x621a761888826014416d5c08b),
    (20, 0x621a7618888209041161591a6), (20, 0x621a76188882090411613408b), (20, 0x621a762da8221a449161591a6)
  ]⟩, #v[20, 31, 28, 23, 52, 49, 44, 41], #v[47, 10, 39, 5, 3, 26, 8, 18]⟩
]

def depthFiveMHNGMRepairs1 : List CosetSolutionColumn := depthFiveMHNGMProjectedRepairs1.map CosetProjectedSolutionColumn.column

private theorem depthFiveMHNGMProjectedRepairs1_checked :
    depthFiveMHNGMProjectedRepairs1.all (CosetProjectedSolutionColumn.check depthFiveMHNGMUndo 20) = true := by
  decide +kernel

theorem depthFiveMHNGMRepairs1_checked :
    depthFiveMHNGMRepairs1.all (CosetSolutionColumn.check depthFiveMHNGMUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMHNGMProjectedRepairs1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
