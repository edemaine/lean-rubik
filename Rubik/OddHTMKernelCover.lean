module

public import Rubik.OddHTMKernelCoverSound
import Rubik.OddHTMKernelCoverChecksA
import Rubik.OddHTMKernelCoverChecksB
import Rubik.OddHTMKernelCoverChecksC
import Rubik.OddHTMKernelCoverChecksD
import Rubik.OddHTMKernelCoverChecksE
import Rubik.OddHTMKernelCoverChecksF
import Rubik.OddHTMKernelCoverChecksG
import Rubik.OddHTMKernelCoverChecksH
import Rubik.OddHTMKernelCoverChecksI
import Rubik.OddHTMKernelCoverChecksJ
import Rubik.OddHTMKernelCoverChecksK
import Mathlib.Tactic

/-! The recorded edge selection covers all reachable patterns under reorientation. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

private theorem coverChunks_checked (q : Fin 96) : coverChunk q = true := by
  fin_cases q
  · exact coverChunkA 0
  · exact coverChunkA 1
  · exact coverChunkA 2
  · exact coverChunkA 3
  · exact coverChunkA 4
  · exact coverChunkA 5
  · exact coverChunkA 6
  · exact coverChunkA 7
  · exact coverChunkA 8
  · exact coverChunkB 0
  · exact coverChunkB 1
  · exact coverChunkB 2
  · exact coverChunkB 3
  · exact coverChunkB 4
  · exact coverChunkB 5
  · exact coverChunkB 6
  · exact coverChunkB 7
  · exact coverChunkB 8
  · exact coverChunkC 0
  · exact coverChunkC 1
  · exact coverChunkC 2
  · exact coverChunkC 3
  · exact coverChunkC 4
  · exact coverChunkC 5
  · exact coverChunkC 6
  · exact coverChunkC 7
  · exact coverChunkC 8
  · exact coverChunkD 0
  · exact coverChunkD 1
  · exact coverChunkD 2
  · exact coverChunkD 3
  · exact coverChunkD 4
  · exact coverChunkD 5
  · exact coverChunkD 6
  · exact coverChunkD 7
  · exact coverChunkD 8
  · exact coverChunkE 0
  · exact coverChunkE 1
  · exact coverChunkE 2
  · exact coverChunkE 3
  · exact coverChunkE 4
  · exact coverChunkE 5
  · exact coverChunkE 6
  · exact coverChunkE 7
  · exact coverChunkE 8
  · exact coverChunkF 0
  · exact coverChunkF 1
  · exact coverChunkF 2
  · exact coverChunkF 3
  · exact coverChunkF 4
  · exact coverChunkF 5
  · exact coverChunkF 6
  · exact coverChunkF 7
  · exact coverChunkF 8
  · exact coverChunkG 0
  · exact coverChunkG 1
  · exact coverChunkG 2
  · exact coverChunkG 3
  · exact coverChunkG 4
  · exact coverChunkG 5
  · exact coverChunkG 6
  · exact coverChunkG 7
  · exact coverChunkG 8
  · exact coverChunkH 0
  · exact coverChunkH 1
  · exact coverChunkH 2
  · exact coverChunkH 3
  · exact coverChunkH 4
  · exact coverChunkH 5
  · exact coverChunkH 6
  · exact coverChunkH 7
  · exact coverChunkH 8
  · exact coverChunkI 0
  · exact coverChunkI 1
  · exact coverChunkI 2
  · exact coverChunkI 3
  · exact coverChunkI 4
  · exact coverChunkI 5
  · exact coverChunkI 6
  · exact coverChunkI 7
  · exact coverChunkI 8
  · exact coverChunkJ 0
  · exact coverChunkJ 1
  · exact coverChunkJ 2
  · exact coverChunkJ 3
  · exact coverChunkJ 4
  · exact coverChunkJ 5
  · exact coverChunkJ 6
  · exact coverChunkJ 7
  · exact coverChunkJ 8
  · exact coverChunkK 0
  · exact coverChunkK 1
  · exact coverChunkK 2
  · exact coverChunkK 3
  · exact coverChunkK 4
  · exact coverChunkK 5

private theorem coverChecked (i : Fin 495) : coverCheck i = true := by
  let index : Fin 11 × Fin 45 ≃ Fin 495 := finProdFinEquiv
  obtain ⟨⟨g, j⟩, rfl⟩ := index.surjective i
  have e : Fin.ofNat 495 (45 * g.val + j.val) = index (g, j) := by
    apply Fin.ext
    have hg := g.isLt
    have hj := j.isLt
    change (45 * g.val + j.val) % 495 = j.val + 45 * g.val
    omega
  rw [← e]
  fin_cases g
  · exact coverCheckA j
  · exact coverCheckB j
  · exact coverCheckC j
  · exact coverCheckD j
  · exact coverCheckE j
  · exact coverCheckF j
  · exact coverCheckG j
  · exact coverCheckH j
  · exact coverCheckI j
  · exact coverCheckJ j
  · exact coverCheckK j

/-- Every valid edge pattern has an orientation in the recorded cover. -/
theorem selected_covers (p : EdgePattern) (hp : p.Valid) :
    ∃ (s : PositionPerm) (hs : s ∈ symmetries),
      selected (reorientEdgePattern s hs p).coverKey = true :=
  covers_of_chunk_checks coverChunks_checked coverChecked p hp

/-- A uniform solution bound for the selected reorientations is a bound
for the entire outer-turn cube. -/
theorem diameter_of_selected_reorientations {k : Nat}
    (hsolve : ∀ (w : List Turn) (s : PositionPerm) (hs : s ∈ symmetries),
      selected (reorientEdgePattern s hs (wordEdgePattern w)).coverKey = true →
      SolvedBy k (s⁻¹ * eval action w * s)) : OuterDiameterLE k := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨s, hs, hc⟩ := selected_covers (wordEdgePattern w) (wordEdgePattern_valid w)
  have h := solvedBy_conjugate hs (hsolve w s hs hc)
  rwa [show s * (s⁻¹ * eval action w * s) * s⁻¹ = eval action w by group] at h

end Rubik.Cube.Odd.HTM.KernelCover
