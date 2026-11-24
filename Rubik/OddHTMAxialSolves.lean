module

public import Rubik.OddHTMJobCanon
public meta import Rubik.OddHTMCoverView
import Mathlib.Tactic

/-! Transfer a checked coset solution to any reorientation that preserves
the phase-two axis. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 8192 in
private theorem axialInverse_check :
    (let signatures := axialSymmetries.map stickerSignature
     axialSymmetries.all fun s => signatures.contains (stickerSignature s⁻¹)) = true := by
  decide +native

theorem axialSymmetries_inv {s : PositionPerm} (hs : s ∈ axialSymmetries) :
    s⁻¹ ∈ axialSymmetries := by
  have h := List.all_eq_true.mp axialInverse_check s hs
  obtain ⟨t, ht, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  exact stickerSignature_inj he ▸ ht

theorem exists_axialWord {s : PositionPerm} (hs : s ∈ axialSymmetries) (w : List Turn) :
    ∃ v : List Turn, eval action v = s⁻¹ * eval action w * s ∧
      jobKey v = axialJobKey s (jobKey w).1 (jobKey w).2 := by
  have hs' := List.mem_of_mem_filter hs
  obtain ⟨v, _, hv⟩ := word_conjugate (symmetries_inv hs') w
  rw [inv_inv] at hv
  have he := reorientEdgePattern_word s hs' w v hv
  exact ⟨v, hv, (axialJobKey_word s hs w v (congrArg EdgePattern.coverKey he) hv).symm⟩

theorem solvedBy_of_axialJobKey {s : PositionPerm} {base other : List Turn} {k : Nat}
    (hs : s ∈ axialSymmetries)
    (hkey : axialJobKey s (jobKey base).1 (jobKey base).2 = jobKey other)
    (hsolve : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action base) → SolvedBy k g) :
    SolvedBy k (eval action other) := by
  obtain ⟨v, hv, hkv⟩ := exists_axialWord hs base
  have hsame : jobKey v = jobKey other := hkv.trans hkey
  obtain ⟨u, hu, hku⟩ := exists_axialWord (axialSymmetries_inv hs) other
  obtain ⟨b, hb, hkb⟩ := exists_axialWord (axialSymmetries_inv hs) v
  have he : eval action b = eval action base := by
    rw [hb, hv]
    group
  have hk : jobKey u = jobKey b := by
    rw [hku, hkb, hsame]
  have hphase : phaseOne (eval action u) = phaseOne (eval action base) := by
    rw [← he]
    exact phaseOne_of_jobKey_eq hk
  have h := solvedBy_conjugate (symmetries_inv (List.mem_of_mem_filter hs))
    (hsolve (eval action u) (word_mem_cubeGroup u) hphase)
  rwa [hu, show s⁻¹ * ((s⁻¹)⁻¹ * eval action other * s⁻¹) * (s⁻¹)⁻¹ = eval action other by group] at h

end Rubik.Cube.Odd.HTM
