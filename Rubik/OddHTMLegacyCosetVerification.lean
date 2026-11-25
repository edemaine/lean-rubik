module

public import Rubik.OddHTMVerify
public import Rubik.OddHTMLegacyChainCheck
import Mathlib.Tactic

/-! Soundness for the original exhaustive check using the verified chains. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

theorem phaseTwoGroup_products (p : PositionPerm) :
    p ∈ phaseTwoGroup ↔ p ∈ phaseTwoChain.products := by
  have h : phaseTwoGroup = phaseTwoChain.generated := chainGroup_eq phaseTwoChain_verified
  have hw := phaseTwoChain_verified
  simp only [verifies, Bool.and_eq_true] at hw
  rw [h, phaseTwoChain.products_eq_generated hw.1.1.1 p]

/-- A verified job provides a bounded solution for every reachable position
with the same phase-one key as its representative. -/
theorem checkCoset_sound {estimate : PhaseKey → ℕ}
    {k : ℕ} {job : CosetJob} (hj : checkCoset estimate k job = true)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hc : phaseOne g = phaseOne job.position) :
    SolvedBy k g := by
  unfold checkCoset at hj
  split at hj
  · rename_i hbound
    let p := job.position
    have hp : p ∈ cubeGroup := word_mem_cubeGroup job.representative
    let a := g⁻¹ * p
    have hm : a ∈ phaseTwoGroup := (phaseOne_eq_iff_phaseTwo hp hg).mp hc.symm
    have hsep := phaseTwoChain_verified
    simp only [verifies, Bool.and_eq_true] at hsep
    have hseed := CosetBitmap.seed_sound phaseTwoChain (estimate := estimate) p job.searchDepth
    have hpass := (CosetBitmap.prepasses_sound hseed job.passes).mono hbound
    have hall := CosetBitmap.sound_markHits hpass _ (CosetBitmap.residualHits_sound p k job.residual)
    have hh := (CosetBitmap.full_coset hsep.1.1.2 hall hj a ((phaseTwoGroup_products a).mp hm)).2
    change SolvedBy k (p * a⁻¹) at hh
    rw [show p * a⁻¹ = g by dsimp [a]; group] at hh
    exact hh
  · contradiction

/-- The per-coset checks and a symmetry cover suffice for the paper's bound. -/
theorem diameter20_of_jobs {estimate : PhaseKey → ℕ}
    (jobs : List CosetJob) (hcheck : jobs.all (checkCoset estimate 20) = true)
    (hcover : ∀ w : List Turn, ∃ s ∈ symmetries, ∃ job ∈ jobs,
      phaseOne (s⁻¹ * eval action w * s) = phaseOne job.position) :
    OuterDiameterLE 20 := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨s, hs, job, hj, hc⟩ := hcover w
  have hg : s⁻¹ * eval action w * s ∈ cubeGroup := by
    -- All 48 symmetries have their inverse in the same set.
    obtain ⟨v, _, he⟩ := word_conjugate (symmetries_inv hs) w
    rw [inv_inv] at he
    rw [← he]
    exact word_mem_cubeGroup v
  have hsol := checkCoset_sound (List.all_eq_true.mp hcheck job hj) hg hc
  have he := solvedBy_conjugate hs hsol
  rwa [show s * (s⁻¹ * eval action w * s) * s⁻¹ = eval action w by group] at he

end Rubik.Cube.Odd.HTM
