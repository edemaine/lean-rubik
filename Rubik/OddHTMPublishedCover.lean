module

public import Rubik.OddHTMEdgeCoverCheck
public import Rubik.OddHTMJobCover
public import Rubik.OddHTMDenseVerify
public import Rubik.OddHTMRowVerify
import Mathlib.Tactic

/-! Connect the checked edge cover to the depth-twenty coset jobs. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

theorem publishedEdgeCover (w : List Turn) :
    ∃ (s : PositionPerm) (hs : s ∈ symmetries),
      publishedCover.selected (reorientEdgePattern s hs (wordEdgePattern w)).coverKey = true := by
  have h := publishedCover_check
  unfold publishedCoverCheck at h
  exact edgeCoverCheck_sound _ (Bool.and_eq_true_iff.mp h).2 _ (wordEdgePattern_valid w)

theorem reorientEdgePattern_word (s : PositionPerm) (hs : s ∈ symmetries) (w v : List Turn)
    (he : eval action v = s⁻¹ * eval action w * s) :
    reorientEdgePattern s hs (wordEdgePattern w) = wordEdgePattern v := by
  rw [wordEdgePattern, reorientEdgePattern_comp]
  let a := (symmetryEdgeAction s⁻¹ (symmetries_inv hs)).comp
    ((edgeOccupants w).comp (symmetryEdgeAction s hs))
  change a.pattern = (edgeOccupants v).pattern
  funext i
  have h : a.onSticker (i, 0) = (edgeOccupants v).onSticker (i, 0) := by
    apply Function.LeftInverse.injective edgeCode_sticker
    rw [show edgeSticker (a.onSticker (i, 0)) =
      (s⁻¹ * eval action w * s).symm (edgeSticker (i, 0)) from conjugatedEdges_apply s hs w (i, 0),
      edgeOccupants_apply, he]
  have hp : a.piece i = (edgeOccupants v).piece i := congrArg Prod.fst h
  have hf : a.flip i = (edgeOccupants v).flip i := by
    simpa [EdgeAction.onSticker] using congrArg Prod.snd h
  simp only [EdgeAction.pattern, hp, hf]

/-- Checking the selected jobs suffices. Within each selected edge class, jobs
may use the axial symmetry to change their representative. -/
theorem diameter20_of_published_job_solutions (jobs : List CosetJob)
    (hsolve : ∀ job ∈ jobs, ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne job.position → SolvedBy 20 g)
    (hjobs : ∀ w : List Turn, publishedCover.selected (wordEdgePattern w).coverKey = true →
      ∃ a ∈ axialSymmetries, ∃ job ∈ jobs,
        phaseOne (a⁻¹ * eval action w * a) = phaseOne job.position) :
    OuterDiameterLE 20 := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨s, hs, hsel⟩ := publishedEdgeCover w
  obtain ⟨v, _, hv⟩ := word_conjugate (symmetries_inv hs) w
  rw [inv_inv] at hv
  rw [reorientEdgePattern_word s hs w v hv] at hsel
  obtain ⟨a, ha, job, hj, hkey⟩ := hjobs v hsel
  have ha' := List.mem_of_mem_filter ha
  obtain ⟨u, _, hu⟩ := word_conjugate (symmetries_inv ha') v
  rw [inv_inv] at hu
  have hg : a⁻¹ * eval action v * a ∈ cubeGroup := hu ▸ word_mem_cubeGroup u
  have h₁ := hsolve job hj _ hg hkey
  have h₂ := solvedBy_conjugate ha' h₁
  rw [show a * (a⁻¹ * eval action v * a) * a⁻¹ = eval action v by group] at h₂
  have h₃ := solvedBy_conjugate hs h₂
  rw [hv, show s * (s⁻¹ * eval action w * s) * s⁻¹ = eval action w by group] at h₃
  exact h₃

theorem diameter20_of_published_jobs {estimate : PhaseKey → ℕ}
    (jobs : List CosetJob) (hcheck : jobs.all (checkCoset estimate 20) = true)
    (hjobs : ∀ w : List Turn, publishedCover.selected (wordEdgePattern w).coverKey = true →
      ∃ a ∈ axialSymmetries, ∃ job ∈ jobs,
        phaseOne (a⁻¹ * eval action w * a) = phaseOne job.position) :
    OuterDiameterLE 20 :=
  diameter20_of_published_job_solutions jobs
    (fun job hj _ hg hkey => checkCoset_sound (List.all_eq_true.mp hcheck job hj) hg hkey) hjobs

private theorem checked_jobCover {jobs : List CosetJob}
    (hcover : checkJobCover publishedCover jobs = true)
    (w : List Turn) (hw : publishedCover.selected (wordEdgePattern w).coverKey = true) :
    ∃ a ∈ axialSymmetries, ∃ job ∈ jobs,
      phaseOne (a⁻¹ * eval action w * a) = phaseOne job.position := by
  obtain ⟨s, hs, job, hj, hkey⟩ := checkJobCover_sound hcover w hw
  have hs' := List.mem_of_mem_filter hs
  obtain ⟨v, _, hv⟩ := word_conjugate (symmetries_inv hs') w
  rw [inv_inv] at hv
  have he := reorientEdgePattern_word s hs' w v hv
  have hk := axialJobKey_word s hs w v (congrArg EdgePattern.coverKey he) hv
  refine ⟨s, hs, job, hj, ?_⟩
  rw [← hv]
  exact phaseOne_of_jobKey_eq (hk.symm.trans hkey)

/-- The computed edge cover and two Boolean certificate checks leave no
additional assumptions about the choice of job representatives. -/
theorem diameter20_of_checked_jobs {estimate : PhaseKey → ℕ} (jobs : List CosetJob)
    (hsolved : jobs.all (checkCoset estimate 20) = true)
    (hcover : checkJobCover publishedCover jobs = true) :
    OuterDiameterLE 20 :=
  diameter20_of_published_jobs jobs hsolved (checked_jobCover hcover)

theorem diameter20_of_checked_dense_jobs {estimate : PhaseKey → ℕ} (jobs : List CosetJob)
    (hsolved : jobs.all (checkDenseCoset estimate 20) = true)
    (hcover : checkJobCover publishedCover jobs = true) :
    OuterDiameterLE 20 :=
  diameter20_of_published_job_solutions jobs
    (fun job hj _ hg hkey => checkDenseCoset_sound (List.all_eq_true.mp hsolved job hj) hg hkey)
    (checked_jobCover hcover)

theorem diameter20_of_checked_row_jobs {estimate : PhaseKey → ℕ} (jobs : List CosetJob)
    (hsolved : jobs.all (checkRowCoset estimate 20) = true)
    (hcover : checkJobCover publishedCover jobs = true) :
    OuterDiameterLE 20 :=
  diameter20_of_published_job_solutions jobs
    (fun job hj _ hg hkey => checkRowCoset_sound (List.all_eq_true.mp hsolved job hj) hg hkey)
    (checked_jobCover hcover)

end Rubik.Cube.Odd.HTM
