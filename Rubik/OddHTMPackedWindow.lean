module

public import Rubik.OddHTMPackedJob
import Mathlib.Tactic

/-! Share consecutive phase-two layers across a batch of cosets.
Each layer can be paired with its own phase-one entry depth. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

structure PackedEntryLayer where
  entryDepth : Nat
  radius : Nat
  bitmap : ByteArray

def PackedEntryLayer.valid (budget : Nat) (layer : PackedEntryLayer) : Prop :=
  RowSound 1 layer.radius layer.bitmap ∧ layer.entryDepth + layer.radius ≤ budget

structure PackedLayerWindow where
  main : PackedEntryLayer
  lower : List PackedEntryLayer

def PackedLayerWindow.layers (window : PackedLayerWindow) : List PackedEntryLayer :=
  window.main :: window.lower

def phaseTwoEntryWindow (budget start : Nat) : Nat → PackedLayerWindow
  | 0 =>
    let seed := rowSingleton (rowCoords (1 : preservedPhase))
    ⟨⟨budget - start, start, parallelRowPasses fastPhaseTwoRowPulls seed start⟩, []⟩
  | n + 1 =>
    let prior := phaseTwoEntryWindow budget start n
    let radius := prior.main.radius + 1
    let bitmap := gatherRowsParallel fastPhaseTwoRowPulls prior.main.bitmap
    ⟨⟨budget - radius, radius, bitmap⟩, prior.layers⟩

theorem phaseTwoEntryWindow_spec {budget start n : Nat} (h : start + n ≤ budget) :
    let window := phaseTwoEntryWindow budget start n
    window.main.radius = start + n ∧ window.main.entryDepth + window.main.radius = budget ∧
      ∀ layer ∈ window.layers, layer.valid budget := by
  induction n with
  | zero =>
    simp only [phaseTwoEntryWindow, PackedLayerWindow.layers, Nat.add_zero, List.mem_singleton]
    have hb : budget - start + start = budget := Nat.sub_add_cancel (by omega)
    have hs := phaseTwoLayer_sound start
    rw [phaseTwoLayer, ← fastPhaseTwoRowPulls_eq] at hs
    exact ⟨trivial, hb, fun layer he => he.symm ▸ ⟨hs, hb.le⟩⟩
  | succ n ih =>
    let prior := phaseTwoEntryWindow budget start n
    obtain ⟨hr, _, hv⟩ := ih (by omega)
    have hm : prior.main ∈ prior.layers := List.mem_cons_self
    have hp := (hv prior.main hm).1
    have hs := gatherRowsParallel_sound hp
    rw [← fastPhaseTwoRowPulls_eq] at hs
    have hb : budget - (prior.main.radius + 1) + (prior.main.radius + 1) = budget :=
      Nat.sub_add_cancel (by change prior.main.radius = start + n at hr; omega)
    refine ⟨?_, hb, ?_⟩
    · change prior.main.radius + 1 = start + (n + 1)
      change prior.main.radius = start + n at hr
      rw [hr, Nat.add_assoc]
    · intro layer hm
      change layer ∈ (⟨budget - (prior.main.radius + 1), prior.main.radius + 1,
        gatherRowsParallel fastPhaseTwoRowPulls prior.main.bitmap⟩ : PackedEntryLayer) ::
          prior.layers at hm
      rcases List.mem_cons.mp hm with he | he
      · exact he.symm ▸ ⟨hs, hb.le⟩
      · exact hv layer he

structure PackedWindowJob where
  base : List Turn
  primary : List Turn
  groups : List (List (List Turn))

def PackedWindowJob.probes (job : PackedWindowJob) (window : PackedLayerWindow) :
    List PackedShiftCheck :=
  (window.layers.zip job.groups).flatMap fun (layer, words) =>
    (entryShiftsThrough job.base layer.entryDepth words).map fun shift =>
      ⟨layer.bitmap, shift, layer.entryDepth, layer.radius⟩

theorem PackedWindowJob.probes_sound (job : PackedWindowJob) (window : PackedLayerWindow)
    {budget : Nat} (hwindow : ∀ layer ∈ window.layers, layer.valid budget) :
    ∀ c ∈ job.probes window, c.sound (eval action job.base) budget := by
  intro c hc
  obtain ⟨⟨layer, words⟩, hl, hshift⟩ := List.mem_flatMap.mp hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hshift
  obtain ⟨hs, hb⟩ := hwindow layer (List.of_mem_zip hl).1
  exact ⟨entryShiftsThrough_sound _ _ _ a ha, hs, hb⟩

def PackedWindowJob.check (job : PackedWindowJob) (window : PackedLayerWindow)
    (pull : preservedPhase → RowPull) (residual : preservedPhase → Array MissingRow) : Bool :=
  job.groups.length == window.layers.length &&
    job.base.length ≤ window.main.entryDepth && job.primary.length ≤ window.main.entryDepth &&
    match entryShift job.base job.primary with
    | none => false
    | some a => checkPackedShifts (residual a) pull (job.probes window)

theorem PackedWindowJob.check_sound {job : PackedWindowJob} {window : PackedLayerWindow}
    {budget : Nat} {pull : preservedPhase → RowPull} {residual : preservedPhase → Array MissingRow}
    (hpull : ∀ a, pull a = rowPull a⁻¹)
    (hresidual : ∀ a, residual a = packedShiftResidual window.main.bitmap
      (missingRows window.main.bitmap) a)
    (hbudget : window.main.entryDepth + window.main.radius = budget)
    (hwindow : ∀ layer ∈ window.layers, layer.valid budget)
    (hcheck : job.check window pull residual = true)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.base)) :
    SolvedBy budget g := by
  simp only [PackedWindowJob.check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨_, hbase⟩, hp⟩, hcheck⟩ := hcheck
  cases ha : entryShift job.base job.primary with
  | none => simp [ha] at hcheck
  | some a =>
    simp only [ha] at hcheck
    rw [hresidual] at hcheck
    rw [← hbudget]
    apply solvedBy_of_coset_coverage (wordPosition job.base) _ hg hphase
    have hb := (hwindow window.main (by simp [PackedLayerWindow.layers])).1
    have hp' := job.probes_sound window hwindow
    rw [← hbudget] at hp'
    exact checkPackedShifts_sound hpull (baseEntry_hit _ hbase) (entryShift_hit ha hp)
      hb hp' hcheck

def packedWindowJobsCheck (jobs : List PackedWindowJob) (window : PackedLayerWindow) : Bool :=
  let primary := jobs.filterMap fun job => entryShift job.base job.primary
  let shifts := primary ++ jobs.flatMap fun job => (job.probes window).map PackedShiftCheck.shift
  let pulls := TranslationMemo.build shifts (fun a => fastRowPull a⁻¹)
  let holes := missingRows window.main.bitmap
  let residuals := TranslationMemo.build primary (fun a => subtractRows window.main.bitmap (pulls.get a) holes)
  jobs.all fun job => job.check window pulls.get residuals.get

theorem packedWindowJobsCheck_sound {jobs : List PackedWindowJob} {window : PackedLayerWindow}
    {budget : Nat} (hbudget : window.main.entryDepth + window.main.radius = budget)
    (hwindow : ∀ layer ∈ window.layers, layer.valid budget)
    (hcheck : packedWindowJobsCheck jobs window = true)
    {job : PackedWindowJob} (hj : job ∈ jobs) {g : PositionPerm} (hg : g ∈ cubeGroup)
    (hphase : phaseOne g = phaseOne (eval action job.base)) :
    SolvedBy budget g := by
  unfold packedWindowJobsCheck at hcheck
  apply PackedWindowJob.check_sound _ _ hbudget hwindow (List.all_eq_true.mp hcheck job hj) hg hphase
  · intro a
    rw [TranslationMemo.build_get, fastRowPull_eq]
  · intro a
    rw [TranslationMemo.build_get, TranslationMemo.build_get, packedShiftResidual]

end Rubik.Cube.Odd.HTM
