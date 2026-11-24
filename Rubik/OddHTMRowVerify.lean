module

public import Rubik.OddHTMRowInsert
public import Rubik.OddHTMRowParallel
public import Rubik.OddHTMDenseVerify
import Mathlib.Tactic

/-! Use the packed row passes for an arbitrary coset job, including
searched hits and explicitly supplied residual words. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

namespace CosetBitmap

theorem emptyRows_sound (p : PositionPerm) (k : Nat) :
    RowSound p k (singletonRows 0 0) := by
  intro g hg
  let q := rowCoords g
  change (readRow (singletonRows 0 0) (rowIndex q.1.val q.2.1.val)).toNat.testBit q.2.2.val = true at hg
  rw [readRow_singletonRows _ _ ⟨_, rowIndex_lt q.1 q.2.1⟩, ite_self] at hg
  simp only [show (0 : UInt16).toNat = 0 by decide, Nat.zero_testBit] at hg
  contradiction

def rowSeed (estimate : PhaseKey → ℕ) (p : cubeGroup) : ℕ → ByteArray
  | 0 => foldPhaseHits estimate insertRowHit 0 none (.ofPosition p) (singletonRows 0 0)
  | n + 1 => foldPhaseHits estimate insertRowHit (n + 1) none (.ofPosition p) (rowSeed estimate p n)

theorem rowSeed_sound (estimate : PhaseKey → ℕ) (p : cubeGroup) (n : ℕ) :
    RowSound p.val n (rowSeed estimate p n) := by
  have h (n : ℕ) (bytes : ByteArray) (hb : RowSound p.val n bytes) :
      RowSound p.val n (foldPhaseHits estimate insertRowHit n none (.ofPosition p) bytes) :=
    foldPhaseHits_sound estimate _ (RowSound p.val n) (fun _ g h₀ h₁ => insertRowHit_sound h₀ g h₁)
      n none _ [] (by simp [DenseSearchState.ofPosition]) (by simp) hb
  induction n with
  | zero => exact h 0 _ (emptyRows_sound _ _)
  | succ n ih => exact h (n + 1) _ (ih.mono (Nat.le_succ n))

end CosetBitmap

open CosetBitmap

def checkRowCoset (estimate : PhaseKey → ℕ) (k : ℕ) (job : CosetJob) : Bool :=
  if job.searchDepth + job.passes ≤ k then
    let p := wordPosition job.representative
    let seed := rowSeed estimate p job.searchDepth
    let passes := parallelRowPasses phaseTwoRowPulls seed job.passes
    let all := job.residual.foldl (markResidual insertRowHit p k) passes
    fullRows all
  else false

theorem checkRowCoset_sound {estimate : PhaseKey → ℕ} {k : ℕ} {job : CosetJob}
    (h : checkRowCoset estimate k job = true) {g : PositionPerm}
    (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne job.position) :
    SolvedBy k g := by
  unfold checkRowCoset at h
  split at h
  · rename_i hbudget
    let p := wordPosition job.representative
    have hs := rowSeed_sound estimate p job.searchDepth
    have hp := (parallelRowPasses_sound hs job.passes).mono hbudget
    have hr := List.foldlRecOn (motive := RowSound p.val k)
      job.residual (markResidual insertRowHit p k) hp (fun _ hbytes w _ =>
        markResidual_sound _ (RowSound p.val k) (fun _ r hb hh => insertRowHit_sound hb r hh) hbytes w)
    exact solvedBy_of_coset_coverage p (fullRows_coset hr h) hg hphase
  · contradiction

end Rubik.Cube.Odd.HTM
