module

public import Rubik.OddHTMDenseSearch
import Mathlib.Tactic

/-! Check an entire coset using the dense index for both search hits and
the phase-two prepasses. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

namespace CosetBitmap

def densePrepasses (seed : ByteArray) : ℕ → ByteArray
  | 0 => seed
  | n + 1 => densePrepass (densePrepasses seed n)

theorem densePrepasses_sound {p : PositionPerm} {k : ℕ} {bytes : ByteArray}
    (h : DenseSound p k bytes) (n : ℕ) :
    DenseSound p (k + n) (densePrepasses bytes n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact densePrepass_sound ih

def wordPosition (w : List Turn) : cubeGroup := ⟨eval action w, word_mem_cubeGroup w⟩

def markResidual {A : Type} (mark : A → preservedPhase → A)
    (p : cubeGroup) (k : ℕ) (acc : A) (w : List Turn) : A :=
  if w.length ≤ k then
    let q := wordPosition w * p
    if h : phaseOne q.val = phaseOne 1 then
      let hit : preservedPhase := ⟨q.val, q.property, phaseOne_solved_iff.mp h⟩
      mark acc hit
    else acc
  else acc

theorem markResidual_sound {A : Type} (mark : A → preservedPhase → A) (valid : A → Prop)
    {p : cubeGroup} {k : ℕ} {acc : A}
    (hmark : ∀ a g, valid a → CosetHit p.val k g.val → valid (mark a g))
    (h : valid acc) (w : List Turn) : valid (markResidual mark p k acc w) := by
  unfold markResidual
  split
  · rename_i hlen
    dsimp only
    split
    · rename_i hphase
      apply hmark _ _ h
      exact cosetHit_iff.mpr ⟨phaseOne_solved_iff.mp hphase, w, hlen, rfl⟩
    · exact h
  · exact h

def denseResidualAt (p : cubeGroup) (k : ℕ) (bytes : ByteArray) (w : List Turn) : ByteArray :=
  markResidual (fun acc g => insert acc (denseRank g).val) p k bytes w

theorem denseResidualAt_sound {p : cubeGroup} {k : ℕ} {bytes : ByteArray}
    (h : DenseSound p.val k bytes) (w : List Turn) :
    DenseSound p.val k (denseResidualAt p k bytes w) :=
  markResidual_sound _ (DenseSound p.val k) (fun _ g hb hh => denseInsert_sound hb g hh) h w

theorem solvedBy_of_coset_coverage (p : cubeGroup) {k : Nat}
    (h : ∀ a : preservedPhase, CosetHit p.val k a.val)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne p.val) :
    SolvedBy k g := by
  have hm : g⁻¹ * p.val ∈ preservedPhase :=
    phaseTwoGroup_eq ▸ (phaseOne_eq_iff_phaseTwo p.property hg).mp hphase.symm
  have hh := (h ⟨_, hm⟩).2
  change SolvedBy k (p.val * (g⁻¹ * p.val)⁻¹) at hh
  rwa [show p.val * (g⁻¹ * p.val)⁻¹ = g by group] at hh

end CosetBitmap

def checkDenseCoset (estimate : PhaseKey → ℕ) (k : ℕ) (job : CosetJob) : Bool :=
  if job.searchDepth + job.passes ≤ k then
    let p := CosetBitmap.wordPosition job.representative
    let seed := CosetBitmap.denseSeed estimate p job.searchDepth
    let passes := CosetBitmap.densePrepasses seed job.passes
    let all := job.residual.foldl (CosetBitmap.denseResidualAt p k) passes
    CosetBitmap.fullBytes all 2438553600
  else false

theorem checkDenseCoset_sound {estimate : PhaseKey → ℕ} {k : ℕ} {job : CosetJob}
    (h : checkDenseCoset estimate k job = true) {g : PositionPerm}
    (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne job.position) :
    SolvedBy k g := by
  unfold checkDenseCoset at h
  split at h
  · rename_i hbudget
    let p := CosetBitmap.wordPosition job.representative
    have hs := CosetBitmap.denseSeed_sound estimate p job.searchDepth
    have hp := (CosetBitmap.densePrepasses_sound hs job.passes).mono hbudget
    have hr := List.foldlRecOn (motive := CosetBitmap.DenseSound p.val k)
      job.residual (CosetBitmap.denseResidualAt p k) hp
      (fun _ hbytes w _ => CosetBitmap.denseResidualAt_sound hbytes w)
    exact CosetBitmap.solvedBy_of_coset_coverage p
      (CosetBitmap.denseFull_coset hr h) hg hphase
  · contradiction

end Rubik.Cube.Odd.HTM
