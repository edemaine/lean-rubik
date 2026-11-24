module

public import Rubik.OddHTMPairedPrepass
public import Rubik.OddHTMDenseVerify
import Mathlib.Tactic

/-! Check a full coset in the paired layout, from the initial search through
the prepasses and explicitly supplied residual solutions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap

theorem Sound.mono {p : PositionPerm} {j k : Nat} {bytes : ByteArray}
    (h : Sound p j bytes) (hle : j ≤ k) : Sound p k bytes := by
  intro g hg
  obtain ⟨hs, hd⟩ := h g hg
  exact ⟨hs, solvedBy_mono hd hle⟩

private theorem empty_sound (p : PositionPerm) (k : Nat) :
    Sound p k (CosetBitmap.zeroBytes (3 * rowCount)) := by
  intro g hg
  rw [rowMarked, readRow_marked] at hg
  simp only [CosetBitmap.marked, CosetBitmap.zeroBytes_getElem!,
    show (0 : UInt8).toNat = 0 by decide, Nat.zero_testBit] at hg
  contradiction

def insertHit (bytes : ByteArray) (g : preservedPhase) : ByteArray :=
  insert bytes (PairedPhaseTwo.coords g)

def searchSeed (estimate : PhaseKey → Nat) (p : cubeGroup) : Nat → ByteArray
  | 0 => CosetBitmap.foldPhaseHits estimate insertHit 0 none (.ofPosition p)
    (CosetBitmap.zeroBytes (3 * rowCount))
  | n + 1 => CosetBitmap.foldPhaseHits estimate insertHit (n + 1) none (.ofPosition p)
    (searchSeed estimate p n)

theorem searchSeed_sound (estimate : PhaseKey → Nat) (p : cubeGroup) (n : Nat) :
    Sound p.val n (searchSeed estimate p n) := by
  have h (n : Nat) (bytes : ByteArray) (hb : Sound p.val n bytes) :
      Sound p.val n (CosetBitmap.foldPhaseHits estimate insertHit n none (.ofPosition p) bytes) :=
    CosetBitmap.foldPhaseHits_sound estimate _ (Sound p.val n)
      (fun _ g hprev hhit => insert_sound hprev g hhit) n none _ []
      (by simp [DenseSearchState.ofPosition]) (by simp) hb
  induction n with
  | zero => exact h 0 _ (empty_sound _ _)
  | succ n ih => exact h (n + 1) _ (ih.mono (Nat.le_succ n))

def checkCoset (estimate : PhaseKey → Nat) (budget : Nat) (job : CosetJob) : Bool :=
  if job.searchDepth + job.passes ≤ budget then
    let p := CosetBitmap.wordPosition job.representative
    let seed := searchSeed estimate p job.searchDepth
    let reached := passes seed job.passes
    let complete := job.residual.foldl (CosetBitmap.markResidual insertHit p budget) reached
    CosetBitmap.fullBytes complete (3 * rowCount)
  else false

theorem checkCoset_sound {estimate : PhaseKey → Nat} {budget : Nat} {job : CosetJob}
    (h : checkCoset estimate budget job = true) {g : PositionPerm}
    (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne job.position) :
    SolvedBy budget g := by
  unfold checkCoset at h
  split at h
  · rename_i hbudget
    let p := CosetBitmap.wordPosition job.representative
    have hs := searchSeed_sound estimate p job.searchDepth
    have hp := (passes_sound hs job.passes).mono hbudget
    have hr := List.foldlRecOn (motive := Sound p.val budget)
      job.residual (CosetBitmap.markResidual insertHit p budget) hp (fun _ hbytes w _ =>
        CosetBitmap.markResidual_sound _ (Sound p.val budget)
          (fun _ r hb hh => insert_sound hb r hh) hbytes w)
    apply CosetBitmap.solvedBy_of_coset_coverage p _ hg hphase
    intro a
    apply hr a
    rw [rowMarked, readRow_marked]
    apply CosetBitmap.fullBytes_sound h
    have hi := rowIndex_lt (PairedPhaseTwo.coords a).1 (PairedPhaseTwo.coords a).2.1
    have hb := (PairedPhaseTwo.coords a).2.2.isLt
    unfold bitIndex
    omega
  · contradiction

end Rubik.Cube.Odd.HTM.PairedBitmap
