module

public import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic

/-! A cost potential for a descriptor stream with variable-size records. -/

@[expose] public section

namespace Rubik.RAMDescriptorWriter

open Cslib.WordRAM

variable {r : ℕ}

/-- Allow the cost of a stream step to depend on its index. This lets a
scan charge longer expansions only where they occur. -/
theorem stream_exec_cost {w n out : ℕ} (idx stop dest : Fin r) (body : Code .standard r)
    (record : ℕ → List ℕ) (R : Data r → Prop) (cost remaining : ℕ → ℕ) (x : Data r)
    (hr : R x) (hi : x.regs idx = 0) (hd : x.regs dest = out)
    (hstop : ∀ y, R y → y.regs stop = n)
    (hcost : ∀ j < n, cost j + 2 + remaining (j + 1) ≤ remaining j)
    (hstep : ∀ y, R y → y.regs idx < n →
      let j := y.regs idx
      let p := y.regs dest
      p = out + ((List.range j).flatMap record).length →
      ∃ z, ExecWithin w body y z (cost j) ∧ R z ∧ z.regs idx = j + 1 ∧
        z.regs dest = p + (record j).length ∧ Block.HoldsList p (record j) z.mem ∧
        ∀ a, a < p ∨ p + (record j).length ≤ a → z.mem a = y.mem a) :
    ∃ y, ExecWithin w (.loop (.lt idx stop) body) x y (remaining 0 + 2) ∧
      R y ∧ y.regs idx = n ∧ y.regs dest = out + ((List.range n).flatMap record).length ∧
      Block.HoldsList out ((List.range n).flatMap record) y.mem ∧
      ∀ a, a < out ∨ out + ((List.range n).flatMap record).length ≤ a → y.mem a = x.mem a := by
  let written (j : ℕ) := (List.range j).flatMap record
  let I (y : Data r) :=
    let j := y.regs idx
    j ≤ n ∧ R y ∧ y.regs dest = out + (written j).length ∧ Block.HoldsList out (written j) y.mem ∧
      ∀ a, a < out ∨ out + (written j).length ≤ a → y.mem a = x.mem a
  let Φ (y : Data r) := remaining (y.regs idx)
  have hp (j : ℕ) : written (j + 1) = written j ++ record j := by
    simp only [written, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have hI : I x := by
    change x.regs idx ≤ n ∧ R x ∧ x.regs dest = out + (written (x.regs idx)).length ∧
      Block.HoldsList out (written (x.regs idx)) x.mem ∧ _
    rw [hi]
    exact ⟨Nat.zero_le _, hr, by simpa [written] using hd, Block.holdsList_nil out x.mem, fun _ _ => rfl⟩
  have hbody (y : Data r) (hy : I y) (ht : (Cond.lt idx stop).Holds y) :
      ∃ z t, ExecWithin w body y z t ∧ I z ∧ t + 2 + Φ z ≤ Φ y := by
    obtain ⟨_, hyR, hyout, hyhold, hyframe⟩ := hy
    have hj : y.regs idx < n := by rwa [Cond.holds_lt, hstop y hyR] at ht
    obtain ⟨z, hrun, hz, hzidx, hzd, hwrite, hframe⟩ := hstep y hyR hj hyout
    have hold : Block.HoldsList out (written (y.regs idx)) z.mem := by
      apply hyhold.frame
      intro a _ ha
      exact hframe a (.inl (by rwa [hyout]))
    have hzI : I z := by
      change z.regs idx ≤ n ∧ R z ∧ z.regs dest = out + (written (z.regs idx)).length ∧
        Block.HoldsList out (written (z.regs idx)) z.mem ∧ _
      rw [hzidx, hp]
      refine ⟨hj, hz, ?_, ?_, ?_⟩
      · rw [hzd, hyout, List.length_append, Nat.add_assoc]
      · rw [hyout] at hwrite
        exact hold.append hwrite
      · intro a ha
        rw [List.length_append] at ha
        rw [hframe a (by rw [hyout]; omega)]
        exact hyframe a (by omega)
    exact ⟨z, cost (y.regs idx), hrun, hzI, by
      simpa only [Φ, hzidx] using hcost (y.regs idx) hj⟩
  obtain ⟨y, hy, ⟨hyn, hyR, hyd, hyhold, hyf⟩, hlast⟩ :=
    ExecWithin.loop_potential (cond := .lt idx stop) (body := body) I Φ hbody hI
  have hge : n ≤ y.regs idx := by
    rw [Cond.holds_lt, hstop y hyR, not_lt] at hlast
    exact hlast
  have he := hyn.antisymm hge
  rw [he] at hyd hyhold hyf
  exact ⟨y, by simpa only [Φ, hi] using hy, hyR, he, hyd, hyhold, hyf⟩

end Rubik.RAMDescriptorWriter
