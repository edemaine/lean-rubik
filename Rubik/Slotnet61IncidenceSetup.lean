module

public import Rubik.Slotnet61IncidenceVisit
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Calculate the two ends of a block's strip and the current depth's strip. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IncidenceVisit

open Cslib.WordRAM GeometryEnumeration

def clamp (r : Fin 16) : Code .standard 16 :=
  .branch (.lt active r) (ram[r ← active]) (ram[r ← r])

private theorem clamp_exec {w d val : ℕ} (x : Data 16) (r : Fin 16)
    (hd : x.regs active = d) (hv : x.regs r = val) :
    ExecWithin w (clamp r) x (x.set r (min d val)) 3 := by
  have ht : (Cond.lt active r).Holds x ↔ d < val := by simp [Cond.holds_lt, hd, hv]
  by_cases h : d < val
  · rw [min_eq_left h.le, ← hd]
    exact (ExecWithin.branch_pos (ht.mpr h) ExecWithin.copy).mono (by decide)
  · rw [min_eq_right (Nat.le_of_not_gt h), ← hv]
    exact ExecWithin.branch_neg (mt ht.mp h) ExecWithin.copy

def endpoints : Code .standard 16 := ram[before ← strip * width; skipped ← before + width]

def subtract : Code .standard 16 := ram[
  skipped ← skipped - before;
  limit ← active - skipped;
  index ← #0;
  depthStrip ← depth / width ]

def setup : Code .standard 16 := .seq endpoints (.seq (clamp before) (.seq (clamp skipped) subtract))

structure Inputs (x : Data 16) {m : ℕ} (d W : ℕ) (j : Fin m) (b : Block m) : Prop where
  increment : x.regs one = 1
  stageID : x.regs stage = b.stage.val
  rowStart : x.regs first = b.interval.first
  rowCount : x.regs height = b.interval.height
  depthVal : x.regs depth = j.val
  activeCount : x.regs active = d
  stripVal : x.regs strip = b.strip
  stripWidth : x.regs width = W

private theorem endpoints_exec {w W k : ℕ} (x : Data 16) (hk : x.regs strip = k)
    (hW : x.regs width = W) (hf : Fits w ((k + 1) * W)) :
    ExecWithin w endpoints x ((x.set before (k * W)).set skipped ((k + 1) * W)) 2 := by
  have h₁ : Fits w (k * W) := hf.of_le (Nat.mul_le_mul_right _ (Nat.le_succ _))
  unfold endpoints
  rw [Nat.succ_mul] at hf ⊢
  ram_eval [hk, hW, h₁, hf]

private theorem subtract_exec {w W d k j : ℕ} (x : Data 16) (hd : x.regs active = d)
    (hj : x.regs depth = j) (hw : x.regs width = W)
    (hlo : x.regs before = stripStart d W k) (hhi : x.regs skipped = stripEnd d W k)
    (hf : Fits w d) (hf' : Fits w j) :
    let H := stripHeight d W k
    ExecWithin w subtract x
      ((((x.set skipped H).set limit (d - H)).set index 0).set depthStrip (j / W)) 4 := by
  intro H
  have hmin := stripStart_le_end d W k
  have he : stripEnd d W k ≤ d := min_le_left ..
  have hlen : H ≤ d := (Nat.sub_le ..).trans he
  have h₁ : Fits w H := hf.of_le hlen
  have h₂ := hf.of_le (Nat.sub_le d H)
  have h₃ : Fits w 0 := hf.of_le (Nat.zero_le _)
  have h₄ := hf'.of_le (Nat.div_le_self j W)
  dsimp [H, stripHeight] at h₁ h₂ ⊢
  unfold subtract
  ram_eval [hd, hj, hw, hlo, hhi, hmin, hlen, h₁, h₂, h₃, h₄]

/-- Prepare the visitor with word arithmetic. The destination and memory
are preserved, including the input grid-job stream. -/
theorem setup_exec {w m d W : ℕ} (x : Data 16) (j : Fin m) (b : Block m)
    (h : Inputs x d W j b) (hd : d ≤ m) (hf : Fits w m)
    (hspace : Fits w ((b.strip + 1) * W)) :
    ∃ y, ExecWithin w setup x y 12 ∧ Registers y d W j b ∧
      y.regs dest = x.regs dest ∧ y.mem = x.mem ∧ y.regs width = W := by
  let lo := stripStart d W b.strip
  let hi := stripEnd d W b.strip
  let H := stripHeight d W b.strip
  let a := (x.set before (b.strip * W)).set skipped ((b.strip + 1) * W)
  let p := a.set before lo
  let q := p.set skipped hi
  let y := (((q.set skipped H).set limit (d - H)).set index 0).set depthStrip (j.val / W)
  have ha : ExecWithin w endpoints x a 2 := endpoints_exec x h.stripVal h.stripWidth hspace
  have hap : ExecWithin w (clamp before) a p 3 := by
    have h₁ : a.regs active = d := by simpa +decide [a, Data.set_regs] using h.activeCount
    have h₂ : a.regs before = b.strip * W := by simp +decide [a, Data.set_regs]
    exact clamp_exec a before h₁ h₂
  have hpq : ExecWithin w (clamp skipped) p q 3 := by
    have h₁ : p.regs active = d := by simpa +decide [p, a, Data.set_regs] using h.activeCount
    have h₂ : p.regs skipped = (b.strip + 1) * W := by simp +decide [p, a, Data.set_regs]
    exact clamp_exec p skipped h₁ h₂
  have hqy : ExecWithin w subtract q y 4 := by
    apply subtract_exec q
    · simpa +decide [q, p, a, Data.set_regs] using h.activeCount
    · simpa +decide [q, p, a, Data.set_regs] using h.depthVal
    · simpa +decide [q, p, a, Data.set_regs] using h.stripWidth
    · simp +decide [q, p, a, lo, Data.set_regs]
    · exact Data.set_regs_self ..
    · exact hf.of_le hd
    · exact hf.of_le j.isLt.le
  have hreg : Registers y d W j b := by
    constructor
    · constructor
      · change y.regs limit = _
        simp +decide [y, q, p, a, H, Data.set_regs]
      · change y.regs before = _
        simp +decide [y, q, p, a, lo, Data.set_regs]
      · change y.regs skipped = _
        simp +decide [y, q, p, a, H, Data.set_regs]
      · change y.regs one = 1
        simpa +decide [y, q, p, a, Data.set_regs] using h.increment
      · change y.regs stage = _
        simpa +decide [y, q, p, a, Data.set_regs] using h.stageID
      · change y.regs first = _
        simpa +decide [y, q, p, a, Data.set_regs] using h.rowStart
      · change y.regs height = _
        simpa +decide [y, q, p, a, Data.set_regs] using h.rowCount
    · simp +decide [y, q, p, a, Data.set_regs]
    · simpa +decide [y, q, p, a, Data.set_regs] using h.depthVal
    · simpa +decide [y, q, p, a, Data.set_regs] using h.activeCount
    · simpa +decide [y, q, p, a, Data.set_regs] using h.stripVal
    · exact Data.set_regs_self ..
  exact ⟨y, ha.seq (hap.seq (hpq.seq hqy)), hreg, by simp +decide [y, q, p, a, Data.set_regs],
    rfl, by simpa +decide [y, q, p, a, Data.set_regs] using h.stripWidth⟩

end Rubik.Cube.Slotnet61.IncidenceVisit
