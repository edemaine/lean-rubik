module

public import Rubik.Slotnet61GridIncidenceRead
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Skip padding, empty blocks, and dense stages while scanning grid jobs. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridIncidenceScan

open Cslib.WordRAM GeometryEnumeration GridIncidenceFields

def emitBlock : Code .standard 24 :=
  (Code.seq IncidenceVisit.setup IncidenceVisit.code).rename bank

def skip : Code .standard 24 := ram[dest ← dest]

def emit : Code .standard 24 := .branch (.eq height zero) skip
  (.branch (.eq stage zero) emitBlock
    (.branch (.eq stage one) emitBlock
      (.branch (.eq stage thirtyone) emitBlock skip)))

def words {m : ℕ} (d W : ℕ) (j : Fin m) (job : GridJobs.Job m) : List ℕ :=
  ((selectorBlock job).toList).flatMap (IncidenceVisit.words d W j)

def columns {m : ℕ} (d W : ℕ) (j : Fin m) (job : GridJobs.Job m) : ℕ :=
  (((selectorBlock job).toList).flatMap (Block.columnsAt d W j)).length

def Kept (i : Fin 24) : Prop := i = active ∨ i = depth ∨ i = width ∨ 16 ≤ i.val

structure Result (x y : Data 24) (ws : List ℕ) : Prop where
  destVal : y.regs dest = x.regs dest + ws.length
  data : Block.HoldsList (x.regs dest) ws y.mem
  memory : ∀ a, a < x.regs dest ∨ x.regs dest + ws.length ≤ a → y.mem a = x.mem a
  regs : ∀ i, Kept i → y.regs i = x.regs i

private theorem skip_exec {w : ℕ} (x : Data 24) :
    ExecWithin w skip x x 1 := by
  have h : x.set dest (x.regs dest) = x := by cases x; simp [Data.set]
  simpa only [skip, h] using (ExecWithin.copy (w := w) (B := .standard) (x := x) (d := dest) (s := dest))

private theorem skipped (x : Data 24) : Result x x [] :=
  ⟨(Nat.add_zero _).symm, Block.holdsList_nil (x.regs dest) x.mem, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem emitBlock_exec {w m d W : ℕ} (x : Data 24) (j : Fin m) (b : Block m)
    (h : IncidenceVisit.Inputs (x.comap bank) d W j b) (hd : d ≤ m) (hw : 0 < W)
    (hfit : Fits w (m + W)) (hk : b.strip ≤ m / W)
    (hf : Fits w (x.regs dest + (IncidenceVisit.words d W j b).length)) :
    ∃ y, ExecWithin w emitBlock x y (30 + 15 * (b.columnsAt d W j).length) ∧
      Result x y (IncidenceVisit.words d W j b) := by
  let p := x.comap bank
  have hm : Fits w m := hfit.of_le (Nat.le_add_right ..)
  have hcap : Fits w ((b.strip + 1) * W) := hfit.of_le (by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right ((Nat.mul_le_mul_right W hk).trans (Nat.div_mul_le_self ..)) _)
  obtain ⟨t, ht, hregs, hdest, hmem, hW⟩ := IncidenceVisit.setup_exec p j b h hd hm hcap
  obtain ⟨z, hz, hzd, hzm, hzf, hzr⟩ := IncidenceVisit.exec t j b hd hw hregs hm (by
    rw [hdest]; exact hf)
  rw [hdest, hmem] at hzf
  rw [hdest] at hzd hzm
  obtain ⟨y, hy, ⟨hyout, hym, hyf, hyr⟩, hframe⟩ := ExecWithin.rename_post (Fin.castAdd_injective 16 8)
    (Q := fun z => z.regs IncidenceVisit.dest = p.regs IncidenceVisit.dest +
        (IncidenceVisit.words d W j b).length ∧
      Block.HoldsList (p.regs IncidenceVisit.dest) (IncidenceVisit.words d W j b) z.mem ∧
      (∀ a, a < p.regs IncidenceVisit.dest ∨ p.regs IncidenceVisit.dest +
        (IncidenceVisit.words d W j b).length ≤ a → z.mem a = p.mem a) ∧
      (z.regs IncidenceVisit.active = p.regs IncidenceVisit.active ∧
        z.regs IncidenceVisit.depth = p.regs IncidenceVisit.depth ∧ z.regs IncidenceVisit.width = p.regs IncidenceVisit.width))
    ⟨z, ht.seq hz, hzd, hzm, hzf, (hzr _ (by decide) (by decide)).trans (hregs.activeCount.trans h.activeCount.symm),
      (hzr _ (by decide) (by decide)).trans (hregs.depthVal.trans h.depthVal.symm),
      (hzr _ (by decide) (by decide)).trans (hW.trans h.stripWidth.symm)⟩
  refine ⟨y, hy.mono (by omega), ⟨hyout, hym, hyf, ?_⟩⟩
  intro i hi
  rcases hi with rfl | rfl | rfl | hi
  · exact hyr.1
  · exact hyr.2.1
  · exact hyr.2.2
  · exact hframe i (fun k he => by
      have hk' := k.isLt
      have he' := congrArg Fin.val he
      change k.val = i.val at he'
      omega)

private theorem dispatch {w T s h : ℕ} (x : Data 24) (P : Data 24 → Prop)
    (hs : x.regs stage = s) (hh : x.regs height = h)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (ht : x.regs thirtyone = 31)
    (hn : (h = 0 ∨ ¬ (s = 0 ∨ s = 1 ∨ s = 31)) → P x)
    (hy : 0 < h → (s = 0 ∨ s = 1 ∨ s = 31) →
      ∃ y, ExecWithin w emitBlock x y T ∧ P y) :
    ∃ y, ExecWithin w emit x y (T + 9) ∧ P y := by
  have h₀ : (Cond.eq height zero).Holds x ↔ h = 0 := by simp [Cond.holds_eq, hh, hz]
  have h₁ : (Cond.eq stage zero).Holds x ↔ s = 0 := by simp [Cond.holds_eq, hs, hz]
  have h₂ : (Cond.eq stage one).Holds x ↔ s = 1 := by simp [Cond.holds_eq, hs, ho]
  have h₃ : (Cond.eq stage thirtyone).Holds x ↔ s = 31 := by simp [Cond.holds_eq, hs, ht]
  by_cases he : h = 0
  · exact ⟨x, (ExecWithin.branch_pos (h₀.mpr he) (skip_exec x)).mono (by omega), hn (.inl he)⟩
  · have hp := Nat.pos_of_ne_zero he
    by_cases h1 : s = 0
    · obtain ⟨y, hy', hP⟩ := hy hp (.inl h1)
      exact ⟨y, (ExecWithin.branch_neg (mt h₀.mp he)
        (ExecWithin.branch_pos (h₁.mpr h1) hy')).mono (by omega), hP⟩
    · by_cases h2 : s = 1
      · obtain ⟨y, hy', hP⟩ := hy hp (.inr (.inl h2))
        exact ⟨y, (ExecWithin.branch_neg (mt h₀.mp he) (ExecWithin.branch_neg (mt h₁.mp h1)
          (ExecWithin.branch_pos (h₂.mpr h2) hy'))).mono (by omega), hP⟩
      · by_cases h3 : s = 31
        · obtain ⟨y, hy', hP⟩ := hy hp (.inr (.inr h3))
          exact ⟨y, (ExecWithin.branch_neg (mt h₀.mp he) (ExecWithin.branch_neg (mt h₁.mp h1)
            (ExecWithin.branch_neg (mt h₂.mp h2) (ExecWithin.branch_pos (h₃.mpr h3) hy')))).mono (by omega), hP⟩
        · exact ⟨x, (ExecWithin.branch_neg (mt h₀.mp he) (ExecWithin.branch_neg (mt h₁.mp h1)
            (ExecWithin.branch_neg (mt h₂.mp h2) (ExecWithin.branch_neg (mt h₃.mp h3) (skip_exec x))))).mono
              (by omega), hn (.inr (by tauto))⟩

/-- Expand a loaded grid header using its own row and strip fields. -/
theorem emit_exec {w p : ℕ} (l : GridStep.Layout) (j : Fin l.side) (job : GridJobs.Job l.side)
    (x : Data 24) (hd : l.active ≤ l.side) (hW : 0 < l.superWidth)
    (hk : job.strip ≤ l.side / l.superWidth) (hfit : Fits w (l.side + l.superWidth))
    (hdata : Block.HoldsList p ((GridHeaders.fields l job).map Prod.snd) x.mem)
    (ha : x.regs active = l.active) (hj : x.regs depth = j.val) (hw : x.regs width = l.superWidth)
    (ho : x.regs one = 1) (hz : x.regs zero = 0) (ht : x.regs thirtyone = 31)
    (hh : x.regs height = x.mem (p + heightOffset))
    (hs : x.regs stage = x.mem (p + stageOffset))
    (hfirst : x.regs first = x.mem (p + firstOffset))
    (hstrip : x.regs strip = x.mem (p + stripOffset))
    (hf : Fits w (x.regs dest + (words l.active l.superWidth j job).length)) :
    ∃ y, ExecWithin w emit x y (39 + 15 * columns l.active l.superWidth j job) ∧
      Result x y (words l.active l.superWidth j job) := by
  rcases job with ⟨k, i, task⟩
  cases task with
  | pad =>
    have hv := hh.trans (pad_height hdata)
    obtain ⟨y, hy, hr⟩ := dispatch (T := 30) x (fun y => Result x y []) rfl hv hz ho ht
      (fun _ => skipped x) (fun h _ => (Nat.not_lt_zero _ h).elim)
    exact ⟨y, hy, hr⟩
  | block b frame =>
    obtain ⟨hv, hsv, hfv, hkv⟩ := block_words hdata
    let blk : Block l.side := ⟨k, i, b⟩
    let job : GridJobs.Job l.side := ⟨k, i, .block b frame⟩
    let d := l.active
    let W := l.superWidth
    have isSparse : i ∈ sparseStages ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = 31 := by
      rw [mem_sparseStages]
      simp only [Fin.ext_iff]
      rfl
    have hsel (hp : i ∈ sparseStages ∧ 0 < b.height) : selectorBlock job = some blk :=
      ite_eq_left hp
    have he (hp : i ∈ sparseStages ∧ 0 < b.height) :
        words d W j job = IncidenceVisit.words d W j blk ∧
          columns d W j job = (blk.columnsAt d W j).length := by
      simp only [words, columns, hsel hp, Option.toList_some, List.flatMap_singleton, and_self]
    obtain ⟨y, hy, hr⟩ := dispatch (T := 30 + 15 * columns d W j job) x
      (fun y => Result x y (words d W j job)) (hs.trans hsv) (hh.trans hv) hz ho ht (by
        intro h
        have hn : ¬ (i ∈ sparseStages ∧ 0 < b.height) := by
          rw [isSparse]
          omega
        have hn' : selectorBlock job = none := ite_eq_right hn
        simpa only [words, hn', Option.toList_none, List.flatMap_nil] using skipped x) (by
        intro h h'
        have hp := he ⟨isSparse.mpr h', h⟩
        rw [hp.1] at hf ⊢
        rw [hp.2]
        apply emitBlock_exec x j blk
        · exact ⟨ho, hs.trans hsv, hfirst.trans hfv, hh.trans hv, hj, ha, hstrip.trans hkv, hw⟩
        · exact hd
        · exact hW
        · exact hfit
        · exact hk
        · exact hf)
    refine ⟨y, ?_, hr⟩
    change ExecWithin w emit x y (39 + 15 * columns d W j job)
    exact hy.mono (by omega)

end Rubik.Cube.Slotnet61.GridIncidenceScan
