module

public import Rubik.FlatFourChoiceRowChoiceRAM
public import Rubik.FlatTernaryCommitScanRAM
import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! One preparation step: clear the twelve score slots, select the first
minimum, update the counters, and store the chosen preparation. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RowStepRAM

open Cslib.WordRAM

def chooseBank (i : Fin 35) : Fin 64 := Fin.castLE (by decide) i
def commitBank (i : Fin 24) : Fin 64 := Fin.castLE (by decide) (Fin.natAdd 35 i)

private theorem chooseBank_injective : Function.Injective chooseBank := Fin.castLE_injective (by decide)
private theorem commitBank_injective : Function.Injective commitBank := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

abbrev clearStart : Fin 64 := 59
abbrev clearEnd : Fin 64 := 60
abbrev zero : Fin 64 := 61
abbrev one : Fin 64 := 62
abbrev dest : Fin 64 := 63
abbrev chosen := chooseBank (RowChoiceRAM.minBank Rubik.Flat.Ternary.MinimumRAM.rank)
abbrev commitRank := commitBank Rubik.Flat.Ternary.CommitScanRAM.choice

def clearScores : Code .standard 64 := zeroFill clearStart clearEnd zero one

def code : Code .standard 64 :=
  .seq (.seq clearScores (RowChoiceRAM.code.rename chooseBank))
    (.seq (.op (.copy commitRank chosen))
      (.seq (Rubik.Flat.Ternary.CommitScanRAM.code.rename commitBank) (.op (.store dest commitRank))))

structure Layout where
  row : RowChoiceRAM.Layout
  counts : ℕ
  flagBase : ℕ
  commitHeader : ℕ
  output : ℕ

def commitLayout (l : Layout) : Rubik.Flat.Ternary.CommitScanRAM.Layout :=
  ⟨l.row.columns, l.row.source, l.counts, l.row.scratch, l.flagBase⟩

structure Registers (l : Layout) (x : Data 64) : Prop where
  clearFrom : x.regs clearStart = l.row.scores
  clearTo : x.regs clearEnd = l.row.scores + 12
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  output_eq : x.regs dest = l.output
  choiceFrom : ((x.comap chooseBank).comap RowChoiceRAM.scanBank).regs
    Rubik.Flat.Ternary.CandidateScanRAM.cursor = l.row.descriptors
  choiceTo : ((x.comap chooseBank).comap RowChoiceRAM.scanBank).regs
    Rubik.Flat.Ternary.CandidateScanRAM.stop = l.row.descriptors + 540
  choiceOne : ((x.comap chooseBank).comap RowChoiceRAM.scanBank).regs Rubik.Flat.Ternary.CandidateScanRAM.one = 1
  min : Rubik.Flat.Ternary.MinimumRAM.Registers ((x.comap chooseBank).comap RowChoiceRAM.minBank) 12 l.row.scores
  commitFrom : (x.comap commitBank).regs Rubik.Flat.Ternary.CommitScanRAM.cursor = l.commitHeader
  commitTo : (x.comap commitBank).regs Rubik.Flat.Ternary.CommitScanRAM.stop = l.commitHeader + 33
  commitOne : (x.comap commitBank).regs Rubik.Flat.Ternary.CommitScanRAM.unit = 1

structure Valid (l : Layout) (W bound u t : ℕ) (mem : ℕ → ℕ) : Prop where
  output : l.output < l.counts
  source : l.row.source + l.row.columns ≤ l.counts
  flagSpace : l.flagBase + 576 ≤ l.counts
  flagAddress : ∀ a : Fin 12, ∀ k : Fin 3, l.row.flagTable a k =
    Rubik.Flat.Ternary.CommitScanRAM.flagAddress (commitLayout l) a k 0
  countAddress : ∀ k : Fin 3, l.row.counters k = l.counts + k.val * l.row.columns
  counts : l.counts + 3 * l.row.columns ≤ l.row.scratch
  desc : l.row.descriptors + 540 ≤ l.row.scratch
  header : l.commitHeader + 33 ≤ l.counts
  separation : l.row.scratch + l.row.columns ≤ l.row.scores
  space : Fits W (l.row.scores + 12)
  score : Fits W (4 * (l.row.columns * 12 ^ t))
  counter : Fits W (bound + 1)
  stride : Fits W 48
  trials : Block.HoldsList l.row.descriptors (RowChoiceRAM.trialWords l.row u t) mem
  commits : ∀ k : Fin 3, Block.HoldsList (l.commitHeader + k.val * 11)
    ((Rubik.Flat.Ternary.CommitScanRAM.fields (commitLayout l) k).map Prod.snd) mem
  ready : ∀ j : Fin 36, Rubik.Flat.Ternary.CandidateScanRAM.Valid (RowChoiceRAM.trial l.row u t j) W bound
    (clear mem l.row.scores 12)

private theorem clear_exec {W : ℕ} (l : Layout) (x : Data 64) (hr : Registers l x)
    (hfit : Fits W (l.row.scores + 12)) :
    ∃ y, ExecWithin W clearScores x y 50 ∧ y.mem = clear x.mem l.row.scores 12 ∧
      ∀ i, i ≠ clearStart → y.regs i = x.regs i := by
  have h := zeroFill_exec (cur := clearStart) (stop := clearEnd) (zero := zero) (one := one)
    (x := x) (by decide) (by decide) (by decide) hr.zero_eq hr.one_eq
    (by rw [hr.clearFrom, hr.clearTo]; omega) (hr.clearTo ▸ hfit)
  rw [hr.clearFrom, hr.clearTo, Nat.add_sub_cancel_left] at h
  exact ⟨_, h.within, rfl, fun i hi => Function.update_of_ne hi _ _⟩

private theorem involves_choice (i : Fin 35) : chooseBank i ≠ clearStart := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 59 at hv
  omega

private theorem involves_commit (i : Fin 24) (j : Fin 35) : chooseBank j ≠ commitBank i := by
  intro h
  have hv := congrArg Fin.val h
  change j.val = 35 + i.val at hv
  omega

private theorem beforeScratch {W bound u t : ℕ} {l : Layout} {mem : ℕ → ℕ}
    (h : Valid l W bound u t mem) :
    ∀ a < l.row.scratch, clear mem l.row.scores 12 a = mem a := by
  intro a ha
  apply clear_of_not_owns
  have := h.separation
  change ¬(l.row.scores ≤ a ∧ a < l.row.scores + 12)
  omega

private theorem choose_exec {W bound u t : ℕ} (l : Layout) (x : Data 64)
    (hr : Registers l x) (h : Valid l W bound u t x.mem) :
    ∃ y, ExecWithin W (.seq clearScores (RowChoiceRAM.code.rename chooseBank)) x y
      (36 * (23 * l.row.columns + 40) + 165) ∧
      (∀ a < l.row.scratch, y.mem a = x.mem a) ∧
      (∀ r, r.val ≥ 35 → r ≠ clearStart → y.regs r = x.regs r) ∧
      ∃ a : Fin 12, y.regs chosen = a.val ∧
        ∀ b : Fin 12, RowChoiceRAM.scoreAt l.row u t x.mem 36 a ≤
          RowChoiceRAM.scoreAt l.row u t x.mem 36 b ∧
          (RowChoiceRAM.scoreAt l.row u t x.mem 36 a =
            RowChoiceRAM.scoreAt l.row u t x.mem 36 b → a.val ≤ b.val) := by
  obtain ⟨a, ha, ham, haReg⟩ := clear_exec l x hr h.space
  have hreg : (a.comap chooseBank).regs = (x.comap chooseBank).regs :=
    funext fun i => haReg _ (involves_choice i)
  have hmem (p : ℕ) (hp : p < l.row.scratch) : a.mem p = x.mem p :=
    (congrFun ham p).trans (beforeScratch h p hp)
  have hfields : Block.HoldsList l.row.descriptors (RowChoiceRAM.trialWords l.row u t) a.mem := by
    apply h.trials.frame
    intro p _ hp
    have hlen : (RowChoiceRAM.trialWords l.row u t).length = 540 := by
      rw [RowChoiceRAM.trialWords, RAMDescriptorWriter.records_length (s := 15) _ _ (fun _ => rfl)]
      simp
    rw [hlen] at hp
    exact hmem p (hp.trans_le h.desc)
  have hmin : Rubik.Flat.Ternary.MinimumRAM.Registers ((a.comap chooseBank).comap RowChoiceRAM.minBank) 12 l.row.scores :=
    ⟨(congrFun hreg _).trans hr.min.limit_eq, (congrFun hreg _).trans hr.min.source_eq,
      (congrFun hreg _).trans hr.min.one_eq⟩
  have hz (i : Fin 12) : a.mem (l.row.scores + i.val) = 0 := by
    rw [ham]
    exact clear_of_owns ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩
  obtain ⟨y, hy, ⟨hyMem, k, hk, hmin⟩, hyReg⟩ := ExecWithin.rename_post chooseBank_injective
    (RowChoiceRAM.exec l.row (a.comap chooseBank)
      ((congrFun hreg _).trans hr.choiceFrom) ((congrFun hreg _).trans hr.choiceTo)
      ((congrFun hreg _).trans hr.choiceOne) hmin h.space h.score h.desc h.separation hfields hz
      (fun j => ham.symm ▸ h.ready j))
  have hscore (b : Fin 12) : RowChoiceRAM.scoreAt l.row u t a.mem 36 b =
      RowChoiceRAM.scoreAt l.row u t x.mem 36 b := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fin.isLt, ite_eq_left]
    unfold CandidateRAM.total
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have hj' : j < l.row.columns := List.mem_range.mp hj
    have ht := h.ready (finProdFinEquiv (b, k))
    have hsrc : l.row.source + l.row.columns ≤ l.row.scratch := by have := h.source; have := h.counts; omega
    have hflags : l.row.flagTable b k + 16 ≤ l.row.scratch := by
      simpa only [RowChoiceRAM.trial, Equiv.symm_apply_apply] using ht.flags_disjoint
    have hcount : l.row.counters k + l.row.columns ≤ l.row.scratch := by
      simpa only [RowChoiceRAM.trial, Equiv.symm_apply_apply] using ht.counters_disjoint
    have hraw := ht.colors j hj'
    change clear x.mem l.row.scores 12 (l.row.source + j) < 16 at hraw
    rw [beforeScratch h _ (by omega)] at hraw
    simp only [CandidateRAM.contribution, RowChoiceRAM.trial, Equiv.symm_apply_apply]
    rw [hmem (l.row.source + j) (by omega), hmem (l.row.counters k + j) (by omega),
      hmem (l.row.flagTable b k + x.mem (l.row.source + j)) (by omega)]
  refine ⟨y, (ha.seq hy).mono (by omega), fun p hp => (hyMem p hp).trans (hmem p hp),
    ?_, k, hk, ?_⟩
  · intro r hlarge hne
    exact (hyReg r (fun j he => by
      have hv := congrArg Fin.val he
      change j.val = r.val at hv
      omega)).trans (haReg _ hne)
  · intro b
    simpa only [Data.comap_mem, hscore] using hmin b

/-- Run a preparation step with memory below scratch framed apart from
the three counter arrays and this row's preparation word. -/
theorem exec {W bound u t : ℕ} (l : Layout) (x : Data 64) (hr : Registers l x)
    (h : Valid l W bound u t x.mem) :
    ∃ y, ExecWithin W code x y (882 * l.row.columns + 1705) ∧
      (∀ p < l.row.scratch, p ≠ l.output →
        ¬(l.counts ≤ p ∧ p < l.counts + 3 * l.row.columns) → y.mem p = x.mem p) ∧
      ∃ a : Fin 12, y.mem l.output = a.val ∧
        (∀ k : Fin 3, ∀ j < l.row.columns, y.mem (l.counts + k.val * l.row.columns + j) =
          x.mem (l.counts + k.val * l.row.columns + j) +
            x.mem (l.row.flagTable a k + x.mem (l.row.source + j))) ∧
        ∀ b : Fin 12, RowChoiceRAM.scoreAt l.row u t x.mem 36 a ≤
          RowChoiceRAM.scoreAt l.row u t x.mem 36 b ∧
          (RowChoiceRAM.scoreAt l.row u t x.mem 36 a =
            RowChoiceRAM.scoreAt l.row u t x.mem 36 b → a.val ≤ b.val) := by
  obtain ⟨y, hy, hmem, hreg, a, hyRank, hmin⟩ := choose_exec l x hr h
  let z := y.set commitRank a.val
  have hz : ExecWithin (B := .standard) W (.op (.copy commitRank chosen)) y z 1 := by
    simpa only [z, hyRank] using
      (ExecWithin.copy (B := .standard) (w := W) (x := y) (d := commitRank) (s := chosen))
  have hzReg (r : Fin 24) (hne : r ≠ Rubik.Flat.Ternary.CommitScanRAM.choice) :
      (z.comap commitBank).regs r = (x.comap commitBank).regs r :=
    (Data.set_regs_of_ne (fun he => hne (commitBank_injective he)) _).trans
      (hreg _ (by have := r.isLt; change 35 + r.val ≥ 35; omega)
        (by intro he; have hv := congrArg Fin.val he; change 35 + r.val = 59 at hv; omega))
  have hbefore := h.source
  have hcs := h.counts
  have hflags := h.flagSpace
  have hf (k : Fin 3) : l.row.flagTable a k + 16 ≤ l.row.scratch := by
    have ht := (h.ready (finProdFinEquiv (a, k))).flags_disjoint
    simpa only [RowChoiceRAM.trial, Equiv.symm_apply_apply] using ht
  have hcolour (j : ℕ) (hj : j < l.row.columns) : z.mem (l.row.source + j) < 16 := by
    have hv := (h.ready (finProdFinEquiv (a, (0 : Fin 3)))).colors j hj
    change clear x.mem l.row.scores 12 (l.row.source + j) < 16 at hv
    rw [beforeScratch h _ (by omega)] at hv
    exact (hmem (l.row.source + j) (by omega)).symm ▸ hv
  have hfv (k : Fin 3) (q : ℕ) (hq : q < 16) :
      z.mem (Rubik.Flat.Ternary.CommitScanRAM.flagAddress (commitLayout l) a k q) ≤ 1 := by
    have hv := (h.ready (finProdFinEquiv (a, k))).flags q hq
    simp only [RowChoiceRAM.trial, Equiv.symm_apply_apply] at hv
    rw [beforeScratch h _ (by have := hf k; omega)] at hv
    change y.mem (Rubik.Flat.Ternary.CommitScanRAM.flagAddress (commitLayout l) a k q) ≤ 1
    rw [show Rubik.Flat.Ternary.CommitScanRAM.flagAddress (commitLayout l) a k q = l.row.flagTable a k + q by
      rw [h.flagAddress]; simp only [Rubik.Flat.Ternary.CommitScanRAM.flagAddress, Nat.add_zero],
      hmem (l.row.flagTable a k + q) (by have := hf k; omega)]
    exact hv
  have hval : Rubik.Flat.Ternary.CommitScanRAM.Valid W bound (commitLayout l) a z.mem :=
    ⟨h.source, h.flagSpace, h.counts, h.space.of_le (by change l.row.scratch + l.row.columns ≤ l.row.scores + 12; have := h.separation; omega),
      h.counter, h.stride, hcolour, hfv⟩
  have hcount (k : Fin 3) (j : ℕ) (hj : j < l.row.columns) :
      z.mem (l.counts + k.val * l.row.columns + j) ≤ bound := by
    have hk := Nat.mul_le_mul_right l.row.columns (show k.val + 1 ≤ 3 from k.isLt)
    rw [Nat.add_mul, Nat.one_mul] at hk
    have ht := (h.ready (finProdFinEquiv (a, k))).counters j hj
    simp only [RowChoiceRAM.trial, Equiv.symm_apply_apply] at ht
    rw [h.countAddress, beforeScratch h _ (by omega)] at ht
    exact (hmem (l.counts + k.val * l.row.columns + j) (by omega)).symm ▸ ht
  have hheader (k : Fin 3) : Block.HoldsList (l.commitHeader + k.val * 11)
      ((Rubik.Flat.Ternary.CommitScanRAM.fields (commitLayout l) k).map Prod.snd) z.mem := by
    apply (h.commits k).frame
    intro p _ hp
    have hh := h.header
    have hk := k.isLt
    change p < l.commitHeader + k.val * 11 + 11 at hp
    exact hmem p (by omega)
  obtain ⟨b, hb, ⟨hbRank, hcounts, hbMem⟩, hbReg⟩ := ExecWithin.rename_post commitBank_injective
    (Rubik.Flat.Ternary.CommitScanRAM.exec (commitLayout l) a (z.comap commitBank) hval h.header hcount hheader
      ((hzReg _ (by decide)).trans hr.commitFrom) ((hzReg _ (by decide)).trans hr.commitTo)
      ((hzReg _ (by decide)).trans hr.commitOne)
      (show z.regs commitRank = a.val from Data.set_regs_self y commitRank a.val))
  have hdest : b.regs dest = l.output :=
    (hbReg _ (fun i he => by have hv := congrArg Fin.val he; change 35 + i.val = 63 at hv; omega)).trans
      ((Data.set_regs_of_ne (by decide : dest ≠ commitRank) _).trans
        ((hreg _ (by decide) (by decide)).trans hr.output_eq))
  let c := b.write l.output a.val
  have hc : ExecWithin (B := .standard) W (.op (.store dest commitRank)) b c 1 := by
    have hs : Exec (B := .standard) W (.op (.store dest commitRank)) b (b.write (b.regs dest) (b.regs commitRank)) 1 := Exec.store
    rw [hdest, show b.regs commitRank = a.val from hbRank] at hs
    exact hs.within
  refine ⟨c, ?_, ?_, a, Data.write_mem_self .., ?_, hmin⟩
  · exact (hy.seq (hz.seq (hb.seq hc))).mono (by dsimp only [commitLayout]; omega)
  · intro p hp hne hnot
    rw [show c.mem p = b.mem p from Data.write_mem_of_ne hne _]
    exact (hbMem p hnot (by change ¬(l.row.scratch ≤ p ∧ p < _); omega)).trans (hmem p hp)
  · intro k j hj
    have hkj := Nat.mul_le_mul_right l.row.columns (show k.val + 1 ≤ 3 from k.isLt)
    rw [Nat.add_mul, Nat.one_mul] at hkj
    have ho := h.output
    rw [show c.mem (l.counts + k.val * l.row.columns + j) = _ from Data.write_mem_of_ne (by omega) _]
    have hv := hcounts k j hj
    change b.mem (l.counts + k.val * l.row.columns + j) =
      y.mem (l.counts + k.val * l.row.columns + j) +
        y.mem (Rubik.Flat.Ternary.CommitScanRAM.flagAddress (commitLayout l) a k (y.mem (l.row.source + j))) at hv
    have hsmall : x.mem (l.row.source + j) < 16 := (hmem (l.row.source + j) (by omega)) ▸ hcolour j hj
    rw [hv, hmem (l.counts + k.val * l.row.columns + j) (by omega),
      hmem (l.row.source + j) (by omega),
      show Rubik.Flat.Ternary.CommitScanRAM.flagAddress (commitLayout l) a k (x.mem (l.row.source + j)) =
        l.row.flagTable a k + x.mem (l.row.source + j) by
          rw [h.flagAddress]; simp only [Rubik.Flat.Ternary.CommitScanRAM.flagAddress, Nat.add_zero],
      hmem (l.row.flagTable a k + x.mem (l.row.source + j)) (by have := hf k; omega)]

/-- The RAM updates implement the same minimizer and counter transition
as the deterministic move proof. -/
theorem exec_correct {W bound u t m : ℕ} (l : Layout) (x : Data 64) (hr : Registers l x)
    (h : Valid l W bound u t x.mem) (q : Board (Fin m) (Fin m)) (i : Fin m)
    (counts : Fin m × Fin 3 → ℕ) (hc : l.row.columns = m)
    (hraw : ∀ j : Fin m, x.mem (l.row.source + j.val) = RowFlagsRAM.encodeOrbit (q i j))
    (hread : ∀ j : Fin m, ∀ k, x.mem (l.row.counters k + j.val) = counts (j, k))
    (hflag : ∀ b k word, word < 16 → x.mem (l.row.flagTable b k + word) =
      RowFlagsRAM.flag (Conjugated.parity (i.val / wide u)) (Conjugated.parity (i.val / dense u))
        b k word) :
    let a := Rubik.Flat.Ternary.TailChoice.best (RowSelection.yes ·.2) (cap ·.2 u) t counts (RowSelection.test q u i)
    ∃ y, ExecWithin W code x y (882 * m + 1705) ∧ y.mem l.output = a.val ∧
      (∀ j : Fin m, ∀ k, y.mem (l.row.counters k + j.val) =
        Rubik.Flat.Ternary.TailChoice.advance (RowSelection.test q u i) counts a (j, k)) ∧
      ∀ p < l.row.scratch, p ≠ l.output →
        ¬(l.counts ≤ p ∧ p < l.counts + 3 * m) → y.mem p = x.mem p := by
  obtain ⟨y, hy, hframe, a, ha, hnew, hmin⟩ := exec l x hr h
  have hb := RowChoiceRAM.best_eq l.row u t x.mem q i a counts hc hraw hread hflag hmin
  rw [hc] at hy hframe
  refine ⟨y, hy, by rw [hb]; exact ha, ?_, hframe⟩
  intro j k
  have hh : j.val < l.row.columns := hc.symm ▸ j.isLt
  have hslot := h.countAddress k
  have he := hnew k j.val hh
  rw [← hslot, hread j k, hraw j, hflag a k _ (RowFlagsRAM.encodeOrbit_lt _),
    RowFlagsRAM.flag_encode] at he
  rw [hb, he]
  cases ht : RowSelection.test q u i a (j, k) <;> simp [Rubik.Flat.Ternary.TailChoice.advance, ht]

end Rubik.Flat.FourChoice.RowStepRAM
