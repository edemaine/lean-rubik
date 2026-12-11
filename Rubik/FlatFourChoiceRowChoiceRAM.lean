module

public import Rubik.FlatFourChoiceCandidateRAM
public import Rubik.FlatTernaryCandidateScanRAM
public import Rubik.FlatTernaryMinimumRAM
import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Sum the three tail counts for each of the twelve row choices, then select
the first minimizer of the verified conditional expectation. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RowChoiceRAM

open Cslib.WordRAM Rubik.Flat.Ternary.TailChoice Rubik.Flat.Ternary.CandidateScanRAM

structure Layout where
  columns : ℕ
  source : ℕ
  descriptors : ℕ
  scratch : ℕ
  scores : ℕ
  counters : Fin 3 → ℕ
  flagTable : Fin 12 → Fin 3 → ℕ
  tailRow : Fin 3 → ℕ

def trial (l : Layout) (u t : ℕ) (i : Fin 36) : Trial :=
  let (a, k) := (finProdFinEquiv (m := 12) (n := 3)).symm i
  ⟨⟨l.columns, l.counters k, l.scratch, l.tailRow k, cap k u⟩, RowSelection.yes k, t,
    l.source, l.flagTable a k, l.scores + a.val⟩

def trialWords (l : Layout) (u t : ℕ) : List ℕ :=
  (List.finRange 36).flatMap fun i => ((fields (trial l u t i)).map Prod.snd)

def scoreAt (l : Layout) (u t : ℕ) (mem : ℕ → ℕ) (j : ℕ) (a : Fin 12) : ℕ :=
  ∑ k : Fin 3, if (finProdFinEquiv (a, k)).val < j then
    CandidateRAM.total (trial l u t (finProdFinEquiv (a, k))).layout (RowSelection.yes k) t
      l.source (l.flagTable a k) mem else 0

private theorem scoreAt_succ (l : Layout) (u t : ℕ) (mem : ℕ → ℕ) (i : Fin 36) (a : Fin 12) :
    scoreAt l u t mem (i.val + 1) a = scoreAt l u t mem i.val a +
      if (trial l u t i).scoreSlot = l.scores + a.val then
        CandidateRAM.total (trial l u t i).layout (trial l u t i).yes t l.source
          (trial l u t i).flagTable mem else 0 := by
  classical
  obtain ⟨⟨b, k⟩, rfl⟩ := (finProdFinEquiv (m := 12) (n := 3)).surjective i
  simp only [trial, Equiv.symm_apply_apply, Nat.add_left_cancel_iff]
  let value (c : Fin 3) := CandidateRAM.total (trial l u t (finProdFinEquiv (a, c))).layout
    (RowSelection.yes c) t l.source (l.flagTable a c) mem
  have hs (c : Fin 3) : (if (finProdFinEquiv (a, c)).val < (finProdFinEquiv (b, k)).val + 1 then
      value c else 0) =
      (if (finProdFinEquiv (a, c)).val < (finProdFinEquiv (b, k)).val then value c else 0) +
        (if (a, c) = (b, k) then value c else 0) := by
    by_cases h : (a, c) = (b, k)
    · simp [h]
    · have he : (finProdFinEquiv (a, c)).val ≠ (finProdFinEquiv (b, k)).val :=
        fun he => h (finProdFinEquiv.injective (Fin.ext he))
      have hlt : (finProdFinEquiv (a, c)).val < (finProdFinEquiv (b, k)).val + 1 ↔
          (finProdFinEquiv (a, c)).val < (finProdFinEquiv (b, k)).val := by omega
      simp [h, hlt]
  change (∑ c, if (finProdFinEquiv (a, c)).val < (finProdFinEquiv (b, k)).val + 1 then value c else 0) =
    _ + _
  simp_rw [hs]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases h : b = a
  · subst b
    simp [value, trial]
  · have hval : b.val ≠ a.val := fun he => h (Fin.ext he)
    simp [hval, Ne.symm h]

private theorem total_le (a : Trial) (mem : ℕ → ℕ) (h : a.yes ≤ 12) :
    CandidateRAM.total a.layout a.yes a.remaining a.source a.flagTable mem ≤
      a.layout.columns * 12 ^ a.remaining := by
  unfold CandidateRAM.total
  have hsum := List.sum_le_length_nsmul
    ((List.range a.layout.columns).map (CandidateRAM.contribution a.layout a.yes a.remaining a.source a.flagTable mem))
    (12 ^ a.remaining) (by
      intro v hv
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      exact ways_le h _ _)
  simpa [nsmul_eq_mul] using hsum

private theorem scoreAt_le (l : Layout) (u t : ℕ) (mem : ℕ → ℕ) (j : ℕ) (a : Fin 12) :
    scoreAt l u t mem j a ≤ 3 * (l.columns * 12 ^ t) := by
  unfold scoreAt
  calc
    _ ≤ ∑ _ : Fin 3, l.columns * 12 ^ t := by
      apply Finset.sum_le_sum
      intro k _
      split
      · let tr := trial l u t (finProdFinEquiv (a, k))
        have hyes : tr.yes ≤ 12 := by
          simp only [tr, trial, Equiv.symm_apply_apply, RowSelection.yes]; have := k.isLt; omega
        simpa only [tr, trial, Equiv.symm_apply_apply] using total_le tr mem hyes
      · omega
    _ = _ := by simp

theorem scoreAt_full {m : ℕ} (l : Layout) (u t : ℕ) (mem : ℕ → ℕ)
    (q : Board (Fin m) (Fin m)) (i : Fin m) (a : Fin 12) (c : Fin m × Fin 3 → ℕ)
    (hcols : l.columns = m)
    (hraw : ∀ j : Fin m, mem (l.source + j.val) = RowFlagsRAM.encodeOrbit (q i j))
    (hcounts : ∀ j : Fin m, ∀ k, mem (l.counters k + j.val) = c (j, k))
    (hflags : ∀ k word, word < 16 → mem (l.flagTable a k + word) =
      RowFlagsRAM.flag (Conjugated.parity (i.val / wide u)) (Conjugated.parity (i.val / dense u))
        a k word) :
    scoreAt l u t mem 36 a =
      potential (RowSelection.yes ·.2) (cap ·.2 u) t (advance (RowSelection.test q u i) c a) := by
  unfold scoreAt potential
  simp only [Fin.isLt, ite_eq_left, trial, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro k _
  exact CandidateRAM.total_spec q u i a k t c _ l.source (l.flagTable a k) mem hcols rfl
    hraw (fun j => hcounts j k) (hflags k)

def scanBank (i : Fin 27) : Fin 35 := Fin.castLE (by decide) i
def minBank (i : Fin 8) : Fin 35 := Fin.natAdd 27 i

private theorem scanBank_injective : Function.Injective scanBank := Fin.castLE_injective (by decide)

private theorem minBank_injective : Function.Injective minBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def code : Code .standard 35 :=
  .seq (Rubik.Flat.Ternary.CandidateScanRAM.code.rename scanBank) (Rubik.Flat.Ternary.MinimumRAM.code.rename minBank)

theorem exec {W bound u t : ℕ} (l : Layout) (x : Data 35)
    (hc : (x.comap scanBank).regs cursor = l.descriptors)
    (hn : (x.comap scanBank).regs stop = l.descriptors + 540)
    (h1 : (x.comap scanBank).regs one = 1)
    (hm : Rubik.Flat.Ternary.MinimumRAM.Registers (x.comap minBank) 12 l.scores)
    (hspace : Fits W (l.scores + 12)) (hfit : Fits W (4 * (l.columns * 12 ^ t)))
    (hdesc : l.descriptors + 540 ≤ l.scratch) (hsep : l.scratch + l.columns ≤ l.scores)
    (hheaders : Block.HoldsList l.descriptors (trialWords l u t) x.mem)
    (hzero : ∀ a : Fin 12, x.mem (l.scores + a.val) = 0)
    (hvalid : ∀ i : Fin 36, Valid (trial l u t i) W bound x.mem) :
    ∃ y, ExecWithin W code x y (36 * (23 * l.columns + 40) + 115) ∧
      (∀ p < l.scratch, y.mem p = x.mem p) ∧
      ∃ a : Fin 12, (y.comap minBank).regs Rubik.Flat.Ternary.MinimumRAM.rank = a.val ∧
        ∀ b : Fin 12, scoreAt l u t x.mem 36 a ≤ scoreAt l u t x.mem 36 b ∧
          (scoreAt l u t x.mem 36 a = scoreAt l u t x.mem 36 b → a.val ≤ b.val) := by
  let trials := trial l u t
  let I (j : ℕ) (mem : ℕ → ℕ) : Prop :=
    (∀ p < l.scratch, mem p = x.mem p) ∧
      ∀ a : Fin 12, mem (l.scores + a.val) = scoreAt l u t x.mem j a
  have hin : I 0 x.mem := by refine ⟨fun _ _ => rfl, fun a => ?_⟩; rw [hzero]; simp [scoreAt]
  have hsource (i : Fin 36) : (trials i).source = l.source := by simp [trials, trial]
  have hcol (i : Fin 36) : (trials i).layout.columns = l.columns := by simp [trials, trial]
  have hwork (i : Fin 36) : (trials i).layout.increments = l.scratch := by simp [trials, trial]
  have hdescRead (i : Fin 36) (mem : ℕ → ℕ) (hi : I i.val mem) :
      Block.HoldsList (l.descriptors + 15 * i.val) ((fields (trials i)).map Prod.snd) mem := by
    let record (j : Fin 36) := (fields (trials j)).map Prod.snd
    have h := (RAMDescriptorWriter.holds_records_iff (s := 15) record (fun _ => rfl)).mp hheaders
    let j : Fin (List.finRange 36).length := ⟨i.val, by simp⟩
    have hget : (List.finRange 36).get j = i := by apply Fin.ext; simp [j]
    have hread := h j
    rw [hget, Nat.mul_comm] at hread
    apply hread.frame
    intro p hp₁ hp₂
    exact hi.1 p (by
      change p < l.descriptors + 15 * i.val + (record i).length at hp₂
      have hlen : (record i).length = 15 := rfl
      have hidx := i.isLt
      omega)
  have htotal (i : Fin 36) (mem : ℕ → ℕ) (hi : I i.val mem) :
      CandidateRAM.total (trials i).layout (trials i).yes (trials i).remaining
        (trials i).source (trials i).flagTable mem =
      CandidateRAM.total (trials i).layout (trials i).yes (trials i).remaining
        (trials i).source (trials i).flagTable x.mem := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have hh := List.mem_range.mp hj
    have h : Valid (trials i) W bound x.mem := hvalid i
    have hsrc := h.source_disjoint
    have hflag := h.flags_disjoint
    have hcount := h.counters_disjoint
    have hsmall := h.colors j hh
    rw [hwork] at hsrc hflag hcount
    unfold CandidateRAM.contribution
    rw [hi.1 ((trials i).source + j) (by omega), hi.1 ((trials i).layout.counters + j) (by omega),
      hi.1 ((trials i).flagTable + x.mem ((trials i).source + j)) (by omega)]
  have hready (i : Fin 36) (mem : ℕ → ℕ) (hi : I i.val mem) : Valid (trials i) W bound mem := by
    have h : Valid (trials i) W bound x.mem := hvalid i
    have hsrc := h.source_disjoint
    have hflag := h.flags_disjoint
    have hcount := h.counters_disjoint
    have htail := h.tail_disjoint
    rw [hwork] at hsrc hflag hcount htail
    refine ⟨h.source_disjoint, h.flags_disjoint, h.counters_disjoint, h.tail_disjoint,
      h.score_disjoint, h.space, h.fitsScore, h.fitsCounter, ?_, h.yes_le, ?_, ?_, ?_, ?_⟩
    · obtain ⟨⟨a, k⟩, rfl⟩ := (finProdFinEquiv (m := 12) (n := 3)).surjective i
      rw [htotal _ _ hi]
      have hslot : (trials (finProdFinEquiv (a, k))).scoreSlot = l.scores + a.val := by
        simp [trials, trial]
      rw [hslot, hi.2 a]
      have hle := total_le (trials (finProdFinEquiv (a, k))) x.mem h.yes_le
      have hs := scoreAt_le l u t x.mem (finProdFinEquiv (a, k)).val a
      simp only [trials, trial, Equiv.symm_apply_apply] at hle ⊢
      exact hfit.of_le (by omega)
    · intro j hj
      rw [hi.1 _ (by omega)]
      exact h.colors j hj
    · intro k hk
      rw [hi.1 _ (by omega)]
      exact h.flags k hk
    · intro j hj
      rw [hi.1 _ (by omega)]
      exact h.counters j hj
    · intro c hh
      rw [hi.1 _ (by omega)]
      exact h.tail c hh
  have hadv (i : Fin 36) (mem newMem : ℕ → ℕ) (hi : I i.val mem)
      (hscore : newMem (trials i).scoreSlot =
        mem (trials i).scoreSlot + CandidateRAM.total (trials i).layout (trials i).yes
          (trials i).remaining (trials i).source (trials i).flagTable mem)
      (hf : ∀ p, p ≠ (trials i).scoreSlot →
        ¬((trials i).layout.increments ≤ p ∧ p < (trials i).layout.increments + (trials i).layout.columns) →
        newMem p = mem p) : I (i.val + 1) newMem := by
    obtain ⟨⟨a, k⟩, rfl⟩ := (finProdFinEquiv (m := 12) (n := 3)).surjective i
    have hslot : (trials (finProdFinEquiv (a, k))).scoreSlot = l.scores + a.val := by
      simp [trials, trial]
    refine ⟨fun p hp => (hf p (by rw [hslot]; omega) (by rw [hwork]; omega)).trans (hi.1 p hp), ?_⟩
    intro b
    rw [scoreAt_succ]
    by_cases hab : a = b
    · subst b
      rw [htotal _ _ hi, hslot, hi.2] at hscore
      simpa [trials, trial] using hscore
    · have hne : l.scores + b.val ≠ (trials (finProdFinEquiv (a, k))).scoreSlot := by
        rw [hslot]
        intro h
        exact hab (Fin.ext (by omega))
      rw [hf _ hne (by rw [hwork, hcol]; omega), hi.2, ite_eq_right hne.symm, add_zero]
  obtain ⟨a, ha, hI, hframe⟩ := ExecWithin.rename_post scanBank_injective
    (Rubik.Flat.Ternary.CandidateScanRAM.exec (bound := bound) trials (x.comap scanBank) hc hn h1
      (hspace.of_le (by omega)) hcol I hin hdescRead hready hadv)
  have haMem := hI.1
  have haScore (b : Fin 12) : a.mem (l.scores + b.val) = scoreAt l u t x.mem 36 b := hI.2 b
  have har (i : Fin 8) : (a.comap minBank).regs i = (x.comap minBank).regs i :=
    hframe _ (fun j hj => by have ho := congrArg Fin.val hj; change j.val = 27 + i.val at ho; omega)
  have ham : Rubik.Flat.Ternary.MinimumRAM.Registers (a.comap minBank) 12 l.scores :=
    ⟨(har _).trans hm.limit_eq, (har _).trans hm.source_eq, (har _).trans hm.one_eq⟩
  obtain ⟨y, hy, ⟨hym, hyr, hyc, hymin⟩, _⟩ := ExecWithin.rename_post minBank_injective
    (Rubik.Flat.Ternary.MinimumRAM.exec (a.comap minBank) ham (by decide) hspace)
  let r : Fin 12 := ⟨(y.comap minBank).regs Rubik.Flat.Ternary.MinimumRAM.rank, hyr⟩
  refine ⟨y, (ha.seq hy).mono (by omega), ?_, r, rfl, ?_⟩
  · intro p hp
    exact (congrFun hym p).trans (haMem p hp)
  · intro b
    have hrel := hymin b.val b.isLt
    change (y.comap minBank).regs Rubik.Flat.Ternary.MinimumRAM.cost = a.mem (l.scores + r.val) at hyc
    change (y.comap minBank).regs Rubik.Flat.Ternary.MinimumRAM.cost ≤ a.mem (l.scores + b.val) ∧
      ((y.comap minBank).regs Rubik.Flat.Ternary.MinimumRAM.cost = a.mem (l.scores + b.val) → r.val ≤ b.val) at hrel
    rw [hyc, haScore r, haScore b] at hrel
    exact hrel


/-- The first minimum of the stored trial scores is the conditional-choice
function used in the deterministic move proof. -/
theorem best_eq {m : ℕ} (l : Layout) (u t : ℕ) (mem : ℕ → ℕ)
    (q : Board (Fin m) (Fin m)) (i : Fin m) (a : Fin 12) (c : Fin m × Fin 3 → ℕ)
    (hcols : l.columns = m)
    (hraw : ∀ j : Fin m, mem (l.source + j.val) = RowFlagsRAM.encodeOrbit (q i j))
    (hcounts : ∀ j : Fin m, ∀ k, mem (l.counters k + j.val) = c (j, k))
    (hflags : ∀ b k word, word < 16 → mem (l.flagTable b k + word) =
      RowFlagsRAM.flag (Conjugated.parity (i.val / wide u)) (Conjugated.parity (i.val / dense u))
        b k word)
    (ha : ∀ b : Fin 12, scoreAt l u t mem 36 a ≤ scoreAt l u t mem 36 b ∧
      (scoreAt l u t mem 36 a = scoreAt l u t mem 36 b → a.val ≤ b.val)) :
    best (RowSelection.yes ·.2) (cap ·.2 u) t c (RowSelection.test q u i) = a := by
  let f b := potential (RowSelection.yes ·.2) (cap ·.2 u) t
    (advance (RowSelection.test q u i) c b)
  have hf (b : Fin 12) : scoreAt l u t mem 36 b = f b :=
    scoreAt_full l u t mem q i b c hcols hraw hcounts (hflags b)
  have ha' (b : Fin 12) : f a ≤ f b ∧ (f a = f b → a.val ≤ b.val) := by
    simpa only [hf] using ha b
  have hi (b : Fin 12) : (List.finRange 12).idxOf b = b.val := by simp
  have hargmin : (List.finRange 12).argmin f = some a := by
    apply List.argmin_eq_some_iff.mpr
    refine ⟨List.mem_finRange a, fun b _ => (ha' b).1, ?_⟩
    intro b _ hb
    rw [hi a, hi b]
    exact (ha' b).2 ((ha' b).1.antisymm hb)
  change ((List.finRange 12).argmin f).getD 0 = a
  rw [hargmin]
  rfl

end Rubik.Flat.FourChoice.RowChoiceRAM
