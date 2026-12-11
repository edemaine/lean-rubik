module

public import Rubik.FlatFourChoiceRowStepRAM
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Process all rows of a strip in order, carrying the counters between
rows and recording the selected preparations. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RowPassRAM

open Cslib.WordRAM RowStepRAM

def bank (i : Fin 64) : Fin 67 := Fin.castLE (by decide) i
private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev cursor : Fin 67 := 64
abbrev stop : Fin 67 := 65
abbrev unit : Fin 67 := 66

abbrev s (i : Fin 27) := bank (chooseBank (RowChoiceRAM.scanBank i))
abbrev m (i : Fin 8) := bank (chooseBank (RowChoiceRAM.minBank i))
abbrev c (i : Fin 24) := bank (commitBank i)

def fields (l : Layout) : List (Fin 67 × ℕ) :=
  [(bank clearStart, l.row.scores), (bank clearEnd, l.row.scores + 12),
   (bank zero, 0), (bank one, 1), (bank dest, l.output),
   (s Rubik.Flat.Ternary.CandidateScanRAM.cursor, l.row.descriptors), (s Rubik.Flat.Ternary.CandidateScanRAM.stop, l.row.descriptors + 540),
   (s Rubik.Flat.Ternary.CandidateScanRAM.one, 1), (m Rubik.Flat.Ternary.MinimumRAM.limit, 12), (m Rubik.Flat.Ternary.MinimumRAM.source, l.row.scores),
   (m Rubik.Flat.Ternary.MinimumRAM.one, 1), (c Rubik.Flat.Ternary.CommitScanRAM.cursor, l.commitHeader),
   (c Rubik.Flat.Ternary.CommitScanRAM.stop, l.commitHeader + 33), (c Rubik.Flat.Ternary.CommitScanRAM.unit, 1)]

def registers : List (Fin 67) :=
  (fields ⟨⟨0, 0, 0, 0, 0, fun _ => 0, fun _ _ => 0, fun _ => 0⟩, 0, 0, 0, 0⟩).map Prod.fst

abbrev body : Code .standard 67 := RowStepRAM.code.rename bank
def code : Code .standard 67 := RAMRegisterHeader.stream cursor stop unit registers body

private theorem row_registers (l : Layout) (x : Data 67)
    (h : ∀ p ∈ fields l, x.regs p.1 = p.2) : Registers l (x.comap bank) :=
  ⟨h (bank clearStart, l.row.scores) (by simp [fields]),
    h (bank clearEnd, l.row.scores + 12) (by simp [fields]),
    h (bank zero, 0) (by simp [fields]), h (bank one, 1) (by simp [fields]),
    h (bank dest, l.output) (by simp [fields]),
    h (s Rubik.Flat.Ternary.CandidateScanRAM.cursor, l.row.descriptors) (by simp [fields]),
    h (s Rubik.Flat.Ternary.CandidateScanRAM.stop, l.row.descriptors + 540) (by simp [fields]),
    h (s Rubik.Flat.Ternary.CandidateScanRAM.one, 1) (by simp [fields]),
    ⟨h (m Rubik.Flat.Ternary.MinimumRAM.limit, 12) (by simp [fields]),
      h (m Rubik.Flat.Ternary.MinimumRAM.source, l.row.scores) (by simp [fields]),
      h (m Rubik.Flat.Ternary.MinimumRAM.one, 1) (by simp [fields])⟩,
    h (c Rubik.Flat.Ternary.CommitScanRAM.cursor, l.commitHeader) (by simp [fields]),
    h (c Rubik.Flat.Ternary.CommitScanRAM.stop, l.commitHeader + 33) (by simp [fields]),
    h (c Rubik.Flat.Ternary.CommitScanRAM.unit, 1) (by simp [fields])⟩

def readCounts {m : ℕ} (counts : ℕ) (mem : ℕ → ℕ) (j : Fin m) (k : Fin 3) : ℕ :=
  mem (counts + k.val * m + j.val)

def Stable (n m out counts scratch : ℕ) (p : ℕ) : Prop :=
  p < scratch ∧ ¬(out ≤ p ∧ p < out + n) ∧ ¬(counts ≤ p ∧ p < counts + 3 * m)

private theorem prepare_length {E : Type*} [Fintype E] (yes cap : E → ℕ)
    (rows : List (Rubik.Flat.Ternary.TailChoice.Alphabet → E → Bool)) (c : E → ℕ) :
    (Rubik.Flat.Ternary.TailChoice.prepare yes cap rows c).1.length = rows.length := by
  induction rows generalizing c with
  | nil => rfl
  | cons r rs ih => simp [Rubik.Flat.Ternary.TailChoice.prepare, ih]

private theorem below_counts {n m out counts scratch p : ℕ}
    (_h : out + n ≤ counts) (hs : counts + 3 * m ≤ scratch)
    (hp : p < counts) (ho : p < out ∨ out + n ≤ p) : Stable n m out counts scratch p := by
  exact ⟨by omega, by omega, by omega⟩

/-- Geometry records only supply the addresses and size parameters of the
row kernels. The chosen rows and updated counters are computed by the kernel. -/
structure Input {m : ℕ} (rows : List (Fin m)) (q : Board (Fin m) (Fin m))
    (u W base out counts scratch : ℕ) (layouts : Fin rows.length → Layout) (x : Data 67) : Prop where
  scope : out + rows.length ≤ counts
  countSpace : counts + 3 * m ≤ scratch
  records : base + rows.length * 14 ≤ out
  fits : Fits W (base + rows.length * 14)
  header : ∀ i, Block.HoldsList (base + i.val * 14) ((fields (layouts i)).map Prod.snd) x.mem
  columns : ∀ i, (layouts i).row.columns = m
  countBase : ∀ i, (layouts i).counts = counts
  countSlot : ∀ i k, (layouts i).row.counters k = counts + k.val * m
  temp : ∀ i, (layouts i).row.scratch = scratch
  outputSlot : ∀ i, (layouts i).output = out + i.val
  start : x.regs cursor = base
  finish : x.regs stop = base + rows.length * 14
  step : x.regs unit = 1
  initial : ∀ (j : Fin m) k, readCounts counts x.mem j k = 0
  orbit : ∀ i j, Stable rows.length m out counts scratch ((layouts i).row.source + j.val) ∧
    x.mem ((layouts i).row.source + j.val) = RowFlagsRAM.encodeOrbit (q (rows.get i) j)
  flag : ∀ (i : Fin rows.length) (a : Fin 12) (k : Fin 3) word, word < 16 →
    Stable rows.length m out counts scratch ((layouts i).row.flagTable a k + word) ∧
    x.mem ((layouts i).row.flagTable a k + word) =
      RowFlagsRAM.flag (Conjugated.parity ((rows.get i).val / wide u))
        (Conjugated.parity ((rows.get i).val / dense u)) a k word
  ready : ∀ (i : Fin rows.length) (mem : ℕ → ℕ),
    (∀ p, Stable rows.length m out counts scratch p → mem p = x.mem p) →
    (∀ (j : Fin m) k, readCounts counts mem j k ≤ i.val) →
    Valid (layouts i) W i.val u (rows.length - (i.val + 1)) mem

theorem exec {W m u base out counts scratch : ℕ} (rows : List (Fin m))
    (q : Board (Fin m) (Fin m)) (layouts : Fin rows.length → Layout) (x : Data 67)
    (h : Input rows q u W base out counts scratch layouts x) :
    let r := RowSelection.select q u rows
    ∃ y, ExecWithin W code x y ((882 * m + 1736) * rows.length + 2) ∧
      Block.HoldsList out (r.1.map Fin.val) y.mem ∧
      (∀ (j : Fin m) k, readCounts counts y.mem j k = r.2 (j, k)) ∧
      ∀ p, Stable rows.length m out counts scratch p → y.mem p = x.mem p := by
  let n := rows.length
  let yes (e : Fin m × Fin 3) := RowSelection.yes e.2
  let limit (e : Fin m × Fin 3) := cap e.2 u
  let tests := rows.map (RowSelection.test q u)
  let r := RowSelection.select q u rows
  let past (z : Data 67) (e : Fin m × Fin 3) := readCounts counts z.mem e.1 e.2
  have hlen : r.1.length = n := (prepare_length yes limit tests _).trans (List.length_map ..)
  let P (i : ℕ) (z : Data 67) :=
    Rubik.Flat.Ternary.TailChoice.prepare yes limit (tests.drop i) (past z) = (r.1.drop i, r.2) ∧
    (∀ k : Fin r.1.length, k.val < i → z.mem (out + k.val) = (r.1.get k).val) ∧
    (∀ (j : Fin m) k, readCounts counts z.mem j k ≤ i) ∧
    ∀ p, Stable n m out counts scratch p → z.mem p = x.mem p
  have hc0 : past x = fun _ => 0 := funext fun e => h.initial e.1 e.2
  have hP : P 0 x := ⟨by rw [hc0]; simp only [List.drop_zero]; exact (Prod.eta r).symm,
    by simp, fun j k => (h.initial j k).le, fun _ _ => rfl⟩
  have hstep (i : Fin n) (z a : Data 67) (hz : P i.val z) (hm : a.mem = z.mem)
      (hfields : ∀ p ∈ fields (layouts i), a.regs p.1 = p.2) :
      ∃ y, ExecWithin W body a y (882 * m + 1705) ∧ P (i.val + 1) y ∧
        y.regs cursor = a.regs cursor ∧ y.regs stop = a.regs stop ∧ y.regs unit = a.regs unit := by
    let l := layouts i
    let row := RowSelection.test q u (rows.get i)
    have hycol : l.row.columns = m := h.columns i
    have hrowCount (j : Fin m) (k : Fin 3) :
        a.mem (l.row.counters k + j.val) = past z (j, k) := by
      rw [h.countSlot i k, hm]
      rfl
    have hfg (b : Fin 12) (k : Fin 3) (p : ℕ) (hp : p < 16) :
        a.mem (l.row.flagTable b k + p) =
          RowFlagsRAM.flag (Conjugated.parity ((rows.get i).val / wide u))
            (Conjugated.parity ((rows.get i).val / dense u)) b k p := by
      obtain ⟨hs, he⟩ := h.flag i b k p hp
      exact ((congrFun hm _).trans (hz.2.2.2 _ hs)).trans he
    obtain ⟨y, hy, ⟨hyPick, hyCount, hyFrame⟩, hyReg⟩ := ExecWithin.rename_post bank_injective
      (RowStepRAM.exec_correct l (a.comap bank) (row_registers l a hfields)
        (h.ready i _ (fun p hp => (congrFun hm p).trans (hz.2.2.2 p hp))
          (fun j k => by change readCounts counts a.mem j k ≤ _; rw [hm]; exact hz.2.2.1 j k))
        q (rows.get i) (past z) hycol
        (fun j => ((congrFun hm _).trans (hz.2.2.2 _ (h.orbit i j).1)).trans (h.orbit i j).2)
        hrowCount hfg)
    let pick := Rubik.Flat.Ternary.TailChoice.best yes limit (n - (i.val + 1)) (past z) row
    have hyNext : past y = Rubik.Flat.Ternary.TailChoice.advance row (past z) pick := by
      funext e
      have hc := hyCount e.1 e.2
      rw [h.countSlot i e.2] at hc
      exact hc
    have hti : i.val < tests.length := by rw [show tests.length = n by simp [tests, n]]; exact i.isLt
    have hri : i.val < r.1.length := by rw [hlen]; exact i.isLt
    have htest : tests[i.val] = row := by simp [tests, row, List.get_eq_getElem]
    have hnext : (tests.drop (i.val + 1)).length = n - (i.val + 1) := by simp [tests, n]
    have hrel := hz.1
    rw [List.drop_eq_getElem_cons hti, List.drop_eq_getElem_cons hri, htest, Rubik.Flat.Ternary.TailChoice.prepare, hnext] at hrel
    change (pick :: (Rubik.Flat.Ternary.TailChoice.prepare yes limit (tests.drop (i.val + 1))
      (Rubik.Flat.Ternary.TailChoice.advance row (past z) pick)).1, _) = (r.1[i.val] :: r.1.drop (i.val + 1), r.2) at hrel
    have hf := List.cons.inj (congrArg Prod.fst hrel)
    have hl := congrArg Prod.snd hrel
    refine ⟨y, hy, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hyNext]
      exact Prod.ext hf.2 hl
    · intro k hk
      by_cases he : k.val = i.val
      · have hget : r.1.get k = r.1[i.val] := by simp only [List.get_eq_getElem, he]
        rw [hget, ← hf.1, he, ← h.outputSlot i]
        exact hyPick
      · have hkl : k.val < n := hlen ▸ k.isLt
        have hi := i.isLt
        have hscope := h.scope
        have hs := h.countSpace
        have hy' := hyFrame (out + k.val)
        rw [h.temp i, h.outputSlot i, h.countBase i] at hy'
        exact (hy' (by omega) (by omega) (by omega)).trans
          ((congrFun hm _).trans (hz.2.1 k (by omega)))
    · intro j k
      have hc := congrFun hyNext (j, k)
      have hb : past z (j, k) ≤ i.val := hz.2.2.1 j k
      change readCounts counts y.mem j k = _ at hc
      rw [hc]
      unfold Rubik.Flat.Ternary.TailChoice.advance
      split <;> omega
    · intro p hp
      obtain ⟨hs, ho, hc⟩ := hp
      have hi := i.isLt
      have hye := hyFrame p
      rw [h.temp i, h.outputSlot i, h.countBase i] at hye
      exact (hye hs (by omega) hc).trans ((congrFun hm _).trans (hz.2.2.2 p ⟨hs, ho, hc⟩))
    all_goals
      apply hyReg
      intro j he
      have hv := congrArg Fin.val he
      have hj := j.isLt
      first
      | change j.val = 64 at hv
      | change j.val = 65 at hv
      | change j.val = 66 at hv
      omega
  let remaining (i : ℕ) := (882 * m + 1736) * (n - i)
  obtain ⟨y, hy, hyP⟩ := RAMRegisterHeader.exec_stream cursor stop unit registers body
    (fun i => fields (layouts i)) P (fun _ => 882 * m + 1705) remaining x
    (by decide) (by decide) (by decide) (fun _ => rfl) (by decide) h.fits
    (by
      intro j hj
      change 31 + (882 * m + 1705) + remaining (j + 1) ≤ remaining j
      unfold remaining
      rw [show n - j = n - (j + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega)
    (by
      intro i z hz
      apply (h.header i).frame
      intro p _ hp
      have hi := i.isLt
      have hr := h.records
      have ho := h.scope
      change p < base + i.val * 14 + 14 at hp
      exact hz.2.2.2 p (below_counts h.scope h.countSpace (by omega) (.inl (by omega))))
    (fun i z a hz hm _ _ _ _ hfields => hstep i z a hz hm hfields)
    (by decide) (by decide) hP h.start h.finish h.step
  refine ⟨y, hy.mono (by simp [remaining, n]), ?_, ?_, hyP.2.2.2⟩
  · intro j
    let i : Fin r.1.length := ⟨j.val, by simpa only [List.length_map] using j.isLt⟩
    have hi : i.val < n := hlen ▸ i.isLt
    change y.mem (out + j.val) = (r.1.map Fin.val)[j.val]
    rw [List.getElem_map]
    exact hyP.2.1 i hi
  · intro j k
    have hdrop : tests.drop n = [] := List.drop_eq_nil_of_le (by simp [tests, n])
    have hf := hyP.1
    rw [hdrop, Rubik.Flat.Ternary.TailChoice.prepare] at hf
    exact congrFun (congrArg Prod.snd hf) (j, k)

end Rubik.Flat.FourChoice.RowPassRAM
