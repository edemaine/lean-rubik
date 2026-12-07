module

public import Rubik.FlatTernaryGroupedBudget
import all Rubik.FlatTernaryGroupedBudget
public import Rubik.RAMRegisterHeader
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Run the checked strip emitter for all strips in a pass and concatenate
their encoded move words. -/

@[expose] public section

namespace Rubik.Flat.Ternary.StageRAM

open Cslib.WordRAM GroupedRAM
open Cube
open Cube.StripEmission (runs)
open Cslib.Algorithms.WordRAM.RadixSort (len src dst bits passes)

def bank (i : Fin 62) : Fin 65 := Fin.castLE (by decide) i
private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev descriptor : Fin 65 := 62
abbrev descriptorEnd : Fin 65 := 63
abbrev one : Fin 65 := 64
abbrev output := bank (emitBank StripTurnsRAM.dest)

abbrev pr (r : Fin 12) := bank (sortBank (StripRecordsRAM.Sorted.prepareBank r))
abbrev sr (r : Fin 16) := bank (sortBank (StripRecordsRAM.Sorted.sortBank r))
abbrev er (r : Fin 34) := bank (emitBank r)

def fields (l : Layout) : List (Fin 65 × ℕ) :=
  [(pr StripRecordsRAM.column, 0),
   (pr StripRecordsRAM.input, l.input),
   (pr StripRecordsRAM.output, l.scratch),
   (pr (StripRecordsRAM.bank StripMaskRAM.limit), l.rows),
   (pr StripRecordsRAM.columns, l.cols),
   (pr (StripRecordsRAM.bank StripMaskRAM.stage), 0),
   (pr StripRecordsRAM.constOne, 1),
   (sr len, l.cols),
   (sr src, l.scratch),
   (sr dst, l.scratch + l.cols),
   (sr bits, l.keyBits),
   (er StripTurnsRAM.height, l.rows),
   (er StripTurnsRAM.firstRow, l.firstRow),
   (er StripTurnsRAM.cols, l.cols),
   (er StripTurnsRAM.limit, l.cols),
   (er StripTurnsRAM.sentinel, 2 ^ l.rows),
   (er StripTurnsRAM.cursor, 0)]

def registers : List (Fin 65) := (fields ⟨0, 0, 0, 0, 0, 0⟩).map Prod.fst

def code (side : Bool) : Code .standard 65 :=
  RAMRegisterHeader.stream descriptor descriptorEnd one registers ((GroupedRAM.code side).rename bank)

def word (l : Layout) (side : Bool) (mem : ℕ → ℕ) : List ℕ :=
  let hit := StripRecordsRAM.hit (rows := l.rows) (cols := l.cols) mem l.input 0
  StripTurnsRAM.outputWords (emitLayout l 0) (template side)
    (runs l.cols (passes l.keyBits (stripRecords hit)))

structure FitsStrip (W : ℕ) (l : Layout) (mem : ℕ → ℕ) : Prop where
  cols : 0 < l.cols
  above : l.input + l.rows * l.cols ≤ l.scratch
  input : Fits W (l.input + (l.rows + 1) * l.cols)
  width : Fits W (2 ^ l.rows)
  key : Fits W (2 ^ l.rows * l.cols)
  sortBits : 2 ^ l.rows * l.cols ≤ 2 ^ l.keyBits
  bitsFit : Fits W l.keyBits
  two : Fits W 2
  rowMove : Fits W (18 * (l.firstRow + l.rows + 1))
  colMove : Fits W (18 * (l.cols + 1))
  data : ∀ a, l.input ≤ a → a < l.input + l.rows * l.cols → Fits W (mem a)

theorem strip_exec {W out : ℕ} (l : Layout) (side : Bool) (x : Data 65)
    (hfields : ∀ p ∈ fields l, x.regs p.1 = p.2) (hd : x.regs output = out)
    (hf : FitsStrip W l x.mem) (hdis : l.scratch + 2 * l.cols ≤ out)
    (hout : Fits W (out + 3 * ((l.rows + 2) * l.cols))) :
    ∃ y, ExecWithin W ((GroupedRAM.code side).rename bank) x y (time l) ∧
      y.regs descriptor = x.regs descriptor ∧ y.regs descriptorEnd = x.regs descriptorEnd ∧
      y.regs one = x.regs one ∧ y.regs output = out + (word l side x.mem).length ∧
      Block.HoldsList out (word l side x.mem) y.mem ∧
      ∀ a, a < l.scratch ∨ (l.scratch + 2 * l.cols ≤ a ∧
        (a < out ∨ out + (word l side x.mem).length ≤ a)) → y.mem a = x.mem a := by
  have hs : sortInput l ((x.comap bank).comap sortBank) :=
    ⟨hfields (pr StripRecordsRAM.column, 0) (by simp [fields]),
      hfields (pr StripRecordsRAM.input, l.input) (by simp [fields]),
      hfields (pr StripRecordsRAM.output, l.scratch) (by simp [fields]),
      hfields (pr (StripRecordsRAM.bank StripMaskRAM.limit), l.rows) (by simp [fields]),
      hfields (pr StripRecordsRAM.columns, l.cols) (by simp [fields]),
      hfields (pr (StripRecordsRAM.bank StripMaskRAM.stage), 0) (by simp [fields]),
      hfields (pr StripRecordsRAM.constOne, 1) (by simp [fields]),
      hfields (sr len, l.cols) (by simp [fields]), hfields (sr src, l.scratch) (by simp [fields]),
      hfields (sr dst, l.scratch + l.cols) (by simp [fields]), hfields (sr bits, l.keyBits) (by simp [fields])⟩
  have he : EmitInput l ((x.comap bank).comap emitBank) out :=
    ⟨hfields (er StripTurnsRAM.height, l.rows) (by simp [fields]),
      hfields (er StripTurnsRAM.firstRow, l.firstRow) (by simp [fields]),
      hfields (er StripTurnsRAM.cols, l.cols) (by simp [fields]),
      hfields (er StripTurnsRAM.limit, l.cols) (by simp [fields]),
      hfields (er StripTurnsRAM.sentinel, 2 ^ l.rows) (by simp [fields]),
      hfields (er StripTurnsRAM.cursor, 0) (by simp [fields]), hd⟩
  obtain ⟨y, hy, ⟨_, _, hyd, hword, hmem⟩, hframe⟩ := ExecWithin.rename_post bank_injective
    (GroupedRAM.exec l (x.comap bank) side hs he hf.cols hf.above hdis hf.input hout
      hf.width hf.key hf.sortBits hf.bitsFit hf.two hf.rowMove hf.colMove hf.data)
  have hkeep (i : Fin 65) (hi : 62 ≤ i.val) : y.regs i = x.regs i := hframe _ (fun j he => by
    have hv := congrArg Fin.val he
    change j.val = i.val at hv
    omega)
  exact ⟨y, hy, hkeep _ (by decide), hkeep _ (by decide), hkeep _ (by decide), hyd, hword, hmem⟩

def outputPrefix (layouts : ℕ → Layout) (side : Bool) (mem : ℕ → ℕ) (j : ℕ) : List ℕ :=
  (List.range j).flatMap fun t => word (layouts t) side mem

def room (l : Layout) : ℕ := 3 * ((l.rows + 2) * l.cols)

def roomPrefix (layouts : ℕ → Layout) (j : ℕ) : ℕ :=
  ((List.range j).map fun t => room (layouts t)).sum

private theorem word_length_le (l : Layout) (side : Bool) (mem : ℕ → ℕ) :
    (word l side mem).length ≤ room l := by
  let hit := StripRecordsRAM.hit (rows := l.rows) (cols := l.cols) mem l.input 0
  let keys := passes l.keyBits (stripRecords hit)
  have hlen : keys.length = l.cols := by
    rw [show keys.length = (stripRecords hit).length from
      (Cslib.Algorithms.WordRAM.RadixSort.passes_perm _ _).length_eq]
    simp [stripRecords]
  exact (StripTurnsRAM.outputWords_length_le _ _ _).trans (by
    have h := StripTurnsRAM.room_le (emitLayout l 0) (template side) keys
    simpa [room, emitLayout, template, hlen] using h)

private theorem prefix_length_le (layouts : ℕ → Layout) (side : Bool) (mem : ℕ → ℕ) (j : ℕ) :
    (outputPrefix layouts side mem j).length ≤ roomPrefix layouts j := by
  unfold outputPrefix roomPrefix
  rw [List.length_flatMap]
  exact List.sum_le_sum (fun _ _ => word_length_le _ _ _)

private theorem roomPrefix_mono (layouts : ℕ → Layout) : Monotone (roomPrefix layouts) :=
  monotone_nat_of_le_succ (fun j => by
    simp only [roomPrefix, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    exact Nat.le_add_right _ _)

private theorem source_offset_lt {rows cols i j : ℕ} (hi : i < rows) (hj : j < cols) :
    j + i * cols < rows * cols := by
  calc
    _ < (i + 1) * cols := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hi

private theorem word_congr (l : Layout) (side : Bool) {a b : ℕ → ℕ}
    (h : ∀ p, l.input ≤ p → p < l.input + l.rows * l.cols → a p = b p) :
    word l side a = word l side b := by
  have he : StripRecordsRAM.hit (rows := l.rows) (cols := l.cols) a l.input 0 =
      StripRecordsRAM.hit (rows := l.rows) (cols := l.cols) b l.input 0 := by
    funext i j
    unfold StripRecordsRAM.hit
    rw [h _ (by omega) (by have := source_offset_lt i.isLt j.isLt; omega)]
  simp only [word, he]

/-- Charge all descriptor reads and the compact output of a full strip pass. -/
theorem exec {W n m w base scratch out : ℕ} (layouts : ℕ → Layout) (side : Bool) (x : Data 65)
    (hn : n ≤ Sparse.oddStripCount m w) (hm : 0 < m) (hw : 0 < w) (hw' : w ≤ m)
    (hc : ∀ i < n, (layouts i).cols = m) (hh : ∀ i < n, (layouts i).rows ≤ 2 * w)
    (hk : ∀ i < n, (layouts i).keyBits ≤ 4 * w) (htmp : ∀ i < n, (layouts i).scratch = scratch)
    (hdesc : base + n * 17 ≤ scratch) (hdis : scratch + 2 * m ≤ out)
    (hheaders : ∀ i < n,
      Block.HoldsList (base + i * 17) ((fields (layouts i)).map Prod.snd) x.mem)
    (hf : ∀ i < n, FitsStrip W (layouts i) x.mem)
    (hspace : Fits W (out + roomPrefix layouts n))
    (hstart : x.regs descriptor = base) (hstop : x.regs descriptorEnd = base + n * 17)
    (h1 : x.regs one = 1) (ho : x.regs output = out) :
    let words := outputPrefix layouts side x.mem n
    ∃ y, ExecWithin W (code side) x y (1221 * m ^ 2 + 2) ∧
      y.regs output = out + words.length ∧ Block.HoldsList out words y.mem ∧
      ∀ p, p < scratch ∨ (scratch + 2 * m ≤ p ∧ p < out) → y.mem p = x.mem p := by
  let wordsBefore (i : ℕ) := outputPrefix layouts side x.mem i
  let P (i : ℕ) (z : Data 65) : Prop :=
    z.regs output = out + (wordsBefore i).length ∧ Block.HoldsList out (wordsBefore i) z.mem ∧
      ∀ p, p < scratch ∨ (scratch + 2 * m ≤ p ∧ p < out) → z.mem p = x.mem p
  have hlen : registers.length = 17 := rfl
  have hroom : Fits W (base + n * registers.length) :=
    hspace.of_le (by rw [hlen]; omega)
  let cost := 370 * (m * w)
  let rate := 407 * (m * w)
  let remaining (j : ℕ) := rate * (n - j)
  have hP : P 0 x := by
    exact ⟨by simpa [wordsBefore, outputPrefix] using ho, Block.holdsList_nil _ _, fun _ _ => rfl⟩
  have hbody (i : Fin n) (z a : Data 65) (hz : P i.val z) (hmem : a.mem = z.mem)
      (hframe : ∀ j, j ≠ descriptor → j ∉ registers → a.regs j = z.regs j)
      (hvalid : ∀ p ∈ fields (layouts i.val), a.regs p.1 = p.2) :
      ∃ y, ExecWithin W ((GroupedRAM.code side).rename bank) a y cost ∧ P (i.val + 1) y ∧
        y.regs descriptor = a.regs descriptor ∧ y.regs descriptorEnd = a.regs descriptorEnd ∧
        y.regs one = a.regs one := by
    let l := layouts i.val
    have hi := i.isLt
    have htmp' : l.scratch = scratch := htmp i.val hi
    have hcols := hc i.val hi
    have houtput : a.regs output = out + (wordsBefore i.val).length :=
      (hframe _ (by decide) (by decide)).trans hz.1
    let p := out + (wordsBefore i.val).length
    have hfz : FitsStrip W l a.mem := by
      have hfx := hf i.val hi
      refine { hfx with data := ?_ }
      intro b hb hh
      rw [hmem, hz.2.2 b (.inl (by rw [← htmp']; exact hh.trans_le hfx.above))]
      exact hfx.data b hb hh
    have hroom' : Fits W (p + room l) := by
      have hpre : (wordsBefore i.val).length ≤ roomPrefix layouts i.val := prefix_length_le _ _ _ _
      have hh : roomPrefix layouts (i.val + 1) = roomPrefix layouts i.val + room l := by
        simp [roomPrefix, List.range_succ, List.sum_append, l]
      have hn' := roomPrefix_mono layouts (by omega : i.val + 1 ≤ n)
      rw [hh] at hn'
      exact hspace.of_le (by unfold p; omega)
    have hdis' : l.scratch + 2 * l.cols ≤ p := by
      rw [htmp', hcols]
      exact hdis.trans (Nat.le_add_right ..)
    obtain ⟨y, hy, hdesc', hstop', ho', hyd, hyword, hys⟩ := strip_exec l side a hvalid houtput hfz hdis' hroom'
    have hwrd : word l side a.mem = word l side x.mem := by
      apply word_congr
      rw [hmem]
      intro b _ hb
      exact hz.2.2 b (.inl ((hb.trans_le hfz.above).trans_le htmp'.le))
    have hprefix : wordsBefore (i.val + 1) = wordsBefore i.val ++ word l side x.mem := by
      simp [wordsBefore, outputPrefix, List.range_succ, List.flatMap_append, l]
    have hprev : Block.HoldsList out (wordsBefore i.val) y.mem := by
      apply hz.2.1.frame
      intro b hb₁ hb₂
      have hb₃ := hdis.trans hb₁
      exact (hys b (.inr ⟨by rwa [htmp', show l.cols = m from hcols], .inl hb₂⟩)).trans (congrFun hmem b)
    rw [hwrd] at hyword hyd
    refine ⟨y, hy.mono (time_le l hm hw hcols (hh _ hi) (hk _ hi)), ⟨?_, ?_, ?_⟩, hdesc', hstop', ho'⟩
    · rw [hyd, hprefix, List.length_append, Nat.add_assoc]
    · rw [hprefix]
      exact hprev.append hyword
    · intro b hb
      have hk : b < l.scratch ∨
          (l.scratch + 2 * l.cols ≤ b ∧ (b < p ∨ p + (word l side a.mem).length ≤ b)) := by
        rcases hb with hb | ⟨hb, hb'⟩
        · exact .inl (by rwa [htmp'])
        · exact .inr ⟨by rwa [htmp', show l.cols = m from hcols],
            .inl (hb'.trans_le (Nat.le_add_right ..))⟩
      exact (hys b hk).trans ((congrFun hmem b).trans (hz.2.2 b hb))
  obtain ⟨y, hy, hyP⟩ := RAMRegisterHeader.exec_stream descriptor descriptorEnd one registers
    ((GroupedRAM.code side).rename bank) (fun i => fields (layouts i.val)) P (fun _ => cost) remaining x
    (by decide) (by decide) (by decide) (fun _ => rfl) (by decide) hroom
    (by
      intro j hj
      rw [hlen, show remaining j = rate * (n - (j + 1)) + rate by
        unfold remaining
        rw [show n - j = n - (j + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]]
      have hp : 1 ≤ m * w := Nat.mul_pos hm hw
      change 37 + 370 * (m * w) + remaining (j + 1) ≤ remaining (j + 1) + 407 * (m * w)
      omega)
    (by
      intro i z hz
      apply (hheaders i.val i.isLt).frame
      intro p hp₁ hp₂
      have hlen' : ((fields (layouts i.val)).map Prod.snd).length = 17 := rfl
      have hi := i.isLt
      rw [hlen'] at hp₂
      exact hz.2.2 p (.inl (by omega)))
    (fun i z a hz hm _ _ _ hreg hfields => hbody i z a hz hm hreg hfields)
    (by decide) (by decide) hP hstart (by simpa only [hlen] using hstop) h1
  refine ⟨y, hy.mono ?_, hyP⟩
  have hh' : n * w ≤ 3 * m :=
    (Nat.mul_le_mul_right w hn).trans (strip_count_mul_width_le hw')
  calc
    _ = 407 * m * (n * w) + 2 := by simp [remaining, rate]; ring
    _ ≤ 407 * m * (3 * m) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hh') _
    _ = _ := by ring

end Rubik.Flat.Ternary.StageRAM
