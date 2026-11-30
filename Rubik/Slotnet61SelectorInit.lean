module

public import Rubik.Slotnet61SelectorLayout
public import Rubik.Slotnet61RawTrialRecord
public import Rubik.RAMRegisterHeader
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! The trial descriptor schedule is determined by the cube dimensions.
Its registers carry addresses, stage data, and ranks. The factors themselves
are calculated by the program from the input cube. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores.DepthPass.SelectorInit

open Cslib.WordRAM

variable {m : ℕ}

structure Index (bs : List (SelectionBlock m)) where
  depth : Fin m
  candidate : Fin letters
  term : Fin (termCount bs depth)

noncomputable def indices (bs : List (SelectionBlock m)) : List (Index bs) :=
  (List.finRange m).flatMap fun j => (List.finRange letters).flatMap fun i =>
    (List.finRange (termCount bs j)).map fun k => ⟨j, i, k⟩

theorem mem_indices {bs : List (SelectionBlock m)} (t : Index bs) : t ∈ indices bs := by
  obtain ⟨j, i, k⟩ := t
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_flatMap.mpr
    ⟨i, List.mem_finRange i, List.mem_map_of_mem (List.mem_finRange k)⟩⟩

theorem terms_fit_capacity {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) (j : Fin m) :
    termCount (gridSelection u W D) j * letters ≤ depthCapacity m := by
  rw [termCount, trialList_length]
  calc
    _ ≤ letters * (6 * m) * letters :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (gridAdjacent_length_le hu D j))
    _ = _ := by unfold depthCapacity; ring

private theorem sum_constant {α : Type*} (xs : List α) (n : ℕ) :
    (xs.map fun _ => n).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul,
      Nat.add_comm]

theorem indices_length_le {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) :
    (indices (gridSelection u W D)).length ≤ 6 * letters ^ 2 * m ^ 2 := by
  rw [indices, List.length_flatMap]
  calc
    _ ≤ ((List.finRange m).map fun _ => depthCapacity m).sum := by
      apply List.sum_le_sum
      intro j _
      rw [List.length_flatMap]
      simp only [List.length_map, List.length_finRange, sum_constant]
      rw [Nat.mul_comm letters]
      exact terms_fit_capacity hu D j
    _ = _ := by
      rw [sum_constant, List.length_finRange]
      unfold depthCapacity
      ring

def bank (r : Fin 37) : Fin 40 := Fin.castLE (by decide) r
def cursor : Fin 40 := 37
def limit : Fin 40 := 38
def one : Fin 40 := 39

private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

def packReg (r : Fin 10) : Fin 40 := bank (RawTrialRecord.orbitBank (RawOrbitRAM.packBank r))
def lookupReg (r : Fin 9) : Fin 40 := bank (RawTrialRecord.orbitBank (RawOrbitRAM.lookupBank r))
def recordReg (r : Fin 18) : Fin 40 := bank (RawTrialRecord.recordBank r)

noncomputable def Index.entryRank {bs : List (SelectionBlock m)} (rank : EvenWires ≃ Fin letters)
    (idx : Index bs) : Entry m × Fin letters :=
  let ec := (trialList bs idx.depth).get idx.term
  (ec.1, rank ec.2)

noncomputable def fields {bs : List (SelectionBlock m)} (u raw table origin : ℕ)
    (rank : EvenWires ≃ Fin letters) (idx : Index bs) : List (Fin 40 × ℕ) :=
  let l := layout (m := m) origin rank
  let ec := idx.entryRank rank
  let e := ec.1
  let c := ec.2
  let j := idx.depth
  let i := idx.candidate
  let ptr := l.cache (e, rank.symm c)
  let pick := l.choiceFor j e i
  let atOrbit := raw + 24 * (e.column.val * m + j.val)
  let p := l.termPtr bs j i idx.term.val
  let s := l.selectorPtr bs j i idx.term.val
  [(packReg OrbitInputRAM.cursor, 0), (packReg OrbitInputRAM.limit, 24),
    (packReg OrbitInputRAM.lastAddr, atOrbit + 23), (packReg OrbitInputRAM.one, 1),
    (packReg OrbitInputRAM.six, 6), (packReg OrbitInputRAM.key, 0),
    (lookupReg OrbitLookup.orderReg, (decide (j < e.column)).toNat),
    (lookupReg OrbitLookup.columnReg, c.val), (lookupReg OrbitLookup.rowReg, i.val),
    (lookupReg OrbitLookup.alphabetSize, letters), (lookupReg OrbitLookup.orbitSize, 6 ^ 24),
    (lookupReg OrbitLookup.tableBase, table),
    (recordReg ColumnTrialRecordRAM.dataBase, p), (recordReg ColumnTrialRecordRAM.selectBase, s),
    (recordReg ColumnTrialRecordRAM.cache, ptr), (recordReg ColumnTrialRecordRAM.choice, pick),
    (recordReg ColumnTrialRecordRAM.rank, c.val),
    (recordReg ColumnTrialRecordRAM.isRow, (decide (e.column ≠ j)).toNat),
    (recordReg ColumnTrialRecordRAM.weight, weight (11440 * u) e.rows.card (substripLimit e.stage u)),
    (recordReg ColumnTrialRecordRAM.stage, e.stage.val), (recordReg ColumnTrialRecordRAM.unset, unset e.stage),
    (recordReg ColumnTrialRecordRAM.on, on), (recordReg ColumnTrialRecordRAM.off, off),
    (recordReg ColumnTrialRecordRAM.one, 1), (recordReg ColumnTrialRecordRAM.two, 2)]

def registers : List (Fin 40) :=
  [packReg OrbitInputRAM.cursor, packReg OrbitInputRAM.limit, packReg OrbitInputRAM.lastAddr,
    packReg OrbitInputRAM.one, packReg OrbitInputRAM.six, packReg OrbitInputRAM.key,
    lookupReg OrbitLookup.orderReg, lookupReg OrbitLookup.columnReg, lookupReg OrbitLookup.rowReg,
    lookupReg OrbitLookup.alphabetSize, lookupReg OrbitLookup.orbitSize, lookupReg OrbitLookup.tableBase,
    recordReg ColumnTrialRecordRAM.dataBase, recordReg ColumnTrialRecordRAM.selectBase,
    recordReg ColumnTrialRecordRAM.cache, recordReg ColumnTrialRecordRAM.choice,
    recordReg ColumnTrialRecordRAM.rank, recordReg ColumnTrialRecordRAM.isRow,
    recordReg ColumnTrialRecordRAM.weight, recordReg ColumnTrialRecordRAM.stage,
    recordReg ColumnTrialRecordRAM.unset, recordReg ColumnTrialRecordRAM.on, recordReg ColumnTrialRecordRAM.off,
    recordReg ColumnTrialRecordRAM.one, recordReg ColumnTrialRecordRAM.two]

theorem fields_registers {bs : List (SelectionBlock m)} (u raw table origin : ℕ)
    (rank : EvenWires ≃ Fin letters) (idx : Index bs) :
    (fields u raw table origin rank idx).map Prod.fst = registers := rfl

def code : Code .standard 40 :=
  RAMRegisterHeader.stream cursor limit one registers (RawTrialRecord.code.rename bank)

noncomputable def Index.offset {bs : List (SelectionBlock m)} (idx : Index bs) : ℕ :=
  idx.depth.val * depthCapacity m + (idx.candidate.val * termCount bs idx.depth + idx.term.val)

private theorem Index.withinDepth {bs : List (SelectionBlock m)} (idx : Index bs) :
    idx.candidate.val * termCount bs idx.depth + idx.term.val < letters * termCount bs idx.depth := by
  have hc := Nat.mul_le_mul_right (termCount bs idx.depth) idx.candidate.isLt
  have ht := idx.term.isLt
  rw [Nat.succ_mul] at hc
  omega

private theorem Index.offset_lt {bs : List (SelectionBlock m)}
    (hcap : ∀ j : Fin m, termCount bs j * letters ≤ depthCapacity m) (idx : Index bs) :
    idx.offset < m * depthCapacity m := by
  have hc := Nat.mul_le_mul_right (depthCapacity m) idx.depth.isLt
  have hcap' : letters * termCount bs idx.depth ≤ depthCapacity m :=
    (Nat.mul_comm ..).le.trans (hcap idx.depth)
  have ht := idx.withinDepth.trans_le hcap'
  rw [Nat.succ_mul] at hc
  unfold offset
  omega

private theorem offset_injective {bs : List (SelectionBlock m)}
    (hcap : ∀ j : Fin m, termCount bs j * letters ≤ depthCapacity m) :
    Function.Injective (Index.offset (bs := bs)) := by
  intro a b h
  obtain ⟨a, i, k⟩ := a
  obtain ⟨b, j, l⟩ := b
  have ha := (Index.withinDepth (bs := bs) ⟨a, i, k⟩).trans_le
    ((Nat.mul_comm letters (termCount bs a)).le.trans (hcap a))
  have hb := (Index.withinDepth (bs := bs) ⟨b, j, l⟩).trans_le
    ((Nat.mul_comm letters (termCount bs b)).le.trans (hcap b))
  change a.val * depthCapacity m + (i.val * termCount bs a + k.val) =
    b.val * depthCapacity m + (j.val * termCount bs b + l.val) at h
  have he := split_index (base := depthCapacity m) ha hb h
  have hab : a = b := Fin.ext he.1
  have hlast := he.2
  subst b
  have h' := split_index (base := termCount bs a) k.isLt l.isLt hlast
  have hij : i = j := Fin.ext h'.1
  have hkl : k = l := Fin.ext h'.2
  cases hij
  cases hkl
  rfl

theorem termAddr {bs : List (SelectionBlock m)} (idx : Index bs) (origin : ℕ)
    (rank : EvenWires ≃ Fin letters) :
    (layout origin rank).termPtr bs idx.depth idx.candidate idx.term.val =
      termStart origin m + 4 * idx.offset := by
  unfold Layout.termPtr DepthSelection.termBase layout Index.offset
  ring

theorem selectorAddr {bs : List (SelectionBlock m)} (idx : Index bs) (origin : ℕ)
    (rank : EvenWires ≃ Fin letters) :
    (layout origin rank).selectorPtr bs idx.depth idx.candidate idx.term.val =
      selectorStart origin m + 2 * idx.offset := by
  unfold Layout.selectorPtr DepthSelection.selectorBase layout Index.offset
  ring

private theorem region {bs : List (SelectionBlock m)}
    (hcap : ∀ j : Fin m, termCount bs j * letters ≤ depthCapacity m) (idx : Index bs)
    (origin : ℕ) (rank : EvenWires ≃ Fin letters) :
    let l := layout origin rank
    let p := l.termPtr bs idx.depth idx.candidate idx.term.val
    let s := l.selectorPtr bs idx.depth idx.candidate idx.term.val
    selectorStart origin m ≤ s ∧ s + 2 ≤ termStart origin m ∧
      termStart origin m ≤ p ∧ p + 4 ≤ wordLimit origin m := by
  simp only [termAddr, selectorAddr]
  have ho := idx.offset_lt hcap
  have hs : termStart origin m = selectorStart origin m + 2 * (m * depthCapacity m) := by
    unfold termStart; ring
  have hlim : termStart origin m + 4 * (m * depthCapacity m) + 4 ≤ wordLimit origin m := by
    unfold wordLimit
    have he : 4 * (m * depthCapacity m) = m * (4 * depthCapacity m) := by ring
    rw [he]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ m)) _) _
  omega

def fieldsHold (mem : ℕ → ℕ) (u : ℕ) (scramble : List (Move m)) (origin : ℕ)
    (rank : EvenWires ≃ Fin letters) {bs : List (SelectionBlock m)} (idx : Index bs) : Prop :=
  let l := layout origin rank
  let ec := (trialList bs idx.depth).get idx.term
  let t := ec.1.trial u scramble idx.depth (fun _ => none) (rank.symm idx.candidate) ec.2
  let p := l.termPtr bs idx.depth idx.candidate idx.term.val
  let s := l.selectorPtr bs idx.depth idx.candidate idx.term.val
  mem p = l.cache ec ∧ mem (p + 1) = t.divisor ∧ mem (p + 2) = t.factor ∧
    mem (p + 3) = weight (11440 * u) ec.1.rows.card (substripLimit ec.1.stage u) ∧
    mem s = l.choiceFor idx.depth ec.1 idx.candidate ∧ mem (s + 1) = (rank ec.2).val

private theorem disjoint_slot {base stride old idx a : ℕ} (hne : old ≠ idx) (ha : a < stride) :
    base + stride * old + a < base + stride * idx ∨
      base + stride * idx + stride ≤ base + stride * old + a := by
  rcases lt_or_gt_of_ne hne with h | h
  · left
    have hb := Nat.mul_le_mul_left stride h
    rw [Nat.mul_succ] at hb
    omega
  · right
    have hb := Nat.mul_le_mul_left stride h
    rw [Nat.mul_succ] at hb
    omega

private theorem fieldsHold_frame {bs : List (SelectionBlock m)}
    (hcap : ∀ j : Fin m, termCount bs j * letters ≤ depthCapacity m)
    {mem mem' : ℕ → ℕ} (u : ℕ) (scramble : List (Move m)) (origin : ℕ)
    (rank : EvenWires ≃ Fin letters) (idx old : Index bs) (hne : old ≠ idx)
    (hframe : ∀ a,
      let l := layout origin rank
      let p := l.termPtr bs idx.depth idx.candidate idx.term.val
      let s := l.selectorPtr bs idx.depth idx.candidate idx.term.val
      (a < p ∨ p + 4 ≤ a) → (a < s ∨ s + 2 ≤ a) → mem' a = mem a)
    (h : fieldsHold mem u scramble origin rank old) : fieldsHold mem' u scramble origin rank old := by
  have ho : old.offset ≠ idx.offset := fun he => hne (offset_injective hcap (a₁ := old) (a₂ := idx) he)
  have h₁ := region hcap idx origin rank
  have h₂ := region hcap old origin rank
  simp only [termAddr idx origin rank, selectorAddr idx origin rank] at hframe h₁
  simp only [termAddr old origin rank, selectorAddr old origin rank] at h₂
  have hp (a : ℕ) (ha : a < 4) :
      mem' (termStart origin m + 4 * old.offset + a) = mem (termStart origin m + 4 * old.offset + a) :=
    hframe _ (disjoint_slot ho ha)
      (.inr (h₁.2.1.trans (h₂.2.2.1.trans (Nat.le_add_right ..))))
  have hs (a : ℕ) (ha : a < 2) :
      mem' (selectorStart origin m + 2 * old.offset + a) = mem (selectorStart origin m + 2 * old.offset + a) :=
    hframe _ (.inl (lt_of_lt_of_le (Nat.add_lt_add_left ha _) (h₂.2.1.trans h₁.2.2.1)))
      (disjoint_slot ho ha)
  let l := layout (m := m) origin rank
  let p := l.termPtr bs old.depth old.candidate old.term.val
  let s := l.selectorPtr bs old.depth old.candidate old.term.val
  have hp' (a : ℕ) (ha : a < 4) : mem' (p + a) = mem (p + a) := by
    change mem' ((layout origin rank).termPtr bs old.depth old.candidate old.term.val + a) = _
    simpa only [p, l, termAddr old origin rank] using hp a ha
  have hs' (a : ℕ) (ha : a < 2) : mem' (s + a) = mem (s + a) := by
    simpa only [s, l, selectorAddr old origin rank] using hs a ha
  obtain ⟨h₀, h₁', h₂', h₃, h₄, h₅⟩ := h
  exact ⟨(hp' 0 (by decide)).trans h₀, (hp' 1 (by decide)).trans h₁',
    (hp' 2 (by decide)).trans h₂', (hp' 3 (by decide)).trans h₃,
    (hs' 0 (by decide)).trans h₄, (hs' 1 (by decide)).trans h₅⟩

private theorem stage_sparse {u W : ℕ} (D : Finset (Fin m)) {e : Entry m}
    (he : e ∈ entries (gridSelection u W D)) : e.stage = 0 ∨ e.stage = 1 ∨ e.stage = 31 := by
  obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp he
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
  obtain ⟨p, _, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨i, hi, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
  exact (mem_sparseStages i).mp hi

set_option maxHeartbeats 800000 in
theorem exec_step {u W w raw table origin : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (rank : EvenWires ≃ Fin letters) (scramble : List (Move m))
    (idx : Index (gridSelection u W D)) (x : Data 40)
    (hvals : ∀ p ∈ fields u raw table origin rank idx, x.regs p.1 = p.2)
    (hcolors : CenterPlanRAM.InputColors raw (execute scramble solved) x.mem)
    (htable : ∀ j < OrbitLookup.tableLength, x.mem (table + j) = OrbitLookup.table rank.symm j)
    (hraw : Fits w (raw + 24 * (m * m))) (hlookup : Fits w (table + OrbitLookup.tableLength))
    (hsize : Fits w (6 ^ 24)) (hmask : Fits w (2 ^ 61)) (hf : Fits w (wordLimit origin m)) :
    ∃ y, ExecWithin w (RawTrialRecord.code.rename bank) x y 199 ∧
      fieldsHold y.mem u scramble origin rank idx ∧
      (∀ a,
        let l := layout origin rank
        let p := l.termPtr (gridSelection u W D) idx.depth idx.candidate idx.term.val
        let s := l.selectorPtr (gridSelection u W D) idx.depth idx.candidate idx.term.val
        (a < p ∨ p + 4 ≤ a) → (a < s ∨ s + 2 ≤ a) → y.mem a = x.mem a) ∧
      y.regs cursor = x.regs cursor ∧ y.regs limit = x.regs limit ∧ y.regs one = x.regs one := by
  let bs := gridSelection u W D
  let j := idx.depth
  let i := idx.candidate
  let ec := (trialList bs j).get idx.term
  let e := ec.1
  let c := rank ec.2
  let l := layout (m := m) origin rank
  let p := l.termPtr bs j i idx.term.val
  let s := l.selectorPtr bs j i idx.term.val
  let ptr := l.cache (e, rank.symm c)
  let pick := l.choiceFor j e i
  let addr := raw + 24 * (e.column.val * m + j.val)
  let fs := fields u raw table origin rank idx
  have f (k : Fin 25) : x.regs fs[k.val].1 = fs[k.val].2 :=
    hvals _ (List.getElem_mem (by exact k.isLt))
  have hp : RawOrbitRAM.PackRegisters ((x.comap bank).comap RawTrialRecord.orbitBank) addr :=
    ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩
  have hl : RawOrbitRAM.LookupRegisters ((x.comap bank).comap RawTrialRecord.orbitBank)
      (decide (j < e.column)) c i table := ⟨f 6, f 7, f 8, f 9, f 10, f 11⟩
  have hr : TrialRecordRegisters e u p s ptr pick j c ((x.comap bank).comap RawTrialRecord.recordBank) :=
    ⟨f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24⟩
  have hstage := stage_sparse D (get_trial_entry bs j idx.term)
  have hreg := region (terms_fit_capacity hu D) idx origin rank
  have hs : s + 2 ≤ p := hreg.2.1.trans hreg.2.2.1
  have hv := layout_valid (W := W) hu D rank hf
  have hlo : l.selectors j ≤ s := by unfold s Layout.selectorPtr DepthSelection.selectorBase; omega
  have hbelow : ptr < s := (hv.cacheBelow j _).trans_le hlo
  have hpick : pick < s := (Layout.choiceFor_lt (l := l) hv j e i).trans_le hlo
  obtain ⟨y, hy, ⟨hptr, hd, hfactor, hw, hsel, hcr, _, _, hframe⟩, hyRegs⟩ :=
    ExecWithin.rename_post bank_injective
      (RawTrialRecord.exec_cell e scramble j (fun _ => none) rank i c (x.comap bank) hstage
        hcolors hp hl htable hraw hsize hlookup hmask hr (hf.of_le hreg.2.2.2) hs hbelow hpick)
  have hval : fieldsHold y.mem u scramble origin rank idx := by
    have he : rank.symm c = ec.2 := rank.symm_apply_apply _
    change y.mem p = l.cache (e, rank.symm c) at hptr
    rw [he] at hptr hd hfactor
    exact ⟨hptr, hd, hfactor, hw, hsel, hcr⟩
  have hregs (r : Fin 40) (hr : 37 ≤ r.val) : y.regs r = x.regs r := by
    apply hyRegs
    intro k he
    have hh := congrArg Fin.val he
    change k.val = r.val at hh
    have hk := k.isLt
    omega
  exact ⟨y, hy, hval, hframe, hregs _ (by decide), hregs _ (by decide), hregs _ (by decide)⟩

def initTime (m : ℕ) : ℕ := 1512 * letters ^ 2 * m ^ 2 + 2

def Frame (origin m : ℕ) (initial final : ℕ → ℕ) : Prop :=
  ∀ a, a < selectorStart origin m ∨ wordLimit origin m ≤ a → final a = initial a

/-- Install every trial in quadratic time. The read-only descriptors depend
on the geometry and enumeration of the fixed alphabet. -/
theorem exec {u W w raw table origin desc : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (rank : EvenWires ≃ Fin letters) (scramble : List (Move m)) (x : Data 40)
    (hc : x.regs cursor = desc)
    (hn : x.regs limit = desc + (indices (gridSelection u W D)).length * registers.length)
    (h1 : x.regs one = 1)
    (hcolors : CenterPlanRAM.InputColors raw (execute scramble solved) x.mem)
    (htable : ∀ j < OrbitLookup.tableLength, x.mem (table + j) = OrbitLookup.table rank.symm j)
    (hdesc : ∀ k : Fin (indices (gridSelection u W D)).length,
      Block.HoldsList (desc + k.val * registers.length)
        ((fields u raw table origin rank ((indices (gridSelection u W D)).get k)).map Prod.snd) x.mem)
    (hraw : raw + 24 * (m * m) ≤ selectorStart origin m)
    (hlookup : table + OrbitLookup.tableLength ≤ selectorStart origin m)
    (hdescEnd : desc + (indices (gridSelection u W D)).length * registers.length ≤ selectorStart origin m)
    (hsize : Fits w (6 ^ 24)) (hmask : Fits w (2 ^ 61)) (hf : Fits w (wordLimit origin m)) :
    ∃ y, ExecWithin w code x y (initTime m) ∧
      (∀ j : Fin m, (layout origin rank).StaticWords (gridSelection u W D) y.mem u scramble rank j) ∧
      Frame origin m x.mem y.mem := by
  let bs := gridSelection u W D
  let ks := indices bs
  let n := ks.length
  let descriptor (k : Fin n) := fields u raw table origin rank (ks.get k)
  let P (k : ℕ) (z : Data 40) : Prop :=
    (∀ idx ∈ ks.take k, fieldsHold z.mem u scramble origin rank idx) ∧ Frame origin m x.mem z.mem
  have hsel : selectorStart origin m ≤ wordLimit origin m := by
    unfold wordLimit termStart
    omega
  have hdesc' (k : Fin n) (z : Data 40) (hz : P k.val z) :
      Block.HoldsList (desc + k.val * registers.length) ((descriptor k).map Prod.snd) z.mem := by
    apply (hdesc k).frame
    intro a _ ha
    apply hz.2 a
    left
    have hl : k.val + 1 ≤ n := k.isLt
    have hh := Nat.mul_le_mul_right registers.length hl
    have hlen : ((descriptor k).map Prod.snd).length = registers.length := by
      rw [List.length_map, ← fields_registers u raw table origin rank (ks.get k), List.length_map]
    change a < desc + k.val * registers.length + ((descriptor k).map Prod.snd).length at ha
    rw [hlen] at ha
    have he : desc + k.val * registers.length + registers.length ≤ desc + n * registers.length := by
      rw [Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left hh _
    exact (ha.trans_le he).trans_le hdescEnd
  have hcap := terms_fit_capacity (W := W) hu D
  have hbody (k : Fin n) (z a : Data 40) (hz : P k.val z) (ham : a.mem = z.mem)
      (hv : ∀ p ∈ descriptor k, a.regs p.1 = p.2) :
      ∃ y, ExecWithin w (RawTrialRecord.code.rename bank) a y 199 ∧ P (k.val + 1) y ∧
        y.regs cursor = a.regs cursor ∧ y.regs limit = a.regs limit ∧ y.regs one = a.regs one := by
    let idx := ks.get k
    have hcol : CenterPlanRAM.InputColors raw (execute scramble solved) a.mem := by
      intro p hp j
      rw [ham, hz.2 _ (.inl (by
        have h := Nat.mul_le_mul_left 24 (show p + 1 ≤ m * m from hp)
        rw [Nat.mul_succ] at h
        have := j.isLt
        omega))]
      exact hcolors p hp j
    have htab (j : ℕ) (hj : j < OrbitLookup.tableLength) : a.mem (table + j) = OrbitLookup.table rank.symm j := by
      rw [ham, hz.2 _ (.inl (by omega)), htable _ hj]
    obtain ⟨y, hy, hval, hframe, hcur, hlim, hone⟩ := exec_step hu D rank scramble idx a hv hcol htab
      (hf.of_le (hraw.trans hsel)) (hf.of_le (hlookup.trans hsel)) hsize hmask hf
    refine ⟨y, hy, ⟨?_, ?_⟩, hcur, hlim, hone⟩
    · intro old hold
      by_cases he : old = idx
      · exact he.symm ▸ hval
      · have hp : ks.take (k.val + 1) = ks.take k.val ++ [idx] := by
          rw [List.take_add, List.drop_eq_getElem_cons k.isLt, List.take_succ_cons, List.take_zero]
          rfl
        rw [hp, List.mem_append, List.mem_singleton] at hold
        apply fieldsHold_frame hcap u scramble origin rank idx old he hframe
        rw [ham]
        exact hz.1 old (hold.resolve_right he)
    · intro addr ha
      obtain ⟨h₀, h₁, h₂, h₃⟩ := region hcap idx origin rank
      exact (hframe addr (by omega) (by omega)).trans ((congrFun ham addr).trans (hz.2 addr ha))
  let remaining (k : ℕ) := 252 * (n - k)
  have htime (k : ℕ) (hk : k < n) :
      2 * registers.length + 3 + 199 + remaining (k + 1) ≤ remaining k := by
    change 252 + 252 * (n - (k + 1)) ≤ 252 * (n - k)
    omega
  obtain ⟨y, hy, hP, hF⟩ := RAMRegisterHeader.exec_stream (w := w)
    cursor limit one registers (RawTrialRecord.code.rename bank) descriptor P (fun _ => 199) remaining x
    (by decide) (by decide) (by decide) (fun k => fields_registers u raw table origin rank (ks.get k))
    (by decide) (hf.of_le (hdescEnd.trans hsel)) htime hdesc'
    (fun k z a hz hm _ _ _ _ hv => hbody k z a hz hm hv) (by decide) (by decide)
    ⟨fun _ hi => (List.not_mem_nil hi).elim, fun _ _ => rfl⟩ hc hn h1
  have hbound : remaining 0 + 2 ≤ initTime m := by
    have hl := indices_length_le (W := W) hu D
    change 252 * (n - 0) + 2 ≤ 1512 * letters ^ 2 * m ^ 2 + 2
    rw [Nat.sub_zero]
    exact Nat.add_le_add_right ((Nat.mul_le_mul_left 252 hl).trans_eq (by ring)) _
  refine ⟨y, hy.mono hbound, ?_, hF⟩
  intro j i k
  let idx : Index bs := ⟨j, i, k⟩
  exact hP idx (by rw [show ks.take n = ks from List.take_length]; exact mem_indices idx)

end Rubik.Cube.Slotnet61.IntegerScores.DepthPass.SelectorInit
