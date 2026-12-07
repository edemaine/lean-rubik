module

public import Rubik.Slotnet61LookaheadTrialRecord
public import Rubik.Slotnet61LookaheadSelectorLayout
public import Rubik.Slotnet61SelectorInit
import all Rubik.Slotnet61SelectorInit
import Mathlib.Tactic

/-! Prepare the lookahead selector's trial buffers from geometry and the
fixed rare-bit lookup table. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.SelectorInit

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass SelectorLayout
open DepthPass.SelectorInit (Index indices mem_indices registers cursor limit one bank bank_injective
  packReg lookupReg recordReg disjoint_slot)

variable {m : ℕ}

attribute [local irreducible] letters

theorem terms_fit_capacity {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) (j : Fin m) :
    termCount (Lookahead.blocks u W D) j * letters ≤ SelectorLayout.depthCapacity m := by
  rw [termCount, trialList_length]
  calc
    _ ≤ letters * (122 * m) * letters :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Scores.adjacent_length_le hu D j))
    _ = _ := by unfold SelectorLayout.depthCapacity; ring

private theorem sum_constant {α : Type*} (xs : List α) (n : ℕ) :
    (xs.map fun _ => n).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul,
      Nat.add_comm]

theorem indices_length_le {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) :
    (indices (Lookahead.blocks u W D)).length ≤ 122 * letters ^ 2 * m ^ 2 := by
  rw [indices, List.length_flatMap]
  calc
    _ ≤ ((List.finRange m).map fun _ => SelectorLayout.depthCapacity m).sum := by
      apply List.sum_le_sum
      intro j _
      rw [List.length_flatMap]
      simp only [List.length_map, List.length_finRange, sum_constant]
      rw [Nat.mul_comm letters]
      exact terms_fit_capacity hu D j
    _ = _ := by
      rw [sum_constant, List.length_finRange]
      unfold SelectorLayout.depthCapacity
      ring

noncomputable def fields {bs : List (SelectionBlock m)} (u raw table origin : ℕ)
    (rank : EvenWires ≃ Fin letters) (idx : Index bs) : List (Fin 40 × ℕ) :=
  let l := SelectorLayout.layout (m := m) origin rank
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
    (recordReg ColumnTrialRecordRAM.weight, Scores.weight u e.rows.card (blockLimit e.stage u)),
    (recordReg ColumnTrialRecordRAM.stage, e.stage.val), (recordReg ColumnTrialRecordRAM.unset, Scores.unset e.stage),
    (recordReg ColumnTrialRecordRAM.on, Scores.on), (recordReg ColumnTrialRecordRAM.off, Scores.den),
    (recordReg ColumnTrialRecordRAM.one, 1), (recordReg ColumnTrialRecordRAM.two, 2)]

theorem fields_registers {bs : List (SelectionBlock m)} (u raw table origin : ℕ)
    (rank : EvenWires ≃ Fin letters) (idx : Index bs) :
    (fields u raw table origin rank idx).map Prod.fst = registers := rfl

noncomputable def offset {bs : List (SelectionBlock m)} (idx : Index bs) : ℕ :=
  idx.depth.val * SelectorLayout.depthCapacity m + (idx.candidate.val * termCount bs idx.depth + idx.term.val)

private theorem Index.withinDepth {bs : List (SelectionBlock m)} (idx : Index bs) :
    idx.candidate.val * termCount bs idx.depth + idx.term.val < letters * termCount bs idx.depth := by
  have hc := Nat.mul_le_mul_right (termCount bs idx.depth) idx.candidate.isLt
  have ht := idx.term.isLt
  rw [Nat.succ_mul] at hc
  omega

private theorem offset_lt {bs : List (SelectionBlock m)}
    (hcap : ∀ j : Fin m, termCount bs j * letters ≤ SelectorLayout.depthCapacity m) (idx : Index bs) :
    offset idx < m * SelectorLayout.depthCapacity m := by
  have hc := Nat.mul_le_mul_right (SelectorLayout.depthCapacity m) idx.depth.isLt
  have hcap' : letters * termCount bs idx.depth ≤ SelectorLayout.depthCapacity m :=
    (Nat.mul_comm ..).le.trans (hcap idx.depth)
  have ht := idx.withinDepth.trans_le hcap'
  rw [Nat.succ_mul] at hc
  unfold offset
  omega

private theorem offset_injective {bs : List (SelectionBlock m)}
    (hcap : ∀ j : Fin m, termCount bs j * letters ≤ SelectorLayout.depthCapacity m) :
    Function.Injective (offset (bs := bs)) := by
  intro a b h
  obtain ⟨a, i, k⟩ := a
  obtain ⟨b, j, l⟩ := b
  have ha := (Index.withinDepth (bs := bs) ⟨a, i, k⟩).trans_le
    ((Nat.mul_comm letters (termCount bs a)).le.trans (hcap a))
  have hb := (Index.withinDepth (bs := bs) ⟨b, j, l⟩).trans_le
    ((Nat.mul_comm letters (termCount bs b)).le.trans (hcap b))
  change a.val * SelectorLayout.depthCapacity m + (i.val * termCount bs a + k.val) =
    b.val * SelectorLayout.depthCapacity m + (j.val * termCount bs b + l.val) at h
  have he := split_index (base := SelectorLayout.depthCapacity m) ha hb h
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
    (SelectorLayout.layout origin rank).termPtr bs idx.depth idx.candidate idx.term.val =
      SelectorLayout.termStart origin m + 4 * offset idx := by
  unfold Layout.termPtr DepthSelection.termBase SelectorLayout.layout offset
  ring

theorem selectorAddr {bs : List (SelectionBlock m)} (idx : Index bs) (origin : ℕ)
    (rank : EvenWires ≃ Fin letters) :
    (SelectorLayout.layout origin rank).selectorPtr bs idx.depth idx.candidate idx.term.val =
      DepthPass.selectorStart origin m + 2 * offset idx := by
  unfold Layout.selectorPtr DepthSelection.selectorBase SelectorLayout.layout offset
  ring

private theorem region {bs : List (SelectionBlock m)}
    (hcap : ∀ j : Fin m, termCount bs j * letters ≤ SelectorLayout.depthCapacity m) (idx : Index bs)
    (origin : ℕ) (rank : EvenWires ≃ Fin letters) :
    let l := SelectorLayout.layout origin rank
    let p := l.termPtr bs idx.depth idx.candidate idx.term.val
    let s := l.selectorPtr bs idx.depth idx.candidate idx.term.val
    DepthPass.selectorStart origin m ≤ s ∧ s + 2 ≤ SelectorLayout.termStart origin m ∧
      SelectorLayout.termStart origin m ≤ p ∧ p + 4 ≤ SelectorLayout.wordLimit origin m := by
  simp only [termAddr, selectorAddr]
  have ho := offset_lt hcap idx
  have hs : SelectorLayout.termStart origin m = DepthPass.selectorStart origin m + 2 * (m * SelectorLayout.depthCapacity m) := by
    unfold SelectorLayout.termStart; ring
  have hlim : SelectorLayout.termStart origin m + 4 * (m * SelectorLayout.depthCapacity m) + 4 ≤ SelectorLayout.wordLimit origin m := by
    unfold SelectorLayout.wordLimit
    have he : 4 * (m * SelectorLayout.depthCapacity m) = m * (4 * SelectorLayout.depthCapacity m) := by ring
    rw [he]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ m)) _) _
  omega

def fieldsHold (mem : ℕ → ℕ) (u : ℕ) (policy : RoutingPolicy) (scramble : List (Move m)) (origin : ℕ)
    (rank : EvenWires ≃ Fin letters) {bs : List (SelectionBlock m)} (idx : Index bs) : Prop :=
  let l := SelectorLayout.layout origin rank
  let ec := (trialList bs idx.depth).get idx.term
  let t := Scores.trial ec.1 policy u scramble idx.depth (fun _ => none) (rank.symm idx.candidate) ec.2
  let p := l.termPtr bs idx.depth idx.candidate idx.term.val
  let s := l.selectorPtr bs idx.depth idx.candidate idx.term.val
  mem p = l.cache ec ∧ mem (p + 1) = t.divisor ∧ mem (p + 2) = t.factor ∧
    mem (p + 3) = Scores.weight u ec.1.rows.card (blockLimit ec.1.stage u) ∧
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
    (hcap : ∀ j : Fin m, termCount bs j * letters ≤ SelectorLayout.depthCapacity m)
    {mem mem' : ℕ → ℕ} (u : ℕ) (policy : RoutingPolicy) (scramble : List (Move m)) (origin : ℕ)
    (rank : EvenWires ≃ Fin letters) (idx old : Index bs) (hne : old ≠ idx)
    (hframe : ∀ a,
      let l := SelectorLayout.layout origin rank
      let p := l.termPtr bs idx.depth idx.candidate idx.term.val
      let s := l.selectorPtr bs idx.depth idx.candidate idx.term.val
      (a < p ∨ p + 4 ≤ a) → (a < s ∨ s + 2 ≤ a) → mem' a = mem a)
    (h : fieldsHold mem u policy scramble origin rank old) : fieldsHold mem' u policy scramble origin rank old := by
  have ho : offset old ≠ offset idx := fun he => hne (offset_injective hcap (a₁ := old) (a₂ := idx) he)
  have h₁ := region hcap idx origin rank
  have h₂ := region hcap old origin rank
  simp only [termAddr idx origin rank, selectorAddr idx origin rank] at hframe h₁
  simp only [termAddr old origin rank, selectorAddr old origin rank] at h₂
  have hp (a : ℕ) (ha : a < 4) :
      mem' (SelectorLayout.termStart origin m + 4 * offset old + a) = mem (SelectorLayout.termStart origin m + 4 * offset old + a) :=
    hframe _ (disjoint_slot ho ha)
      (.inr (h₁.2.1.trans (h₂.2.2.1.trans (Nat.le_add_right ..))))
  have hs (a : ℕ) (ha : a < 2) :
      mem' (DepthPass.selectorStart origin m + 2 * offset old + a) = mem (DepthPass.selectorStart origin m + 2 * offset old + a) :=
    hframe _ (.inl (lt_of_lt_of_le (Nat.add_lt_add_left ha _) (h₂.2.1.trans h₁.2.2.1)))
      (disjoint_slot ho ha)
  let l := SelectorLayout.layout (m := m) origin rank
  let p := l.termPtr bs old.depth old.candidate old.term.val
  let s := l.selectorPtr bs old.depth old.candidate old.term.val
  have hp' (a : ℕ) (ha : a < 4) : mem' (p + a) = mem (p + a) := by
    change mem' ((SelectorLayout.layout origin rank).termPtr bs old.depth old.candidate old.term.val + a) = _
    simpa only [p, l, termAddr old origin rank] using hp a ha
  have hs' (a : ℕ) (ha : a < 2) : mem' (s + a) = mem (s + a) := by
    simpa only [s, l, selectorAddr old origin rank] using hs a ha
  obtain ⟨h₀, h₁', h₂', h₃, h₄, h₅⟩ := h
  exact ⟨(hp' 0 (by decide)).trans h₀, (hp' 1 (by decide)).trans h₁',
    (hp' 2 (by decide)).trans h₂', (hp' 3 (by decide)).trans h₃,
    (hs' 0 (by decide)).trans h₄, (hs' 1 (by decide)).trans h₅⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
theorem exec_step {u W w raw table origin : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (rank : EvenWires ≃ Fin letters) (policy : RoutingPolicy) (scramble : List (Move m))
    (idx : Index (Lookahead.blocks u W D)) (x : Data 40)
    (hvals : ∀ p ∈ fields u raw table origin rank idx, x.regs p.1 = p.2)
    (hcolors : CenterPlanRAM.InputColors raw (execute scramble solved) x.mem)
    (htable : ∀ j < OrbitLookup.tableLength, x.mem (table + j) = TrialRecord.table policy rank.symm j)
    (hraw : Fits w (raw + 24 * (m * m))) (hlookup : Fits w (table + OrbitLookup.tableLength))
    (hsize : Fits w (6 ^ 24)) (hmask : Fits w (2 ^ 61)) (hf : Fits w (SelectorLayout.wordLimit origin m)) :
    ∃ y, ExecWithin w (RawTrialRecord.code.rename bank) x y 199 ∧
      fieldsHold y.mem u policy scramble origin rank idx ∧
      (∀ a,
        let l := SelectorLayout.layout origin rank
        let p := l.termPtr (Lookahead.blocks u W D) idx.depth idx.candidate idx.term.val
        let s := l.selectorPtr (Lookahead.blocks u W D) idx.depth idx.candidate idx.term.val
        (a < p ∨ p + 4 ≤ a) → (a < s ∨ s + 2 ≤ a) → y.mem a = x.mem a) ∧
      y.regs cursor = x.regs cursor ∧ y.regs limit = x.regs limit ∧ y.regs one = x.regs one := by
  let bs := Lookahead.blocks u W D
  let j := idx.depth
  let i := idx.candidate
  let ec := (trialList bs j).get idx.term
  let e := ec.1
  let c := rank ec.2
  let l := SelectorLayout.layout (m := m) origin rank
  let p := l.termPtr bs j i idx.term.val
  let s := l.selectorPtr bs j i idx.term.val
  let ptr := l.cache (e, rank.symm c)
  let pick := l.choiceFor j e i
  let addr := raw + 24 * (e.column.val * m + j.val)
  let fs := fields u raw table origin rank idx
  have hn : fs.length = 25 := rfl
  have hk (k : Fin 25) : k.val < fs.length := hn.symm ▸ k.isLt
  have f (k : Fin 25) : x.regs (fs[k.val]'(hk k)).1 = (fs[k.val]'(hk k)).2 :=
    hvals _ (List.getElem_mem (hk k))
  have hp : RawOrbitRAM.PackRegisters ((x.comap bank).comap RawTrialRecord.orbitBank) addr :=
    ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩
  have hl : RawOrbitRAM.LookupRegisters ((x.comap bank).comap RawTrialRecord.orbitBank)
      (decide (j < e.column)) c i table := ⟨f 6, f 7, f 8, f 9, f 10, f 11⟩
  have hr : TrialRecord.Registers e u p s ptr pick j c ((x.comap bank).comap RawTrialRecord.recordBank) :=
    ⟨f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24⟩
  have hreg := region (terms_fit_capacity hu D) idx origin rank
  have hs : s + 2 ≤ p := hreg.2.1.trans hreg.2.2.1
  obtain ⟨y, hy, ⟨hptr, hd, hfactor, hw, hsel, hcr, hframe⟩, hyRegs⟩ :=
    ExecWithin.rename_post bank_injective
      (TrialRecord.exec_cell e policy scramble j rank i c (x.comap bank)
        hcolors hp hl htable hraw hsize hlookup hmask hr (hf.of_le hreg.2.2.2) hs)
  have hval : fieldsHold y.mem u policy scramble origin rank idx := by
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

def initTime (m : ℕ) : ℕ := 30744 * letters ^ 2 * m ^ 2 + 2

def Frame (origin m : ℕ) (initial final : ℕ → ℕ) : Prop :=
  ∀ a, a < DepthPass.selectorStart origin m ∨ SelectorLayout.wordLimit origin m ≤ a → final a = initial a

/-- Install every trial in quadratic time. The read-only descriptors depend
on the geometry and enumeration of the fixed alphabet. -/
theorem exec {u W w raw table origin desc : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (rank : EvenWires ≃ Fin letters) (policy : RoutingPolicy) (scramble : List (Move m)) (x : Data 40)
    (hc : x.regs cursor = desc)
    (hn : x.regs limit = desc + (indices (Lookahead.blocks u W D)).length * registers.length)
    (h1 : x.regs one = 1)
    (hcolors : CenterPlanRAM.InputColors raw (execute scramble solved) x.mem)
    (htable : ∀ j < OrbitLookup.tableLength, x.mem (table + j) = TrialRecord.table policy rank.symm j)
    (hdesc : ∀ k : Fin (indices (Lookahead.blocks u W D)).length,
      Block.HoldsList (desc + k.val * registers.length)
        ((fields u raw table origin rank ((indices (Lookahead.blocks u W D)).get k)).map Prod.snd) x.mem)
    (hraw : raw + 24 * (m * m) ≤ DepthPass.selectorStart origin m)
    (hlookup : table + OrbitLookup.tableLength ≤ DepthPass.selectorStart origin m)
    (hdescEnd : desc + (indices (Lookahead.blocks u W D)).length * registers.length ≤ DepthPass.selectorStart origin m)
    (hsize : Fits w (6 ^ 24)) (hmask : Fits w (2 ^ 61)) (hf : Fits w (SelectorLayout.wordLimit origin m)) :
    ∃ y, ExecWithin w DepthPass.SelectorInit.code x y (initTime m) ∧
      (∀ j : Fin m, Sweep.StaticWords (SelectorLayout.layout origin rank) (Lookahead.blocks u W D) y.mem u policy scramble rank j) ∧
      Frame origin m x.mem y.mem := by
  let bs := Lookahead.blocks u W D
  let ks := indices bs
  let n := ks.length
  let descriptor (k : Fin n) := fields u raw table origin rank (ks.get k)
  let P (k : ℕ) (z : Data 40) : Prop :=
    (∀ idx ∈ ks.take k, fieldsHold z.mem u policy scramble origin rank idx) ∧ Frame origin m x.mem z.mem
  have hsel : DepthPass.selectorStart origin m ≤ SelectorLayout.wordLimit origin m := by
    unfold SelectorLayout.wordLimit SelectorLayout.termStart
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
    have htab (j : ℕ) (hj : j < OrbitLookup.tableLength) : a.mem (table + j) = TrialRecord.table policy rank.symm j := by
      rw [ham, hz.2 _ (.inl (by omega)), htable _ hj]
    obtain ⟨y, hy, hval, hframe, hcur, hlim, hone⟩ := exec_step hu D rank policy scramble idx a hv hcol htab
      (hf.of_le (hraw.trans hsel)) (hf.of_le (hlookup.trans hsel)) hsize hmask hf
    refine ⟨y, hy, ⟨?_, ?_⟩, hcur, hlim, hone⟩
    · intro old hold
      by_cases he : old = idx
      · exact he.symm ▸ hval
      · have hp : ks.take (k.val + 1) = ks.take k.val ++ [idx] := by
          rw [List.take_add, List.drop_eq_getElem_cons k.isLt, List.take_succ_cons, List.take_zero]
          rfl
        rw [hp, List.mem_append, List.mem_singleton] at hold
        apply fieldsHold_frame hcap u policy scramble origin rank idx old he hframe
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
    change 252 * (n - 0) + 2 ≤ 30744 * letters ^ 2 * m ^ 2 + 2
    rw [Nat.sub_zero]
    exact Nat.add_le_add_right ((Nat.mul_le_mul_left 252 hl).trans_eq (by ring)) _
  refine ⟨y, hy.mono hbound, ?_, hF⟩
  intro j i k
  let idx : Index bs := ⟨j, i, k⟩
  exact hP idx (by rw [show ks.take n = ks from List.take_length]; exact mem_indices idx)

end Rubik.Cube.Slotnet61.Lookahead.SelectorInit
