module

public import Rubik.StridedLookupRAM
public import Rubik.FlatTernaryRoutePassRAM
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Transpose the packed column labels into the row-major Boolean inputs
of the three grouped emitters. Two slots per row distinguish the ternary
conjugators. Each binary pass leaves its second slot zero. -/

@[expose] public section

namespace Rubik.Flat.Ternary.PlanesRAM

open Cslib.WordRAM

def bank (i : Fin 12) : Fin 15 := Fin.castLE (by decide) i
private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev cursor : Fin 15 := 12
abbrev stop : Fin 15 := 13
abbrev one : Fin 15 := 14

abbrev Field := Fin 3 × Fin 2

def symbolBit (p : Field) (w : ℕ) : Bool :=
  if p.1 = 0 then decide (w % 4 = p.2.val + 1)
  else if p.2 = 0 then w.testBit (p.1.val + 1) else false

def entry (p : Field) (w : ℕ) : ℕ := (symbolBit p w).toNat

def fieldID (p : Field) : Fin 6 := finProdFinEquiv p

def planeBase (m out : ℕ) (stage : Fin 3) : ℕ :=
  out + stage.val * (2 * m * m)

def slot {m : ℕ} (out : ℕ) (p : Field) (i j : Fin m) : ℕ :=
  planeBase m out p.1 + (2 * i.val + p.2.val) * m + j.val

def layout {m : ℕ} (source out tbl : ℕ) (p : Field) (j : Fin m) : StridedLookupRAM.Layout :=
  ⟨m, source + j.val * m, planeBase m out p.1 + p.2.val * m + j.val, 1, 2 * m,
    tbl + (fieldID p).val * 16, 16⟩

def fields (l : StridedLookupRAM.Layout) : List (Fin 15 × ℕ) :=
  [(bank StridedLookupRAM.index, 0), (bank StridedLookupRAM.limit, l.length),
   (bank StridedLookupRAM.source, l.source), (bank StridedLookupRAM.target, l.target),
   (bank StridedLookupRAM.sourceStride, l.sourceStride),
   (bank StridedLookupRAM.targetStride, l.targetStride), (bank StridedLookupRAM.table, l.table),
   (bank StridedLookupRAM.one, 1)]

def registers : List (Fin 15) := (fields ⟨0, 0, 0, 0, 0, 0, 0⟩).map Prod.fst
abbrev body : Code .standard 15 := StridedLookupRAM.code.rename bank
def code : Code .standard 15 := RAMRegisterHeader.stream cursor stop one registers body

private theorem read_regs (l : StridedLookupRAM.Layout) (x : Data 15)
    (h : ∀ p ∈ fields l, x.regs p.1 = p.2) : StridedLookupRAM.Registers l (x.comap bank) :=
  ⟨h (bank StridedLookupRAM.limit, l.length) (by simp [fields]),
    h (bank StridedLookupRAM.source, l.source) (by simp [fields]),
    h (bank StridedLookupRAM.target, l.target) (by simp [fields]),
    h (bank StridedLookupRAM.sourceStride, l.sourceStride) (by simp [fields]),
    h (bank StridedLookupRAM.targetStride, l.targetStride) (by simp [fields]),
    h (bank StridedLookupRAM.table, l.table) (by simp [fields]),
    h (bank StridedLookupRAM.one, 1) (by simp [fields])⟩

def fieldAt (m : ℕ) : Fin (6 * m) ≃ Field × Fin m := finProdFinEquiv.symm.trans
  (Equiv.prodCongr (finProdFinEquiv (m := 3) (n := 2)).symm (Equiv.refl _))

private theorem src_eq {m source out tbl : ℕ} (p : Field) (i j : Fin m) :
    StridedLookupRAM.sourceAt (layout source out tbl p j) i.val = RoutePassRAM.physicalSlot source i j := by
  simp [layout, StridedLookupRAM.sourceAt, RoutePassRAM.physicalSlot]

private theorem dst_eq {m source out tbl : ℕ} (p : Field) (i j : Fin m) :
    StridedLookupRAM.targetAt (layout source out tbl p j) i.val = slot out p i j := by
  unfold layout StridedLookupRAM.targetAt slot
  dsimp only
  ring

private theorem slot_injective {m out : ℕ} {p q : Field} {i j a b : Fin m}
    (h : slot out p i j = slot out q a b) : p = q ∧ i = a ∧ j = b := by
  let t (p : Field) (i : Fin m) := finProdFinEquiv (finProdFinEquiv (p.1, i), p.2)
  have he : (finProdFinEquiv (t p i, j)).val = (finProdFinEquiv (t q a, b)).val := by
    change j.val + m * (p.2.val + 2 * (i.val + m * p.1.val)) =
      b.val + m * (q.2.val + 2 * (a.val + m * q.1.val))
    have hslot (p : Field) (i j : Fin m) : slot out p i j =
        out + (j.val + m * (p.2.val + 2 * (i.val + m * p.1.val))) := by
      unfold slot planeBase
      ring
    rw [hslot, hslot] at h
    omega
  obtain ⟨hi, hj⟩ := Prod.mk.inj (finProdFinEquiv.injective (Fin.ext he))
  obtain ⟨ht, hs⟩ := Prod.mk.inj (finProdFinEquiv.injective hi)
  obtain ⟨hp, ha⟩ := Prod.mk.inj (finProdFinEquiv.injective ht)
  exact ⟨Prod.ext hp hs, ha, hj⟩


structure Input (m W base source out tbl : ℕ) (x : Data 15) : Prop where
  columns : 0 < m
  headersBelow : base + 6 * m * 8 ≤ out
  sourceBelow : source + m * m ≤ out
  tableBelow : tbl + 96 ≤ out
  fit : Fits W (out + 8 * m * m)
  labels : ∀ i j : Fin m, x.mem (RoutePassRAM.physicalSlot source i j) < 16
  table : ∀ p : Field, ∀ a < 16, x.mem (tbl + (fieldID p).val * 16 + a) = entry p a
  headers : ∀ i : Fin (6 * m), Block.HoldsList (base + i.val * 8)
    ((fields (layout source out tbl ((fieldAt m) i).1 ((fieldAt m) i).2)).map Prod.snd) x.mem
  start : x.regs cursor = base
  finish : x.regs stop = base + 6 * m * 8
  increment : x.regs one = 1

structure InputWith (m W base source out tbl : ℕ) (decode : Field → ℕ → ℕ) (x : Data 15) : Prop where
  columns : 0 < m
  headersBelow : base + 6 * m * 8 ≤ out
  sourceBelow : source + m * m ≤ out
  tableBelow : tbl + 96 ≤ out
  fit : Fits W (out + 8 * m * m)
  labels : ∀ i j : Fin m, x.mem (RoutePassRAM.physicalSlot source i j) < 16
  table : ∀ p : Field, ∀ a < 16, x.mem (tbl + (fieldID p).val * 16 + a) = decode p a
  headers : ∀ i : Fin (6 * m), Block.HoldsList (base + i.val * 8)
    ((fields (layout source out tbl ((fieldAt m) i).1 ((fieldAt m) i).2)).map Prod.snd) x.mem
  start : x.regs cursor = base
  finish : x.regs stop = base + 6 * m * 8
  increment : x.regs one = 1

private theorem src_lt {m W base source out tbl : ℕ} {decode : Field → ℕ → ℕ} {x : Data 15}
    (h : InputWith m W base source out tbl decode x) (i j : Fin m) :
    RoutePassRAM.physicalSlot source i j < out := by
  have hm := Nat.mul_le_mul_right m (show j.val + 1 ≤ m from j.isLt)
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hi := i.isLt
  have hs := h.sourceBelow
  unfold RoutePassRAM.physicalSlot
  omega

private theorem dst_fit {m W base source out tbl : ℕ} {decode : Field → ℕ → ℕ} {x : Data 15}
    (h : InputWith m W base source out tbl decode x) (p : Field) (j : Fin m) :
    Fits W (StridedLookupRAM.targetAt (layout source out tbl p j) m) := by
  have hstage := Nat.mul_le_mul_right (2 * m * m) (Nat.le_of_lt_succ p.1.isLt)
  have hside := Nat.mul_le_mul_right m (Nat.le_of_lt_succ p.2.isLt)
  have hm := Nat.le_mul_of_pos_right m h.columns
  have hf := j.isLt
  apply h.fit.of_le
  change out + p.1.val * (2 * m * m) + p.2.val * m + j.val + m * (2 * m) ≤ _
  have hmul : m * (2 * m) = 2 * (m * m) := by ring
  rw [hmul]
  simp only [Nat.mul_assoc] at hstage ⊢
  omega

private theorem table_end {m source out tbl : ℕ} (p : Field) (j : Fin m) :
    (layout source out tbl p j).table + 16 ≤ tbl + 96 := by
  have h := (fieldID p).isLt
  change tbl + (fieldID p).val * 16 + 16 ≤ tbl + 96
  omega

/-- Transposition and expansion cost linear time in the number of labels. -/
theorem execWith {m W base source out tbl : ℕ} {decode : Field → ℕ → ℕ} (x : Data 15) (h : InputWith m W base source out tbl decode x) :
    ∃ y, ExecWithin W code x y (192 * m ^ 2 + 2) ∧
      (∀ (p : Field) (i j : Fin m), y.mem (slot out p i j) =
        decode p (x.mem (RoutePassRAM.physicalSlot source i j))) ∧
      ∀ a < out, y.mem a = x.mem a := by
  let n := 6 * m
  let f := fieldAt m
  let L (k : Fin n) := layout source out tbl (f k).1 (f k).2
  let Ready (y : Data 15) (k : Fin n) :=
    ∀ i : Fin m, y.mem (slot out (f k).1 i (f k).2) =
      decode (f k).1 (x.mem (RoutePassRAM.physicalSlot source i (f k).2))
  let P (i : ℕ) (y : Data 15) :=
    (∀ k : Fin n, k.val < i → Ready y k) ∧ ∀ a < out, y.mem a = x.mem a
  have hbody (k : Fin n) (z a : Data 15) (hz : P k.val z) (hm : a.mem = z.mem)
      (hf : ∀ p ∈ fields (L k), a.regs p.1 = p.2) :
      ∃ y, ExecWithin W body a y (11 * m + 2) ∧ P (k.val + 1) y ∧
        y.regs cursor = a.regs cursor ∧ y.regs stop = a.regs stop ∧ y.regs one = a.regs one := by
    let l := L k
    let p := (f k).1
    let j := (f k).2
    have hread (q : ℕ) (hq : q < out) : a.mem q = x.mem q :=
      (congrFun hm q).trans (hz.2 q hq)
    have hbefore : out ≤ l.target :=
      (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    have hs (i : ℕ) (hi : i < l.length) : StridedLookupRAM.sourceAt l i < out := by
      let ii : Fin m := ⟨i, hi⟩
      have he : StridedLookupRAM.sourceAt l i = RoutePassRAM.physicalSlot source ii j := src_eq p ii j
      rw [he]
      exact src_lt h ii j
    have htable : l.table + l.entries ≤ out := (table_end p j).trans h.tableBelow
    obtain ⟨y, hy, ⟨_, hyWrite, hyMem⟩, hyReg⟩ := ExecWithin.rename_post bank_injective
      (StridedLookupRAM.exec l (a.comap bank) (read_regs l a hf)
        (hf (bank StridedLookupRAM.index, 0) (by simp [fields]))
        (show 0 < 2 * m from Nat.mul_pos (by decide) h.columns)
        (fun i hi => (hs i hi).trans_le hbefore) (htable.trans hbefore) (dst_fit h p j)
        (fun i hi => by
          let ii : Fin m := ⟨i, hi⟩
          change a.mem (StridedLookupRAM.sourceAt l i) < 16
          rw [hread _ (hs i hi), show StridedLookupRAM.sourceAt l i = _ from src_eq p ii j]
          exact h.labels ii j))
    have hkeep (r : Fin 15) (hr : 12 ≤ r.val) : y.regs r = a.regs r := hyReg _ (fun s he => by
      have hv := congrArg Fin.val he
      change s.val = r.val at hv
      omega)
    refine ⟨y, hy, ⟨?_, ?_⟩, hkeep _ (by decide), hkeep _ (by decide), hkeep _ (by decide)⟩
    · intro t ht
      by_cases he : t = k
      · subst t
        intro i
        have hf := hyWrite i.val i.isLt
        change y.mem (StridedLookupRAM.targetAt l i.val) =
          a.mem (l.table + a.mem (StridedLookupRAM.sourceAt l i.val)) at hf
        rw [dst_eq, hread (StridedLookupRAM.sourceAt l i.val) (hs i.val i.isLt), src_eq] at hf
        have hb := h.labels i j
        have hr : l.table + x.mem (RoutePassRAM.physicalSlot source i j) < out := by
          change l.table + 16 ≤ out at htable
          omega
        rw [hread _ hr] at hf
        exact hf.trans (h.table p _ hb)
      · intro i
        let v := slot out (f t).1 i (f t).2
        have hn : ¬StridedLookupRAM.Owns l m v := by
          rintro ⟨k', hk', he'⟩
          let i' : Fin m := ⟨k', hk'⟩
          have hh : v = slot out p i' j := he'.trans (dst_eq p i' j)
          obtain ⟨h₁, _, h₂⟩ := slot_injective hh
          exact he (f.injective (Prod.ext h₁ h₂))
        have hk' : t.val < k.val := by
          have hv : t.val ≠ k.val := fun h => he (Fin.ext h)
          omega
        have hy' : y.mem v = z.mem v := (hyMem v hn).trans (congrFun hm v)
        exact hy'.trans (hz.1 t hk' i)
    · intro b hb
      exact (hyMem b (fun ⟨i, _, he⟩ => by
        have hi : l.target ≤ StridedLookupRAM.targetAt l i := Nat.le_add_right ..
        omega)).trans (hread b hb)
  let remaining (i : ℕ) := (11 * m + 21) * (n - i)
  obtain ⟨y, hy, hyP⟩ := RAMRegisterHeader.exec_stream cursor stop one registers body
    (fun k => fields (L k)) P (fun _ => 11 * m + 2) remaining x
    (by decide) (by decide) (by decide) (fun _ => rfl) (by decide)
    (h.fit.of_le (by change base + 6 * m * 8 ≤ _; have := h.headersBelow; omega))
    (by
      intro j hj
      change 19 + (11 * m + 2) + remaining (j + 1) ≤ remaining j
      unfold remaining
      rw [show n - j = n - (j + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega)
    (by
      intro i z hz
      apply (h.headers i).frame
      intro b _ hb
      change b < base + i.val * 8 + 8 at hb
      have hi := i.isLt
      have := h.headersBelow
      exact hz.2 b (by omega))
    (fun k z a hz hm _ _ _ _ hf => hbody k z a hz hm hf)
    (by decide) (by decide) (⟨by simp, fun _ _ => rfl⟩ : P 0 x) h.start h.finish h.increment
  have htime : remaining 0 + 2 ≤ 192 * m ^ 2 + 2 := by
    have hm := Nat.le_mul_of_pos_right m h.columns
    calc
      _ = 66 * (m * m) + 126 * m + 2 := by simp [remaining, n]; ring
      _ ≤ _ := by rw [pow_two]; omega
  refine ⟨y, hy.mono htime, ?_, hyP.2⟩
  intro p i j
  let k := f.symm (p, j)
  have hp := hyP.1 k k.isLt i
  simpa only [k, Equiv.apply_symm_apply] using hp

theorem exec {m W base source out tbl : ℕ} (x : Data 15) (h : Input m W base source out tbl x) :
    ∃ y, ExecWithin W code x y (192 * m ^ 2 + 2) ∧
      (∀ (p : Field) (i j : Fin m), y.mem (slot out p i j) =
        entry p (x.mem (RoutePassRAM.physicalSlot source i j))) ∧
      ∀ a < out, y.mem a = x.mem a := by
  exact execWith x ⟨h.columns, h.headersBelow, h.sourceBelow, h.tableBelow, h.fit,
    h.labels, h.table, h.headers, h.start, h.finish, h.increment⟩

end Rubik.Flat.Ternary.PlanesRAM
