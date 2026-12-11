module

public import Rubik.FlatFourChoicePrepRows
public import Rubik.FlatFourChoiceRowPassRAM
import all Rubik.FlatFourChoiceRowPassRAM
public import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Run deterministic preparation on every wide strip, resetting the
counter arrays at each strip boundary. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.PrepRAM

open Cslib.WordRAM

def rowBank (i : Fin 67) : Fin 71 := Fin.castLE (by decide) i
private theorem rowBank_injective : Function.Injective rowBank := Fin.castLE_injective (by decide)

abbrev clearStart : Fin 71 := 67
abbrev clearEnd : Fin 71 := 68
abbrev zero : Fin 71 := 69
abbrev one : Fin 71 := 70

def stripCode : Code .standard 71 :=
  .seq (zeroFill clearStart clearEnd zero one) (RowPassRAM.code.rename rowBank)

def bank (i : Fin 71) : Fin 74 := Fin.castLE (by decide) i
private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev cursor : Fin 74 := 71
abbrev stop : Fin 74 := 72
abbrev unit : Fin 74 := 73

def fields (base counts m h : ℕ) : List (Fin 74 × ℕ) :=
  [(bank clearStart, counts), (bank clearEnd, counts + 3 * m), (bank zero, 0), (bank one, 1),
   (bank (rowBank RowPassRAM.cursor), base), (bank (rowBank RowPassRAM.stop), base + h * 14),
   (bank (rowBank RowPassRAM.unit), 1)]

def registers : List (Fin 74) := (fields 0 0 0 0).map Prod.fst
abbrev body : Code .standard 74 := stripCode.rename bank
def code : Code .standard 74 := RAMRegisterHeader.stream cursor stop unit registers body

abbrev Strip (m u : ℕ) := Fin (Sparse.oddStripCount m (wide u))

abbrev StripRows (m u : ℕ) (s : Strip m u) := rows m (wide u) s.val

structure Layout (m u : ℕ) where
  header : ℕ
  picks : ℕ
  counts : ℕ
  scratch : ℕ
  rowHeader : Strip m u → ℕ
  rowLayout : (t : Strip m u) → Fin (StripRows m u t).length → RowStepRAM.Layout

structure Input {m u : ℕ} (l : Layout m u) (W : ℕ) (q : Board (Fin m) (Fin m))
    (x : Data 74) : Prop where
  headerSpace : l.header + Sparse.oddStripCount m (wide u) * 7 ≤ l.picks
  pickSpace : l.picks + m ≤ l.counts
  countSpace : l.counts + 3 * m ≤ l.scratch
  fit : Fits W l.scratch
  rowHeaders : ∀ t, l.rowHeader t + (StripRows m u t).length * 14 ≤ l.picks
  headers : ∀ t : Strip m u, Block.HoldsList (l.header + t.val * 7)
    ((fields (l.rowHeader t) l.counts m (StripRows m u t).length).map Prod.snd) x.mem
  rowFields : ∀ t : Strip m u, ∀ i : Fin (StripRows m u t).length,
    Block.HoldsList (l.rowHeader t + i.val * 14)
      ((RowPassRAM.fields (l.rowLayout t i)).map Prod.snd) x.mem
  start : x.regs cursor = l.header
  finish : x.regs stop = l.header + Sparse.oddStripCount m (wide u) * 7
  increment : x.regs unit = 1
  columns : ∀ t i, (l.rowLayout t i).row.columns = m
  countBase : ∀ t i, (l.rowLayout t i).counts = l.counts
  countSlot : ∀ t i k, (l.rowLayout t i).row.counters k = l.counts + k.val * m
  temp : ∀ t i, (l.rowLayout t i).row.scratch = l.scratch
  outputSlot : ∀ t i, (l.rowLayout t i).output = l.picks + ((StripRows m u t).get i).val
  orbit : ∀ t i j, (l.rowLayout t i).row.source + j.val < l.picks ∧
    x.mem ((l.rowLayout t i).row.source + j.val) = RowFlagsRAM.encodeOrbit (q ((StripRows m u t).get i) j)
  flag : ∀ t i a k word, word < 16 → (l.rowLayout t i).row.flagTable a k + word < l.picks ∧
    x.mem ((l.rowLayout t i).row.flagTable a k + word) =
      RowFlagsRAM.flag (Conjugated.parity (((StripRows m u t).get i).val / wide u))
        (Conjugated.parity (((StripRows m u t).get i).val / dense u)) a k word
  ready : ∀ (t : Strip m u) (i : Fin (StripRows m u t).length) (mem : ℕ → ℕ),
    (∀ p < l.picks, mem p = x.mem p) →
    (∀ (j : Fin m) k, RowPassRAM.readCounts l.counts mem j k ≤ i.val) →
    RowStepRAM.Valid (l.rowLayout t i) W i.val u ((StripRows m u t).length - (i.val + 1)) mem

private theorem picks_before_counts {m u : ℕ} (l : Layout m u) (t : Strip m u)
    (h : l.picks + m ≤ l.counts) :
    l.picks + StageRAM.firstRow m (wide u) t.val + (StripRows m u t).length ≤ l.counts := by
  have := StageRAM.firstRow_height_le m (wide u) t.val
  rw [rows_length]
  omega

private theorem clear_counts {m W u : ℕ} (l : Layout m u) (x : Data 71)
    (h₀ : x.regs zero = 0) (h₁ : x.regs one = 1)
    (hb : x.regs clearStart = l.counts) (he : x.regs clearEnd = l.counts + 3 * m)
    (hf : Fits W (l.counts + 3 * m)) :
    ∃ y, ExecWithin W (zeroFill clearStart clearEnd zero one) x y (12 * m + 2) ∧
      y.mem = clear x.mem l.counts (3 * m) ∧ (y.comap rowBank).regs = (x.comap rowBank).regs := by
  have hx := zeroFill_exec (x := x) (cur := clearStart) (stop := clearEnd)
    (by decide) (by decide) (by decide) h₀ h₁ (by rw [hb, he]; omega) (he ▸ hf)
  rw [hb, he, Nat.add_sub_cancel_left] at hx
  refine ⟨_, hx.within.mono (by omega), rfl, ?_⟩
  funext i
  apply Function.update_of_ne
  intro hi
  have hv := congrArg Fin.val hi
  change i.val = 67 at hv
  omega

private theorem strip_exec {W m u : ℕ} (l : Layout m u) (q : Board (Fin m) (Fin m))
    (x : Data 74) (h : Input l W q x) (hu : 0 < u) (t : Strip m u) (a : Data 74)
    (hmem : ∀ p < l.picks, a.mem p = x.mem p)
    (hfields : ∀ p ∈ fields (l.rowHeader t) l.counts m (StripRows m u t).length,
      a.regs p.1 = p.2) :
    ∃ y, ExecWithin W stripCode (a.comap bank) y
      ((882 * m + 1736) * (StripRows m u t).length + 12 * m + 4) ∧
      (∀ i : Fin (StripRows m u t).length,
        let r := (StripRows m u t).get i
        y.mem (l.picks + r.val) = (Deterministic.preparation q u r).val) ∧
      ∀ p < l.counts,
        ¬(l.picks + StageRAM.firstRow m (wide u) t.val ≤ p ∧
          p < l.picks + StageRAM.firstRow m (wide u) t.val + (StripRows m u t).length) →
        y.mem p = a.mem p := by
  -- Use the same header values before and after clearing the counters.
  let out := l.picks + StageRAM.firstRow m (wide u) t.val
  let rs := StripRows m u t
  have hspace := h.countSpace
  have hscope : out + rs.length ≤ l.counts := picks_before_counts l t h.pickSpace
  have hclr₀ := hfields (bank zero, 0) (by simp [fields])
  have hclr₁ := hfields (bank one, 1) (by simp [fields])
  have hclrB := hfields (bank clearStart, l.counts) (by simp [fields])
  have hclrE := hfields (bank clearEnd, l.counts + 3 * m) (by simp [fields])
  obtain ⟨b, hb, hbMem, hbReg⟩ := clear_counts l (a.comap bank) hclr₀ hclr₁ hclrB hclrE (h.fit.of_le hspace)
  have hread (p : ℕ) (hp : p < l.counts) : b.mem p = a.mem p := by
    rw [hbMem]
    exact clear_of_not_owns (by change ¬(l.counts ≤ p ∧ _); omega)
  have hbP (p : ℕ) (hp : p < l.picks) : b.mem p = x.mem p := by
    have hs := h.pickSpace
    exact (hread p (by omega)).trans (hmem p hp)
  have hstable (p : ℕ) (hp : p < l.picks) : RowPassRAM.Stable rs.length m out l.counts l.scratch p := by
    have hs := h.pickSpace
    unfold RowPassRAM.Stable out
    omega
  have hh : l.rowHeader t + rs.length * 14 ≤ l.picks := h.rowHeaders t
  have hi : RowPassRAM.Input rs q u W (l.rowHeader t) out l.counts l.scratch (l.rowLayout t)
      (b.comap rowBank) := by
    refine ⟨hscope, hspace, ?_, ?_, ?_, h.columns t, h.countBase t, h.countSlot t, h.temp t,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold out
      omega
    · exact h.fit.of_le (by have := h.pickSpace; omega)
    · intro i
      apply (h.rowFields t i).frame
      intro p _ hp
      have hi := i.isLt
      have hlim := h.rowHeaders t
      change p < l.rowHeader t + i.val * 14 + 14 at hp
      exact hbP p (by omega)
    · intro i
      rw [h.outputSlot, rowOf_get]
      simp [out, Nat.add_assoc]
    · exact (congrFun hbReg _).trans (hfields (bank (rowBank RowPassRAM.cursor), l.rowHeader t) (by simp [fields]))
    · exact (congrFun hbReg _).trans (hfields (bank (rowBank RowPassRAM.stop), l.rowHeader t + rs.length * 14)
        (by simp [fields, rs]))
    · exact (congrFun hbReg _).trans (hfields (bank (rowBank RowPassRAM.unit), 1) (by simp [fields]))
    · intro j k
      have hh := Nat.mul_le_mul_right m (show k.val + 1 ≤ 3 from k.isLt)
      rw [Nat.add_mul, Nat.one_mul] at hh
      have hj := j.isLt
      change b.mem (l.counts + k.val * m + j.val) = 0
      rw [hbMem]
      apply clear_of_owns
      change l.counts ≤ _ ∧ l.counts + k.val * m + j.val < l.counts + 3 * m
      omega
    · intro i j
      obtain ⟨hp, hq⟩ := h.orbit t i j
      exact ⟨hstable _ hp, (hbP _ hp).trans hq⟩
    · intro i f k v hv
      obtain ⟨hp, hq⟩ := h.flag t i f k v hv
      exact ⟨hstable _ hp, (hbP _ hp).trans hq⟩
    · intro i mem hf hc
      exact h.ready t i mem (fun p hp => (hf _ (hstable _ hp)).trans (hbP _ hp)) hc
  obtain ⟨y, hy, ⟨hresult, _, hyMem⟩, _⟩ := ExecWithin.rename_post rowBank_injective
    (RowPassRAM.exec rs q (l.rowLayout t) (b.comap rowBank) hi)
  refine ⟨y, (hb.seq hy).mono (by
    change 12 * m + 2 + ((882 * m + 1736) * rs.length + 2) ≤
      (882 * m + 1736) * rs.length + 12 * m + 4
    omega), ?_, ?_⟩
  · intro i
    let r := (RowSelection.select q u rs).1
    have hn : r.length = rs.length := RowPassRAM.prepare_length _ _ _ _ |>.trans (List.length_map ..)
    let k : Fin (r.map Fin.val).length := ⟨i.val, by rw [List.length_map, hn]; exact i.isLt⟩
    have ht := hresult k
    change y.mem (out + k.val) = (r.map Fin.val)[k.val] at ht
    rw [List.getElem_map] at ht
    change y.mem (l.picks + (rs.get i).val) = (Deterministic.preparation q u (rs.get i)).val
    rw [row_pick hu q i, List.getElem?_eq_getElem (hn.symm ▸ i.isLt), rowOf_get]
    simpa only [out, k, Nat.add_assoc, Option.getD_some] using ht
  · intro p hp ho
    exact (hyMem p ⟨by omega, ho, by omega⟩).trans (hread p hp)


private theorem strip_lt {m u : ℕ} (hw : 0 < wide u) (t : Strip m u)
    (i : Fin (StripRows m u t).length) :
    ((StripRows m u t).get i).val / wide u = t.val := by
  let k : Fin (StageRAM.height m (wide u) t.val) := ⟨i.val, by simpa using i.isLt⟩
  have he : (StripRows m u t).get i = StageRAM.rowOf k := Fin.ext (rowOf_get i)
  rw [he]
  exact (Finset.mem_filter.mp (StageRAM.row_mem hw k)).2

/-- Compute the full vector of row preparations in quadratic time. -/
theorem exec {m u W : ℕ} (l : Layout m u) (q : Board (Fin m) (Fin m)) (x : Data 74)
    (h : Input l W q x) (hm : 0 < m) (hu : 0 < u) (hw : wide u ≤ m) :
    ∃ y, ExecWithin W code x y (7953 * m ^ 2 + 2) ∧
      (∀ i : Fin m, y.mem (l.picks + i.val) = (Deterministic.preparation q u i).val) ∧
      ∀ p < l.picks, y.mem p = x.mem p := by
  let n := Sparse.oddStripCount m (wide u)
  have hwpos : 0 < wide u := by unfold wide; omega
  let P (k : ℕ) (z : Data 74) :=
    (∀ t : Fin n, t.val < k → ∀ i : Fin (StripRows m u t).length,
      let r := (StripRows m u t).get i
      z.mem (l.picks + r.val) = (Deterministic.preparation q u r).val) ∧
    ∀ p < l.picks, z.mem p = x.mem p
  let cost := 2634 * (m * wide u)
  have hcost (t : Strip m u) :
      (882 * m + 1736) * (StripRows m u t).length + 12 * m + 4 ≤ cost := by
    have hr : (StripRows m u t).length ≤ wide u := by rw [rows_length]; exact StageRAM.height_le ..
    have hm' := Nat.le_mul_of_pos_right m hwpos
    have hw' := Nat.le_mul_of_pos_left (wide u) hm
    calc
      _ ≤ (882 * m + 1736) * wide u + 12 * m + 4 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _) _
      _ = 882 * (m * wide u) + 1736 * wide u + 12 * m + 4 := by ring
      _ ≤ cost := by unfold cost; omega
  have hbody (t : Fin n) (z a : Data 74) (hz : P t.val z) (hm' : a.mem = z.mem)
      (hf : ∀ p ∈ fields (l.rowHeader t) l.counts m (StripRows m u t).length, a.regs p.1 = p.2) :
      ∃ y, ExecWithin W body a y cost ∧ P (t.val + 1) y ∧
        y.regs cursor = a.regs cursor ∧ y.regs stop = a.regs stop ∧ y.regs unit = a.regs unit := by
    have hmem (p : ℕ) (hp : p < l.picks) : a.mem p = x.mem p :=
      (congrFun hm' _).trans (hz.2 p hp)
    obtain ⟨y, hy, ⟨hyPicks, hyMem⟩, hyReg⟩ := ExecWithin.rename_post bank_injective
      (strip_exec l q x h hu t a hmem hf)
    have hkeep (r : Fin 74) (hr : 71 ≤ r.val) : y.regs r = a.regs r := hyReg _ (fun s he => by
      have hv := congrArg Fin.val he
      change s.val = r.val at hv
      omega)
    refine ⟨y, hy.mono (hcost t), ⟨?_, ?_⟩, hkeep _ (by decide), hkeep _ (by decide), hkeep _ (by decide)⟩
    · intro s hs i
      by_cases he : s = t
      · subst s
        exact hyPicks i
      · let r := (StripRows m u s).get i
        have hdiff : s.val ≠ t.val := fun hv => he (Fin.ext hv)
        have hs' : s.val < t.val := by omega
        have hrow := strip_lt hwpos s i
        have hn : ¬(l.picks + StageRAM.firstRow m (wide u) t.val ≤ l.picks + r.val ∧
            l.picks + r.val < l.picks + StageRAM.firstRow m (wide u) t.val + (StripRows m u t).length) := by
          rintro ⟨h₁, h₂⟩
          let j : Fin (StripRows m u t).length := ⟨r.val - StageRAM.firstRow m (wide u) t.val, by omega⟩
          have hj := rowOf_get j
          have heq : ((StripRows m u t).get j).val = r.val := by
            rw [hj]
            change StageRAM.firstRow m (wide u) t.val + (r.val - StageRAM.firstRow m (wide u) t.val) = r.val
            omega
          have hd := strip_lt hwpos t j
          rw [heq, show r.val / wide u = s.val from hrow] at hd
          exact hdiff hd
        have hp : l.picks + r.val < l.counts := by have := r.isLt; have := h.pickSpace; omega
        exact (hyMem _ hp hn).trans ((congrFun hm' _).trans (hz.1 s hs' i))
    · intro p hp
      have hb := h.pickSpace
      exact (hyMem p (by omega) (by omega)).trans (hmem p hp)
  let remaining (i : ℕ) := 2651 * (m * wide u) * (n - i)
  obtain ⟨y, hy, hfinal⟩ := RAMRegisterHeader.exec_stream cursor stop unit registers body
    (fun t => fields (l.rowHeader t) l.counts m (StripRows m u t).length) P (fun _ => cost)
    remaining x (by decide) (by decide) (by decide) (fun _ => rfl) (by decide)
    (h.fit.of_le (by
      change l.header + n * 7 ≤ l.scratch
      have := h.headerSpace
      have := h.pickSpace
      have := h.countSpace
      unfold n
      omega))
    (by
      intro j hj
      change 17 + cost + remaining (j + 1) ≤ remaining j
      rw [show remaining j = remaining (j + 1) + 2651 * (m * wide u) by
        unfold remaining
        rw [show n - j = n - (j + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]]
      have hp : 1 ≤ m * wide u := Nat.mul_pos hm hwpos
      unfold cost
      omega)
    (by
      intro i z hz
      apply (h.headers i).frame
      intro p _ hp
      have hb := h.headerSpace
      have hi := i.isLt
      change p < l.header + i.val * 7 + 7 at hp
      exact hz.2 p (by omega))
    (fun t z a hz hm _ _ _ _ hf => hbody t z a hz hm hf)
    (by decide) (by decide) (⟨by simp, fun _ _ => rfl⟩ : P 0 x) h.start h.finish h.increment
  have hbound : remaining 0 + 2 ≤ 7953 * m ^ 2 + 2 := by
    have hh : n * wide u ≤ 3 * m := strip_count_mul_width_le hw
    calc
      _ = (2651 * m) * (n * wide u) + 2 := by simp [remaining]; ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _
      _ = _ := by ring
  refine ⟨y, hy.mono hbound, ?_, hfinal.2⟩
  intro i
  obtain ⟨t, j, hj⟩ := row_exists hwpos i
  simpa only [hj] using hfinal.1 t t.isLt j

end Rubik.Flat.FourChoice.PrepRAM
