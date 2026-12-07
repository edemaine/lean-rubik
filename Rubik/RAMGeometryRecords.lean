module

public import Rubik.RAMGeometryExpr
public import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Evaluate and write a fixed list of descriptor fields at each index.
The record size and the arithmetic instruction count are fixed by the
expressions and independent of the dimension parameters. -/

@[expose] public section

namespace Rubik.RAMGeometryExpr

open Cslib.WordRAM

variable {vars r : ℕ}

def recordCost (xs : List (Expr vars)) : ℕ := ((xs.map fun e => e.size + 2).sum) + 1

def recordWords (xs : List (Expr vars)) (input : Fin vars → ℕ) : List ℕ :=
  xs.map (Expr.eval input)

def appendValue (dest one value : Fin r) : Code .standard r :=
  ram[*dest ← value; dest ← dest + one]

def recordCode (dest one : Fin r) (xs : List (Expr vars))
    (hroom : ∀ e ∈ xs, vars + e.size ≤ r) : Code .standard r :=
  match xs with
  | [] => .op (.copy dest dest)
  | e :: es =>
    let h := hroom e (List.mem_cons_self ..)
    let value : Fin r := ⟨vars, by have := e.size_pos; omega⟩
    .seq (evalCode e (atReg := vars) le_rfl h)
      (.seq (appendValue dest one value) (recordCode dest one es
        (fun v hv => hroom v (List.mem_cons_of_mem _ hv))))

theorem record_exec {W out : ℕ} (dest one : Fin r) (xs : List (Expr vars)) (x : Data r)
    (hroom : ∀ e ∈ xs, vars + e.size ≤ r) (hv : vars ≤ r)
    (hne : dest ≠ one) (hdt : vars ≤ dest.val)
    (houd : ∀ e ∈ xs, vars + e.size ≤ dest.val)
    (ho : ∀ e ∈ xs, one.val < vars ∨ vars + e.size ≤ one.val)
    (h1 : x.regs one = 1) (hd : x.regs dest = out)
    (hf : Fits W (out + xs.length))
    (input : Fin vars → ℕ) (hinput : ∀ i : Fin vars, x.regs (Fin.castLE hv i) = input i)
    (hs : ∀ e ∈ xs, e.Safe W input) :
    ∃ y, ExecWithin W (recordCode dest one xs hroom) x y (recordCost xs) ∧
      y.regs dest = out + xs.length ∧ Block.HoldsList out (recordWords xs input) y.mem ∧
      (∀ a, a < out ∨ out + xs.length ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin r, i ≠ dest → (∀ e ∈ xs, i.val < vars ∨ vars + e.size ≤ i.val) →
        y.regs i = x.regs i := by
  induction xs generalizing x out with
  | nil =>
    have he : x.set dest (x.regs dest) = x := by cases x; simp [Data.set]
    refine ⟨x, ?_, by simpa using hd, Block.holdsList_nil _ _, fun _ _ => rfl, fun _ _ _ => rfl⟩
    simpa only [recordCode, recordCost, List.map_nil, List.sum_nil, Nat.zero_add, he] using
      (ExecWithin.copy (B := .standard) (w := W) (x := x) (d := dest) (s := dest))
  | cons e es ih =>
    have hem : e ∈ e :: es := List.mem_cons_self ..
    have hh := hroom e hem
    let value : Fin r := ⟨vars, by have := e.size_pos; omega⟩
    obtain ⟨a, ha, ham, hav, har⟩ := eval_exec e x (atReg := vars) le_rfl hh input hinput (hs e hem)
    have had : a.regs dest = out := (har _ (.inr (houd e hem))).trans hd
    have ha1 : a.regs one = 1 := (har _ (ho e hem)).trans h1
    let v := e.eval input
    let b := (a.write out v).set dest (out + 1)
    have hbf : Fits W (out + 1) := hf.of_le (by simp)
    have hb : ExecWithin W (appendValue dest one value) a b 2 := by
      unfold appendValue
      ram_eval [b, had, ha1, show a.regs value = v from hav, hbf]
    have hbr (i : Fin r) (hi : i ≠ dest) : b.regs i = a.regs i := Data.set_regs_of_ne hi _
    have hbIn (i : Fin vars) : b.regs (Fin.castLE hv i) = input i :=
      (hbr (Fin.castLE hv i) (fun he => by
        have h := congrArg Fin.val he
        change i.val = dest.val at h
        have := i.isLt
        omega)).trans
        ((har (Fin.castLE hv i) (.inl (show i.val < vars from i.isLt))).trans (hinput i))
    obtain ⟨y, hy, hyOut, hyWords, hyMem, hyReg⟩ := ih b (out := out + 1)
      (fun f hf => hroom f (List.mem_cons_of_mem _ hf))
      (fun f hf => houd f (List.mem_cons_of_mem _ hf))
      (fun f hf => ho f (List.mem_cons_of_mem _ hf)) ((hbr _ hne.symm).trans ha1)
      (Data.set_regs_self ..) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hf)
      hbIn (fun f hf => hs f (List.mem_cons_of_mem _ hf))
    have hyFirst : Block.HoldsList out [v] y.mem := by
      intro i
      have hi : i.val = 0 := by have := i.isLt; simp only [List.length_singleton] at this; omega
      change y.mem (out + i.val) = [v][i.val]
      simp only [hi, Nat.add_zero, List.getElem_cons_zero]
      rw [hyMem _ (.inl (Nat.lt_succ_self _))]
      exact Data.write_mem_self ..
    refine ⟨y, ?_, ?_, hyFirst.append hyWords, ?_, ?_⟩
    · change ExecWithin W (.seq _ (.seq (appendValue dest one value) _)) x y _
      exact (ha.seq (hb.seq hy)).mono (by simp only [recordCost, List.map_cons, List.sum_cons]; omega)
    · simp only [List.length_cons] at hyOut ⊢
      omega
    · intro p hp
      have hk : p ≠ out := by simp only [List.length_cons] at hp; omega
      rw [hyMem _ (by simp only [List.length_cons] at hp; omega)]
      change Function.update a.mem out v p = _
      rw [Function.update_of_ne hk, ham]
    · intro i hi hj
      exact (hyReg i hi (fun f hf => hj f (List.mem_cons_of_mem _ hf))).trans
        ((hbr i hi).trans (har i (hj e hem)))


def streamCode (idx stop dest one : Fin r) (xs : List (Expr vars))
    (hroom : ∀ e ∈ xs, vars + e.size ≤ r) : Code .standard r :=
  .loop (.lt idx stop) (.seq (recordCode dest one xs hroom) (.op (.bin .add idx idx one)))

def recordAt (xs : List (Expr vars)) (idx : Fin vars) (input : Fin vars → ℕ) (j : ℕ) :
    List ℕ := recordWords xs (Function.update input idx j)

theorem stream_exec {W out n : ℕ} (idx stop unit : Fin vars) (dest : Fin r)
    (xs : List (Expr vars)) (x : Data r) (hv : vars ≤ r) (input : Fin vars → ℕ)
    (his : idx ≠ stop) (hiu : idx ≠ unit)
    (hpd : vars ≤ dest.val) (hsc : ∀ e ∈ xs, vars + e.size ≤ dest.val)
    (hi : x.regs (Fin.castLE hv idx) = 0)
    (hread : ∀ i : Fin vars, i ≠ idx → x.regs (Fin.castLE hv i) = input i)
    (hs : input stop = n) (hu : input unit = 1) (hd : x.regs dest = out)
    (hf : Fits W (out + n * xs.length)) (hn : Fits W n)
    (hSafe : ∀ j < n, ∀ e ∈ xs, e.Safe W (Function.update input idx j)) :
    ∃ y, ExecWithin W (streamCode (Fin.castLE hv idx) (Fin.castLE hv stop) dest
      (Fin.castLE hv unit) xs (fun e he => (hsc e he).trans dest.isLt.le)) x y ((recordCost xs + 3) * n + 2) ∧
      Block.HoldsList out ((List.range n).flatMap (recordAt xs idx input)) y.mem ∧
      (∀ a, a < out ∨ out + n * xs.length ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin vars, i ≠ idx → y.regs (Fin.castLE hv i) = input i := by
  let V (i : Fin vars) := Fin.castLE hv i
  let hroom : ∀ e ∈ xs, vars + e.size ≤ r := fun e he => (hsc e he).trans dest.isLt.le
  let body : Code .standard r := .seq (recordCode dest (V unit) xs hroom) (.op (.bin .add (V idx) (V idx) (V unit)))
  let R (z : Data r) := ∀ i : Fin vars, i ≠ idx → z.regs (V i) = input i
  have hne (i : Fin vars) : V i ≠ dest := by
    intro he
    have h := congrArg Fin.val he
    change i.val = dest.val at h
    have := i.isLt
    omega
  have hr (j : ℕ) : (recordAt xs idx input j).length = xs.length := List.length_map ..
  have hlen (j : ℕ) : ((List.range j).flatMap (recordAt xs idx input)).length = j * xs.length := by
    rw [RAMDescriptorWriter.records_length _ _ hr, List.length_range]
  have hstep (z : Data r) (hz : R z) (hj : z.regs (V idx) < n)
      (hp : z.regs dest = out + ((List.range (z.regs (V idx))).flatMap (recordAt xs idx input)).length) :
      ∃ y, ExecWithin W body z y (recordCost xs + 1) ∧ R y ∧
        y.regs (V idx) = z.regs (V idx) + 1 ∧
        y.regs dest = z.regs dest + (recordAt xs idx input (z.regs (V idx))).length ∧
        Block.HoldsList (z.regs dest) (recordAt xs idx input (z.regs (V idx))) y.mem ∧
        ∀ a, a < z.regs dest ∨ z.regs dest + (recordAt xs idx input (z.regs (V idx))).length ≤ a →
          y.mem a = z.mem a := by
    let j := z.regs (V idx)
    let p := z.regs dest
    have hp' : p = out + j * xs.length := hp.trans (congrArg (out + ·) (hlen j))
    have hfit : Fits W (p + xs.length) := by
      have hh := Nat.mul_le_mul_right xs.length (show j + 1 ≤ n from hj)
      rw [Nat.add_mul, Nat.one_mul] at hh
      exact hf.of_le (by omega)
    have hcur (i : Fin vars) : z.regs (V i) = (Function.update input idx j) i := by
      by_cases he : i = idx
      · subst i
        simp [j]
      · rw [Function.update_of_ne he]
        exact hz _ he
    obtain ⟨a, ha, hd, haWords, haMem, haReg⟩ := record_exec dest (V unit) xs z hroom hv
      (hne unit).symm hpd hsc (fun e _ => .inl unit.isLt) ((hz _ hiu.symm).trans hu)
      rfl hfit (Function.update input idx j) hcur (hSafe j hj)
    have haj : a.regs (V idx) = j := haReg _ (hne idx) (fun _ _ => .inl idx.isLt)
    have ha1 : a.regs (V unit) = 1 :=
      (haReg _ (hne unit) (fun _ _ => .inl unit.isLt)).trans ((hz _ hiu.symm).trans hu)
    let y := a.set (V idx) (j + 1)
    have hy : ExecWithin (B := .standard) W (.op (.bin .add (V idx) (V idx) (V unit))) a y 1 := by
      have hf' : Fits W (j + 1) := hn.of_le hj
      ram_eval [y, haj, ha1, hf']
    refine ⟨y, ha.seq hy, ?_, Data.set_regs_self .., ?_, haWords, ?_⟩
    · intro i hi
      exact (Data.set_regs_of_ne (fun he => hi (Fin.castLE_injective hv he)) _).trans
        ((haReg _ (hne i) (fun _ _ => .inl i.isLt)).trans (hz i hi))
    · rw [hr]
      exact (Data.set_regs_of_ne (hne idx).symm _).trans hd
    · intro a h
      rw [hr] at h
      exact haMem a h
  have hsReg (z : Data r) (hz : R z) : z.regs (V stop) = n := (hz _ his.symm).trans hs
  obtain ⟨y, hy, hyReg, _, hyWords, hyMem⟩ :=
    RAMDescriptorWriter.stream_exec (V idx) (V stop) dest body (recordAt xs idx input) R x
      hread hi hd hsReg hstep
  rw [hlen] at hyMem
  exact ⟨y, hy, hyWords, hyMem, hyReg⟩


/-- A fixed arithmetic record template with verified space bounds. -/
structure Template (vars budget : ℕ) where
  fields : List (Expr vars)
  size_le : ∀ e ∈ fields, e.size ≤ budget
  arithmetic : ∀ e ∈ fields, e.Arithmetic

def Template.dest (vars budget : ℕ) : Fin (vars + budget + 1) := ⟨vars + budget, Nat.lt_succ_self _⟩

def Template.code {size : ℕ} (t : Template (vars + 3) size) :
    Code .standard (vars + 3 + size + 1) :=
  streamCode ⟨0, by omega⟩ ⟨1, by omega⟩ (Template.dest ..) ⟨2, by omega⟩ t.fields
    (fun e he => by have := t.size_le e he; omega)

theorem Template.exec {size W out n bound : ℕ} (t : Template (vars + 3) size)
    (x : Data (vars + 3 + size + 1)) (input : Fin (vars + 3) → ℕ)
    (hs : input ⟨1, by omega⟩ = n) (hu : input ⟨2, by omega⟩ = 1)
    (hi : x.regs ⟨0, by omega⟩ = 0)
    (hread : ∀ i : Fin (vars + 3), i.val ≠ 0 → x.regs ⟨i.val, by have := i.isLt; omega⟩ = input i)
    (hd : x.regs (Template.dest ..) = out)
    (hf : Fits W (out + n * t.fields.length))
    (hb : ∀ i, input i ≤ bound)
    (hconst : ∀ e ∈ t.fields, e.literalMax ≤ bound)
    (hfit : Fits W ((bound + 2) ^ size)) (hsize : 0 < size) :
    ∃ y, ExecWithin W t.code x y ((recordCost t.fields + 3) * n + 2) ∧
      (∀ i : Fin n, Block.HoldsList (out + i.val * t.fields.length)
        (recordAt t.fields ⟨0, by omega⟩ input i.val) y.mem) ∧
      ∀ a, a < out ∨ out + n * t.fields.length ≤ a → y.mem a = x.mem a := by
  let idx : Fin (vars + 3) := ⟨0, by omega⟩
  let stop : Fin (vars + 3) := ⟨1, by omega⟩
  let unit : Fin (vars + 3) := ⟨2, by omega⟩
  let dest := Template.dest (vars + 3) size
  have hlen (j : ℕ) : (recordAt t.fields idx input j).length = t.fields.length := List.length_map ..
  have hn : n ≤ bound := hs ▸ hb stop
  obtain ⟨y, hy, hWords, hMem, _⟩ := stream_exec idx stop unit dest t.fields x
    (by omega) input (by simp [idx, stop, Fin.ext_iff]) (by simp [idx, unit, Fin.ext_iff])
    (Nat.le_add_right ..) (fun e he => Nat.add_le_add_left (t.size_le e he) _)
    hi (fun i hi => hread i (fun he => hi (Fin.ext he))) hs hu hd hf
    (hfit.of_le (hn.trans ((Nat.le_add_right _ _).trans (Nat.le_self_pow hsize.ne' _))))
    (by
      intro j hj e he
      have hinput (i : Fin (vars + 3)) : (Function.update input idx j) i ≤ bound := by
        by_cases hi : i = idx
        · subst i; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hi]; exact hb i
      exact Expr.safe_of_bound (t.arithmetic e he) _ bound hinput (hconst e he)
        (hfit.of_le (Nat.pow_le_pow_right (by omega) (t.size_le e he))))
  refine ⟨y, hy, ?_, hMem⟩
  intro i
  let j : Fin (List.range n).length := ⟨i.val, by rw [List.length_range]; exact i.isLt⟩
  have hh := (RAMDescriptorWriter.holds_records_iff _ hlen).mp hWords j
  have he : (List.range n).get j = i.val := by simp [j]
  rw [he] at hh
  exact hh

end Rubik.RAMGeometryExpr
