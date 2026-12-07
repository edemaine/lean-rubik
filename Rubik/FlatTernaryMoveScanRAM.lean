module

public import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Scan a row selector and emit the packed move for each matching
index. A zero source stride also serves unfiltered column scans. -/

@[expose] public section

namespace Rubik.Flat.Ternary.MoveScanRAM

open Cslib.WordRAM

abbrev index : Fin 13 := 0
abbrev size : Fin 13 := 1
abbrev source : Fin 13 := 2
abbrev stride : Fin 13 := 3
abbrev select : Fin 13 := 4
abbrev startWord : Fin 13 := 5
abbrev moveStride : Fin 13 := 6
abbrev output : Fin 13 := 7
abbrev one : Fin 13 := 8
abbrev offset : Fin 13 := 9
abbrev addr : Fin 13 := 10
abbrev key : Fin 13 := 11
abbrev word : Fin 13 := 12

def point : Code .standard 13 := ram[
  offset ← index * stride;
  addr ← source + offset;
  key ← *addr ]

def writeMove : Code .standard 13 := ram[
  offset ← index * moveStride;
  word ← startWord + offset;
  *output ← word;
  output ← output + one ]

def step : Code .standard 13 := .seq point
  (.seq (.branch (.eq key select) writeMove (.op (.copy output output))) (.op (.bin .add index index one)))

def code : Code .standard 13 := .loop (.lt index size) step

structure Layout where
  length : ℕ
  source : ℕ
  stride : ℕ
  choice : ℕ
  firstWord : ℕ
  moveStride : ℕ

def sourceAt (l : Layout) (i : ℕ) : ℕ := l.source + i * l.stride
def moveAt (l : Layout) (i : ℕ) : ℕ := l.firstWord + i * l.moveStride

def record (l : Layout) (mem : ℕ → ℕ) (i : ℕ) : List ℕ :=
  if mem (sourceAt l i) = l.choice then [moveAt l i] else []

def moves (l : Layout) (mem : ℕ → ℕ) : List ℕ :=
  (List.range l.length).flatMap (record l mem)

structure Registers (l : Layout) (x : Data 13) : Prop where
  size_eq : x.regs size = l.length
  source_eq : x.regs source = l.source
  stride_eq : x.regs stride = l.stride
  choice_eq : x.regs select = l.choice
  first_eq : x.regs startWord = l.firstWord
  strideMove_eq : x.regs moveStride = l.moveStride
  unit_eq : x.regs one = 1

theorem length_le (l : Layout) (mem : ℕ → ℕ) (k : ℕ) :
    ((List.range k).flatMap (record l mem)).length ≤ k := by
  rw [List.length_flatMap]
  have h := List.sum_le_length_nsmul ((List.range k).map fun i => (record l mem i).length) 1 (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    unfold record
    split <;> simp)
  simpa using h

private theorem read_point {W : ℕ} (l : Layout) (x : Data 13) (hr : Registers l x)
    (hfit : Fits W (sourceAt l (x.regs index))) :
    let i := x.regs index
    let y := ((x.set offset (i * l.stride)).set addr (sourceAt l i)).set key (x.mem (sourceAt l i))
    ExecWithin W point x y 3 := by
  dsimp only [sourceAt] at hfit ⊢
  have hoff := hfit.of_le (Nat.le_add_left ..)
  unfold point
  ram_eval [hr.source_eq, hr.stride_eq, hfit, hoff]

private theorem write_point {W : ℕ} (l : Layout) (x : Data 13) (hr : Registers l x)
    (hword : Fits W (moveAt l (x.regs index))) (haddr : Fits W (x.regs output + 1)) :
    let i := x.regs index
    let p := x.regs output
    let y := (((x.set offset (i * l.moveStride)).set word (moveAt l i)).write p (moveAt l i)).set output (p + 1)
    ExecWithin W writeMove x y 4 := by
  dsimp only [moveAt] at hword ⊢
  have hoff := hword.of_le (Nat.le_add_left ..)
  unfold writeMove
  ram_eval [hr.first_eq, hr.strideMove_eq, hr.unit_eq, hoff, hword, haddr]

theorem exec {W out : ℕ} (l : Layout) (x : Data 13) (hr : Registers l x)
    (hi : x.regs index = 0) (ho : x.regs output = out)
    (hs : ∀ i < l.length, sourceAt l i < out) (hmoves : Fits W (moveAt l l.length))
    (hf : Fits W (out + l.length)) :
    ∃ y, ExecWithin W code x y (11 * l.length + 2) ∧ y.regs output = out + (moves l x.mem).length ∧
      Block.HoldsList out (moves l x.mem) y.mem ∧
      ∀ a, a < out ∨ out + (moves l x.mem).length ≤ a → y.mem a = x.mem a := by
  let R (z : Data 13) := Registers l z ∧ ∀ a < out, z.mem a = x.mem a
  have hstep (z : Data 13) (hz : R z) (hj : z.regs index < l.length)
      (hp : z.regs output = out + ((List.range (z.regs index)).flatMap (record l x.mem)).length) :
      ∃ y, ExecWithin W step z y 9 ∧ R y ∧ y.regs index = z.regs index + 1 ∧
        y.regs output = z.regs output + (record l x.mem (z.regs index)).length ∧
        Block.HoldsList (z.regs output) (record l x.mem (z.regs index)) y.mem ∧
        ∀ a, a < z.regs output ∨ z.regs output + (record l x.mem (z.regs index)).length ≤ a →
          y.mem a = z.mem a := by
    let j := z.regs index
    let p := z.regs output
    let s := sourceAt l j
    let v := moveAt l j
    let a := ((z.set offset (j * l.stride)).set addr s).set key (x.mem s)
    have hsrc : s < out := hs j hj
    have hval : z.mem s = x.mem s := hz.2 _ hsrc
    have ha : ExecWithin W point z a 3 := by
      have hsfit : Fits W s := hf.of_le (show s ≤ out + l.length from by omega)
      have hh := read_point l z hz.1 hsfit
      change ExecWithin W point z
        (((z.set offset (j * l.stride)).set addr s).set key (z.mem s)) 3 at hh
      simpa only [hval] using hh
    obtain ⟨hz₁, hz₂, hz₃, hz₄, hz₅, hz₆, hz₇⟩ := hz.1
    have hread : Registers l a := by
      constructor <;> simp +decide [a, Data.set_regs_of_ne, hz₁, hz₂, hz₃, hz₄, hz₅, hz₆, hz₇]
    have haddr : Fits W (p + 1) := hf.of_le (by
      have hl := length_le l x.mem j
      change p = out + ((List.range j).flatMap (record l x.mem)).length at hp
      have hj' : j < l.length := hj
      omega)
    have hinc : Fits W (j + 1) := hf.of_le (by omega)
    have hmv : Fits W v := hmoves.of_le (by
      unfold v moveAt
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _)
    have hap : a.regs output = p := by simp +decide [a, p, Data.set_regs_of_ne]
    have hai : a.regs index = j := by simp +decide [a, j, Data.set_regs_of_ne]
    by_cases he : x.mem s = l.choice
    · let b := (((a.set offset (j * l.moveStride)).set word v).write p v).set output (p + 1)
      let t := b.set index (j + 1)
      have hb : ExecWithin W writeMove a b 4 := by
        have hh := write_point l a hread (hai.symm ▸ hmv) (hap.symm ▸ haddr)
        simpa only [hai, hap] using hh
      have hbranch := hb.branch_pos (cond := .eq key select)
        (by simpa +decide [Cond.Holds, a, Data.set_regs_of_ne, hz₄] using he)
        (neg := .op (.copy output output))
      have hadd : ExecWithin (B := .standard) W (.op (.bin .add index index one)) b t 1 := by
        have hbi : b.regs index = j := by simp +decide [b, a, j, Data.set_regs_of_ne]
        have hb1 : b.regs one = 1 := by simp +decide [b, a, Data.set_regs_of_ne, hz₇]
        ram_eval [t, hbi, hb1, hinc]
      have hv : record l x.mem j = [v] := ite_eq_left he
      have hframe (q : ℕ) (hq : q ≠ p) : t.mem q = z.mem q := Data.write_mem_of_ne hq _
      refine ⟨t, (ha.seq (hbranch.seq hadd)).mono (by decide), ⟨?_, ?_⟩,
        by simp [t, j], ?_, ?_, ?_⟩
      · constructor <;> simp +decide [t, b, a, Data.set_regs_of_ne, hz₁,hz₂,hz₃,hz₄,hz₅,hz₆,hz₇]
      · intro q hq
        exact (hframe _ (by unfold p; omega)).trans (hz.2 q hq)
      · rw [show z.regs index = j from rfl, hv]
        simp +decide [t, b, p, Data.set_regs_of_ne]
      · rw [show z.regs index = j from rfl, hv]
        intro k
        have hk : k.val = 0 := by have := k.isLt; simp only [List.length_singleton] at this; omega
        change t.mem (p + k.val) = [v][k.val]
        simp only [hk, Nat.add_zero, List.getElem_cons_zero]
        exact Data.write_mem_self ..
      · intro q hq
        rw [show z.regs index = j from rfl, hv] at hq
        exact hframe q (by simp only [p, List.length_singleton] at *; omega)
    · let t := a.set index (j + 1)
      have hv : record l x.mem j = [] := ite_eq_right he
      have haEq : a.set output (a.regs output) = a := by cases a; simp [Data.set]
      have hskip : ExecWithin (B := .standard) W (.op (.copy output output)) a a 1 := by
        simpa only [haEq] using (ExecWithin.copy (B := .standard) (w := W) (x := a) (d := output) (s := output))
      have hbranch := hskip.branch_neg (cond := .eq key select)
        (by simpa +decide [Cond.Holds, a, Data.set_regs_of_ne, hz₄] using he) (pos := writeMove)
      have hadd : ExecWithin (B := .standard) W (.op (.bin .add index index one)) a t 1 := by
        ram_eval [t, hai, hread.unit_eq, hinc]
      refine ⟨t, (ha.seq (hbranch.seq hadd)).mono (by decide), ⟨?_, hz.2⟩,
        by simp [t, j], ?_, ?_, fun _ _ => rfl⟩
      · constructor <;> simp +decide [t, a, Data.set_regs_of_ne, hz₁,hz₂,hz₃,hz₄,hz₅,hz₆,hz₇]
      · rw [show z.regs index = j from rfl, hv, List.length_nil, Nat.add_zero]
        exact (Data.set_regs_of_ne (by decide : output ≠ index) _).trans hap
      · rw [show z.regs index = j from rfl, hv]
        exact Block.holdsList_nil _ _
  have hg := RAMDescriptorWriter.stream_exec index size output step (record l x.mem) R x
    ⟨hr, fun _ _ => rfl⟩ hi ho (fun _ hz => hz.1.size_eq) hstep
  obtain ⟨y, hy, _, hyOut, hyWords, hyMem⟩ := hg
  exact ⟨y, hy, hyOut, hyWords, hyMem⟩

end Rubik.Flat.Ternary.MoveScanRAM
