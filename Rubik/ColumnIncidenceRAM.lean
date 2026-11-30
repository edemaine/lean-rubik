module

public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Construct linked incidence lists by prepending one node per input
record. The input record stores a bucket index and an event index. -/

@[expose] public section

namespace Rubik.ColumnIncidenceRAM

open Cslib.WordRAM

abbrev cursor : Fin 14 := 0
abbrev limit : Fin 14 := 1
abbrev source : Fin 14 := 2
abbrev heads : Fin 14 := 3
abbrev nodes : Fin 14 := 4
abbrev one : Fin 14 := 5
abbrev two : Fin 14 := 6
abbrev input : Fin 14 := 7
abbrev bucket : Fin 14 := 8
abbrev headPtr : Fin 14 := 9
abbrev prev : Fin 14 := 10
abbrev entry : Fin 14 := 11
abbrev node : Fin 14 := 12
abbrev nextPtr : Fin 14 := 13

def step : Code .standard 14 := ram[
  input ← two * cursor;
  input ← source + input;
  bucket ← *input;
  headPtr ← heads + bucket;
  prev ← *headPtr;
  input ← input + one;
  entry ← *input;
  node ← two * cursor;
  node ← nodes + node;
  *node ← entry;
  nextPtr ← node + one;
  *nextPtr ← prev;
  *headPtr ← node;
  cursor ← cursor + one ]

def code : Code .standard 14 := .loop (.lt cursor limit) step

def headAt (start : ℕ) (keys : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if keys i = k then start + 2 * i else headAt start keys k i

structure Registers (x : Data 14) (src hBase nBase n : ℕ) : Prop where
  bound : x.regs limit = n
  inputBase : x.regs source = src
  bucketsBase : x.regs heads = hBase
  nodesBase : x.regs nodes = nBase
  oneWord : x.regs one = 1
  twoWord : x.regs two = 2

structure BucketMemory (mem : ℕ → ℕ) (hBase nBase buckets n : ℕ)
    (keys vals : ℕ → ℕ) : Prop where
  head : ∀ k < buckets, mem (hBase + k) = headAt nBase keys k n
  value : ∀ i < n, mem (nBase + 2 * i) = vals i
  next : ∀ i < n, mem (nBase + 2 * i + 1) = headAt nBase keys (keys i) i

/-- Create the buckets in one pass, preserving all input records and every
address outside the head and node arrays. -/
theorem exec {W src hBase nBase buckets n : ℕ} (x : Data 14) (keys vals : ℕ → ℕ)
    (hr : Registers x src hBase nBase n) (hc : x.regs cursor = 0)
    (hbetween : hBase + buckets ≤ nBase) (hinput : nBase + 2 * n ≤ src)
    (hspace : Fits W (src + 2 * n + 2)) (hv : ∀ i < n, keys i < buckets)
    (hin : ∀ i < n, x.mem (src + 2 * i) = keys i ∧ x.mem (src + 2 * i + 1) = vals i)
    (hzero : ∀ k < buckets, x.mem (hBase + k) = 0) :
    ∃ y, ExecWithin W code x y (16 * n + 2) ∧
      BucketMemory y.mem hBase nBase buckets n keys vals ∧
      ∀ a, (a < hBase ∨ hBase + buckets ≤ a) → (a < nBase ∨ nBase + 2 * n ≤ a) →
        y.mem a = x.mem a := by
  let P (i : ℕ) (y : Data 14) : Prop :=
    Registers y src hBase nBase n ∧ BucketMemory y.mem hBase nBase buckets i keys vals ∧
    ∀ a, (a < hBase ∨ hBase + buckets ≤ a) → (a < nBase ∨ nBase + 2 * i ≤ a) →
      y.mem a = x.mem a
  have hbody (y : Data 14) (hy : P (y.regs cursor) y) (hj : y.regs cursor < n) :
      ∃ z, ExecWithin W step y z 14 ∧ P (y.regs cursor + 1) z ∧
        z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨⟨hlim, hinBase, hhBase, hnBase, hone, htwo⟩, ⟨hhead, hvalue, hnext⟩, hmem⟩ := hy
    let j := y.regs cursor
    let k := keys j
    let h := hBase + k
    let p := headAt nBase keys k j
    let a := src + 2 * j
    let b := nBase + 2 * j
    have hk : k < buckets := hv j hj
    have hload : y.mem a = k := (hmem a (Or.inr (by dsimp [a]; omega))
      (Or.inr (by dsimp [a]; omega))).trans (hin j hj).1
    have hread : y.mem (a + 1) = vals j := (hmem (a + 1) (Or.inr (by dsimp [a]; omega))
      (Or.inr (by dsimp [a]; omega))).trans (hin j hj).2
    have hptr : y.mem h = p := hhead k hk
    have hoff : Fits W (2 * j) := hspace.of_le (by omega)
    have ha : Fits W a := hspace.of_le (by dsimp [a]; omega)
    have ha₁ : Fits W (a + 1) := hspace.of_le (by dsimp [a]; omega)
    have hb : Fits W b := hspace.of_le (by dsimp [b]; omega)
    have hb₁ : Fits W (b + 1) := hspace.of_le (by dsimp [b]; omega)
    have hh : Fits W h := hspace.of_le (by dsimp [h]; omega)
    have hi : Fits W (j + 1) := hspace.of_le (by omega)
    let z := (y.set input (2 * j)).set input a |>.set bucket k |>.set headPtr h
      |>.set prev p |>.set input (a + 1) |>.set entry (vals j) |>.set node (2 * j) |>.set node b
      |>.write b (vals j) |>.set nextPtr (b + 1) |>.write (b + 1) p |>.write h b
      |>.set cursor (j + 1)
    have he : ExecWithin W step y z 14 := by
      unfold step
      ram_eval [z, j, k, h, p, a, b, hlim, hinBase, hhBase, hnBase, hone, htwo,
        hload, hread, hptr, hoff, ha, ha₁, hb, hb₁, hh, hi]
    have hm : z.mem = Function.update (Function.update (Function.update y.mem b (vals j)) (b + 1) p) h b := rfl
    have hf (v : ℕ) (h₁ : v ≠ h) (h₂ : v ≠ b + 1) (h₃ : v ≠ b) : z.mem v = y.mem v := by
      rw [hm, Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne h₃]
    have hzReg : Registers z src hBase nBase n := by
      exact ⟨by simpa +decide [z] using hlim, by simpa +decide [z] using hinBase,
        by simpa +decide [z] using hhBase, by simpa +decide [z] using hnBase,
        by simpa +decide [z] using hone, by simpa +decide [z] using htwo⟩
    have hbounds : h < nBase ∧ nBase ≤ b := by dsimp [h, b]; omega
    refine ⟨z, he, ⟨hzReg, ⟨?_, ?_, ?_⟩, ?_⟩, by simp +decide [z, j]⟩
    · intro d hd
      change z.mem (hBase + d) = headAt nBase keys d (j + 1)
      rw [headAt]
      by_cases hdk : k = d
      · subst d
        rw [ite_eq_left (rfl : keys j = k)]
        exact Function.update_self _ _ _
      · rw [ite_eq_right (show keys j ≠ d from hdk), hf]
        · exact hhead d hd
        · dsimp [h]; omega
        · dsimp [b]; omega
        · dsimp [b]; omega
    · intro i hi
      by_cases hij : i = j
      · subst i
        change z.mem b = vals j
        rw [hm, Function.update_of_ne (by omega : b ≠ h), Function.update_of_ne (by omega : b ≠ b + 1)]
        exact Function.update_self _ _ _
      · rw [hf]
        · exact hvalue i (by omega)
        · omega
        · dsimp [b]; omega
        · dsimp [b]; omega
    · intro i hi
      by_cases hij : i = j
      · subst i
        change z.mem (b + 1) = p
        rw [hm, Function.update_of_ne (by omega : b + 1 ≠ h)]
        exact Function.update_self _ _ _
      · rw [hf]
        · exact hnext i (by omega)
        · omega
        · dsimp [b]; omega
        · dsimp [b]; omega
    · intro v hbefore hafter
      have hh' : v ≠ h := by dsimp [h]; omega
      rw [hf v hh' (by dsimp [b]; omega) (by dsimp [b]; omega)]
      exact hmem v hbefore (by omega)
  have hstart : P (x.regs cursor) x := by
    rw [hc]
    exact ⟨hr, ⟨hzero, fun _ hi => (Nat.not_lt_zero _ hi).elim,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩, fun _ _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1.bound) hbody (by omega) hstart
  exact ⟨y, by simpa [code, hc, Nat.mul_comm] using he, hy.2⟩

/-- The nodes of a bucket in their traversal order. A nonzero pointer stores
the event at the first cell and the next pointer at the second. -/
inductive Chain (mem : ℕ → ℕ) : ℕ → List ℕ → Prop
  | nil : Chain mem 0 []
  | cons {a : ℕ} {rest : List ℕ} (ha : a ≠ 0) :
    Chain mem (mem (a + 1)) rest → Chain mem a (mem a :: rest)

def bucketEntries (keys vals : ℕ → ℕ) (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 => if keys i = k then vals i :: bucketEntries keys vals k i else bucketEntries keys vals k i

theorem bucketEntries_eq (keys vals : ℕ → ℕ) (k n : ℕ) :
    bucketEntries keys vals k n = ((List.range n).reverse.filter fun i => decide (keys i = k)).map vals := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bucketEntries, List.range_succ, List.reverse_append]
    by_cases h : keys n = k <;> simp [h, ih]

private theorem chain_at {mem : ℕ → ℕ} {nBase n : ℕ} (keys vals : ℕ → ℕ)
    (hbase : 0 < nBase) (hval : ∀ i < n, mem (nBase + 2 * i) = vals i)
    (hnext : ∀ i < n, mem (nBase + 2 * i + 1) = headAt nBase keys (keys i) i)
    (k : ℕ) :
    Chain mem (headAt nBase keys k n) (bucketEntries keys vals k n) := by
  induction n with
  | zero => exact Chain.nil
  | succ n ih =>
    have hc := ih (fun i hi => hval i (by omega)) (fun i hi => hnext i (by omega))
    rw [headAt, bucketEntries]
    by_cases h : keys n = k
    · rw [ite_eq_left h, ite_eq_left h, ← hval n (by omega)]
      apply Chain.cons (by omega)
      rw [hnext n (by omega), h]
      exact hc
    · rw [ite_eq_right h, ite_eq_right h]
      exact hc

theorem BucketMemory.chain {mem : ℕ → ℕ} {hBase nBase buckets n : ℕ} {keys vals : ℕ → ℕ}
    (h : BucketMemory mem hBase nBase buckets n keys vals) (hn : 0 < nBase) (k : ℕ) (hk : k < buckets) :
    Chain mem (mem (hBase + k)) (bucketEntries keys vals k n) := by
  rw [h.head k hk]
  exact chain_at keys vals hn h.value h.next k

end Rubik.ColumnIncidenceRAM
