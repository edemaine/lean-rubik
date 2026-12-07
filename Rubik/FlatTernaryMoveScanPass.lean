module

public import Rubik.FlatTernaryMoveScanRAM
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Concatenate a series of scans into one packed move word. The
preparation recipes and the compensating row words use this emitter. -/

@[expose] public section

namespace Rubik.Flat.Ternary.MoveScanPass

open Cslib.WordRAM MoveScanRAM

def bank (i : Fin 13) : Fin 16 := Fin.castLE (by decide) i
private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev cursor : Fin 16 := 13
abbrev stop : Fin 16 := 14
abbrev unit : Fin 16 := 15
abbrev dest := bank output

def fields (l : Layout) : List (Fin 16 × ℕ) :=
  [(bank index, 0), (bank size, l.length), (bank source, l.source),
   (bank stride, l.stride), (bank select, l.choice), (bank startWord, l.firstWord),
   (bank moveStride, l.moveStride), (bank one, 1)]

def registers : List (Fin 16) := (fields ⟨0, 0, 0, 0, 0, 0⟩).map Prod.fst
abbrev body : Code .standard 16 := MoveScanRAM.code.rename bank
def code : Code .standard 16 := RAMRegisterHeader.stream cursor stop unit registers body

def words (layouts : ℕ → Layout) (mem : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (List.range k).flatMap fun i => moves (layouts i) mem

private theorem prefix_le (layouts : ℕ → Layout) (mem : ℕ → ℕ) (m k : ℕ)
    (h : ∀ i < k, (layouts i).length ≤ m) : (words layouts mem k).length ≤ k * m := by
  rw [words, List.length_flatMap]
  have hsum := List.sum_le_length_nsmul ((List.range k).map fun i => (moves (layouts i) mem).length)
    m (by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      exact (length_le _ _ _).trans (h i (List.mem_range.mp hi)))
  simpa [nsmul_eq_mul] using hsum

theorem exec {W m n base out : ℕ} (layouts : ℕ → Layout) (x : Data 16)
    (hsize : ∀ i < n, (layouts i).length ≤ m)
    (hread : ∀ i < n, ∀ j < (layouts i).length, sourceAt (layouts i) j < out)
    (hmove : ∀ i < n, Fits W (moveAt (layouts i) (layouts i).length))
    (hdesc : base + n * 8 ≤ out) (hfit : Fits W (out + n * m))
    (hheaders : ∀ i < n, Block.HoldsList (base + i * 8) ((fields (layouts i)).map Prod.snd) x.mem)
    (hstart : x.regs cursor = base) (hstop : x.regs stop = base + n * 8)
    (h1 : x.regs unit = 1) (hout : x.regs dest = out) :
    ∃ y, ExecWithin W code x y ((11 * m + 21) * n + 2) ∧
      y.regs dest = out + (words layouts x.mem n).length ∧
      Block.HoldsList out (words layouts x.mem n) y.mem ∧ ∀ a < out, y.mem a = x.mem a := by
  let P (i : ℕ) (z : Data 16) :=
    z.regs dest = out + (words layouts x.mem i).length ∧
    Block.HoldsList out (words layouts x.mem i) z.mem ∧ ∀ a < out, z.mem a = x.mem a
  have hstep (i : Fin n) (z a : Data 16) (hz : P i.val z) (hm : a.mem = z.mem)
      (hkeep : ∀ j, j ≠ cursor → j ∉ registers → a.regs j = z.regs j)
      (hf : ∀ p ∈ fields (layouts i.val), a.regs p.1 = p.2) :
      ∃ y, ExecWithin W body a y (11 * m + 2) ∧ P (i.val + 1) y ∧
        y.regs cursor = a.regs cursor ∧ y.regs stop = a.regs stop ∧ y.regs unit = a.regs unit := by
    let l := layouts i.val
    let p := out + (words layouts x.mem i.val).length
    have hd : a.regs dest = p := (hkeep _ (by decide) (by decide)).trans hz.1
    have hr : Registers l (a.comap bank) :=
      ⟨hf (bank size, l.length) (by simp [fields, l]), hf (bank source, l.source) (by simp [fields, l]),
        hf (bank stride, l.stride) (by simp [fields, l]), hf (bank select, l.choice) (by simp [fields, l]),
        hf (bank startWord, l.firstWord) (by simp [fields, l]),
        hf (bank moveStride, l.moveStride) (by simp [fields, l]), hf (bank one, 1) (by simp [fields])⟩
    have hle : l.length ≤ m := hsize _ i.isLt
    have hroom : Fits W (p + l.length) := by
      have hh := prefix_le layouts x.mem m i.val (fun j hj => hsize j (hj.trans i.isLt))
      have hb := Nat.mul_le_mul_right m (show i.val + 1 ≤ n from i.isLt)
      rw [Nat.add_mul, Nat.one_mul] at hb
      apply hfit.of_le
      unfold p
      omega
    have hsrc (j : ℕ) (hj : j < l.length) : sourceAt l j < out := hread i.val i.isLt j hj
    obtain ⟨y, hy, ⟨hyOut, hyWord, hyMem⟩, hyReg⟩ := ExecWithin.rename_post bank_injective
      (MoveScanRAM.exec l (a.comap bank) hr (hf (bank index, 0) (by simp [fields])) hd
        (fun j hj => (hsrc j hj).trans_le (Nat.le_add_right ..)) (hmove i.val i.isLt) hroom)
    have hsame : moves l a.mem = moves l x.mem := by
      apply List.flatMap_congr
      intro j hj
      have he : a.mem (sourceAt l j) = x.mem (sourceAt l j) :=
        (congrFun hm _).trans (hz.2.2 _ (hsrc j (List.mem_range.mp hj)))
      simp [record, he]
    change y.regs dest = p + (moves l a.mem).length at hyOut
    change Block.HoldsList p (moves l a.mem) y.mem at hyWord
    rw [hsame] at hyOut hyWord
    have hbefore : Block.HoldsList out (words layouts x.mem i.val) y.mem := by
      apply hz.2.1.frame
      intro b _ hb
      exact (hyMem b (.inl hb)).trans (congrFun hm b)
    have happ : words layouts x.mem (i.val + 1) = words layouts x.mem i.val ++ moves l x.mem := by
      simp only [words, List.range_succ, List.flatMap_append, List.flatMap_singleton, l]
    have hu (r : Fin 16) (hr : 13 ≤ r.val) : y.regs r = a.regs r := hyReg _ (fun k he => by
      have hk := congrArg Fin.val he
      change k.val = r.val at hk
      omega)
    refine ⟨y, hy.mono (by omega), ⟨?_, ?_, ?_⟩, hu _ (by decide), hu _ (by decide), hu _ (by decide)⟩
    · rw [hyOut, happ, List.length_append, Nat.add_assoc]
    · rw [happ]
      exact hbefore.append hyWord
    · intro b hb
      exact (hyMem b (.inl (hb.trans_le (Nat.le_add_right ..)))).trans
        ((congrFun hm b).trans (hz.2.2 b hb))
  let remaining (i : ℕ) := (11 * m + 21) * (n - i)
  obtain ⟨y, hy, hP⟩ := RAMRegisterHeader.exec_stream cursor stop unit registers body
    (fun i : Fin n => fields (layouts i.val)) P (fun _ => 11 * m + 2) remaining x
    (by decide) (by decide) (by decide) (fun _ => rfl) (by decide)
    (hfit.of_le (hdesc.trans (Nat.le_add_right ..)))
    (by
      intro j hj
      change 19 + (11 * m + 2) + remaining (j + 1) ≤ remaining j
      unfold remaining
      rw [show n - j = n - (j + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega)
    (by
      intro i z hz
      apply (hheaders i.val i.isLt).frame
      intro b _ hb
      change b < base + i.val * 8 + 8 at hb
      have hi := i.isLt
      exact hz.2.2 b (by omega))
    (fun i z a hz hm _ _ _ hkeep hf => hstep i z a hz hm hkeep hf)
    (by decide) (by decide)
    (⟨hout, Block.holdsList_nil _ _, fun _ _ => rfl⟩ : P 0 x)
    hstart hstop h1
  exact ⟨y, by simpa only [code, remaining, Nat.sub_zero] using hy, hP⟩

end Rubik.Flat.Ternary.MoveScanPass
