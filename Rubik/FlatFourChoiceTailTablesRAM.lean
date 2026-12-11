module

public import Rubik.FlatFourChoiceGeometryTime
public import Rubik.RAMRegisterHeader
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Fill the three size-dependent conditional-score tables. Their
addresses depend on the widths and their values use the same recurrence. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.TailTablesRAM

open Cslib.WordRAM Rubik.Flat.Ternary.TailTableRAM

def bank (i : Fin 15) : Fin 18 := Fin.castLE (by decide) i
private theorem bank_inj : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev cursor : Fin 18 := 15
abbrev stop : Fin 18 := 16
abbrev unit : Fin 18 := 17

def slotSize (u : ℕ) : ℕ := length (wide u) (wide u)
def tableBase (base u : ℕ) (k : Fin 3) : ℕ := base + k.val * slotSize u

def fields (base u : ℕ) (k : Fin 3) : List (Fin 18 × ℕ) :=
  [(bank index, 0), (bank limit, length (cap k u) (wide u)),
   (bank Rubik.Flat.Ternary.TailTableRAM.base, tableBase base u k), (bank stride, cap k u + 2),
   (bank cutoff, cap k u), (bank incrementing, RowSelection.yes k),
   (bank stationary, 12 - RowSelection.yes k), (bank one, 1)]

def registers : List (Fin 18) := (fields 0 0 0).map Prod.fst
abbrev body : Code .standard 18 := Rubik.Flat.Ternary.TailTableRAM.code.rename bank
def code : Code .standard 18 := RAMRegisterHeader.stream cursor stop unit registers body

theorem cap_le (k : Fin 3) (u : ℕ) : cap k u ≤ wide u := by
  fin_cases k <;> simp [cap, wide] <;> omega

private theorem len_le (u : ℕ) (k : Fin 3) : length (cap k u) (wide u) ≤ slotSize u :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (cap_le k u) _)

private theorem slot_end (base u : ℕ) (k : Fin 3) :
    tableBase base u k + length (cap k u) (wide u) ≤ base + 3 * slotSize u := by
  have h := Nat.mul_le_mul_right (slotSize u) (show k.val + 1 ≤ 3 from k.isLt)
  rw [Nat.add_mul, Nat.one_mul] at h
  have hc := len_le u k
  unfold tableBase
  omega

private theorem disjoint (base u : ℕ) (a b : Fin 3) (i : ℕ)
    (hi : i < length (cap a u) (wide u)) (he : a ≠ b) :
    ¬(tableBase base u b ≤ tableBase base u a + i ∧
      tableBase base u a + i < tableBase base u b + length (cap b u) (wide u)) := by
  have ha := len_le u a
  have hb := len_le u b
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => he (Fin.ext h)) with h | h
  · have hh := Nat.mul_le_mul_right (slotSize u) (show a.val + 1 ≤ b.val from h)
    rw [Nat.add_mul, Nat.one_mul] at hh
    unfold tableBase
    omega
  · have hh := Nat.mul_le_mul_right (slotSize u) (show b.val + 1 ≤ a.val from h)
    rw [Nat.add_mul, Nat.one_mul] at hh
    unfold tableBase
    omega

theorem exec {m u W base desc : ℕ} (x : Data 18) (hw : wide u ≤ m)
    (hspace : Fits W (base + 3 * slotSize u)) (hword : Fits W (12 + 12 ^ wide u))
    (hdesc : desc + 24 ≤ base)
    (hheaders : ∀ k : Fin 3, Block.HoldsList (desc + k.val * 8) ((fields base u k).map Prod.snd) x.mem)
    (hstart : x.regs cursor = desc) (hstop : x.regs stop = desc + 24) (h1 : x.regs unit = 1) :
    ∃ y, ExecWithin W code x y (108 * (m + 1) ^ 2 + 65) ∧
      (∀ k : Fin 3, ∀ t ≤ wide u, ∀ c ≤ cap k u + 1,
        y.mem (tableBase base u k + t * (cap k u + 2) + c) =
          Rubik.Flat.Ternary.TailChoice.ways (RowSelection.yes k) (cap k u) t c) ∧
      ∀ a, a < base ∨ base + 3 * slotSize u ≤ a → y.mem a = x.mem a := by
  let P (j : ℕ) (z : Data 18) :=
    (∀ k : Fin 3, k.val < j → ∀ i < length (cap k u) (wide u),
      z.mem (tableBase base u k + i) = entry (RowSelection.yes k) (cap k u) i) ∧
    ∀ a, a < base ∨ base + 3 * slotSize u ≤ a → z.mem a = x.mem a
  let cost := 18 * slotSize u + 2
  have hbody (k : Fin 3) (z a : Data 18) (hz : P k.val z) (hm : a.mem = z.mem)
      (hf : ∀ p ∈ fields base u k, a.regs p.1 = p.2) :
      ∃ y, ExecWithin W body a y cost ∧ P (k.val + 1) y ∧
        y.regs cursor = a.regs cursor ∧ y.regs stop = a.regs stop ∧ y.regs unit = a.regs unit := by
    have hr : Registers (a.comap bank) (tableBase base u k) (RowSelection.yes k) (cap k u) (wide u) :=
      ⟨hf (bank Rubik.Flat.Ternary.TailTableRAM.base, tableBase base u k) (by simp [fields]),
        hf (bank stride, cap k u + 2) (by simp [fields]),
        hf (bank limit, length (cap k u) (wide u)) (by simp [fields]),
        hf (bank cutoff, cap k u) (by simp [fields]),
        hf (bank incrementing, RowSelection.yes k) (by simp [fields]),
        hf (bank stationary, 12 - RowSelection.yes k) (by simp [fields]),
        hf (bank one, 1) (by simp [fields])⟩
    have hyes : RowSelection.yes k ≤ 12 := by unfold RowSelection.yes; have := k.isLt; omega
    obtain ⟨y, hy, ⟨_, hyCells, hyMem⟩, hyReg⟩ := ExecWithin.rename_post bank_inj
      (Rubik.Flat.Ternary.TailTableRAM.exec (a.comap bank) hr (hf (bank index, 0) (by simp [fields])) hyes
        (hspace.of_le (slot_end base u k)) hword)
    have hkeep (r : Fin 18) (hr : 15 ≤ r.val) : y.regs r = a.regs r := hyReg _ (fun i he => by
      have hv := congrArg Fin.val he
      change i.val = r.val at hv
      omega)
    refine ⟨y, hy.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ (len_le u k)) _),
      ⟨?_, ?_⟩, hkeep _ (by decide), hkeep _ (by decide), hkeep _ (by decide)⟩
    · intro a ha i hi
      by_cases he : a = k
      · subst a
        exact hyCells i hi
      · have hat : a.val < k.val := by have : a.val ≠ k.val := fun hh => he (Fin.ext hh); omega
        exact (hyMem _ (disjoint base u a k i hi he)).trans ((congrFun hm _).trans (hz.1 a hat i hi))
    · intro p hp
      have hend := slot_end base u k
      have hbase : base ≤ tableBase base u k := Nat.le_add_right ..
      exact (hyMem p (by rcases hp with h | h <;> omega)).trans ((congrFun hm _).trans (hz.2 p hp))
  let remaining (i : ℕ) := (18 * slotSize u + 21) * (3 - i)
  obtain ⟨y, hy, hP⟩ := RAMRegisterHeader.exec_stream cursor stop unit registers body
    (fields base u) P (fun _ => cost) remaining x
    (by decide) (by decide) (by decide) (fun _ => rfl) (by decide) (hspace.of_le (by change desc + 24 ≤ _; omega))
    (by
      intro j hj
      change 19 + cost + remaining (j + 1) ≤ remaining j
      rw [show remaining j = remaining (j + 1) + (18 * slotSize u + 21) by
        unfold remaining
        rw [show 3 - j = 3 - (j + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]]
      unfold cost
      omega)
    (by
      intro k z hz
      apply (hheaders k).frame
      intro a _ ha
      have hk := k.isLt
      change a < desc + k.val * 8 + 8 at ha
      exact hz.2 a (.inl (by omega)))
    (fun k z a hz hm _ _ _ _ hf => hbody k z a hz hm hf)
    (by decide) (by decide) (⟨by simp, fun _ _ => rfl⟩ : P 0 x) hstart hstop h1
  have hsl : slotSize u ≤ 2 * (m + 1) ^ 2 := by
    unfold slotSize length
    calc
      _ ≤ (m + 1) * (2 * (m + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have htime : remaining 0 + 2 ≤ 108 * (m + 1) ^ 2 + 65 := by
    calc
      _ = 54 * slotSize u + 65 := by simp [remaining]; ring
      _ ≤ _ := by omega
  refine ⟨y, hy.mono htime, ?_, hP.2⟩
  intro k t ht c hc
  let s := cap k u + 2
  let i := t * s + c
  have hcs : c < s := by unfold s; omega
  have hlt : i < length (cap k u) (wide u) := by
    have he := Nat.mul_le_mul_right s (show t + 1 ≤ wide u + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at he
    change i < (wide u + 1) * s
    unfold i
    omega
  have hdiv : i / s = t := by
    have hp : 0 < s := by unfold s; omega
    unfold i
    rw [Nat.mul_comm t s, Nat.mul_add_div hp, Nat.div_eq_of_lt hcs, Nat.add_zero]
  have hmod : i % s = c := by
    unfold i
    rw [Nat.mul_comm t s, Nat.mul_add_mod, Nat.mod_eq_of_lt hcs]
  rw [Nat.add_assoc, show t * (cap k u + 2) + c = i from rfl, hP.1 k k.isLt i hlt, entry]
  change Rubik.Flat.Ternary.TailChoice.ways (RowSelection.yes k) (cap k u) (i / s) (i % s) = _
  rw [hdiv, hmod]

end Rubik.Flat.FourChoice.TailTablesRAM
