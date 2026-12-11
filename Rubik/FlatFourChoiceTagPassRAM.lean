module

public import Rubik.FlatFourChoiceTagRAM
public import Rubik.FlatFourChoiceRoutePassRAM
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Run the local preparation lookup on all rows of the board. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.TagPassRAM

open Cslib.WordRAM
open Conjugated (parity)

def bank (i : Fin 13) : Fin 16 := Fin.castLE (by decide) i
private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev cursor : Fin 16 := 13
abbrev stop : Fin 16 := 14
abbrev one : Fin 16 := 15

abbrev r (i : Fin 9) := bank (TagRAM.bank i)

def parityBase (tbl u i : ℕ) : ℕ :=
  tbl + 192 * (2 * (parity (i / wide u)).toNat + (parity (i / dense u)).toNat)

def fields (m u src picks out tbl i : ℕ) : List (Fin 16 × ℕ) :=
  [(r RowFlagsRAM.limit, m), (r RowFlagsRAM.source, src + i * m), (r RowFlagsRAM.target, out + i * m),
   (r RowFlagsRAM.one, 1), (r RowFlagsRAM.index, 0), (bank TagRAM.selected, picks + i),
   (bank TagRAM.parityTable, parityBase tbl u i)]

def registers : List (Fin 16) := (fields 0 0 0 0 0 0 0).map Prod.fst
abbrev body : Code .standard 16 := TagRAM.code.rename bank
def code : Code .standard 16 := RAMRegisterHeader.stream cursor stop one registers body

structure Input {m u : ℕ} (q : Board (Fin m) (Fin m)) (W base src picks out tbl : ℕ)
    (x : Data 16) : Prop where
  headerSpace : base + m * 7 ≤ out
  sourceSpace : src + m * m ≤ out
  picksSpace : picks + m ≤ out
  tableSpace : tbl + 768 ≤ out
  fit : Fits W (out + m * m)
  start : x.regs cursor = base
  finish : x.regs stop = base + m * 7
  step : x.regs one = 1
  headers : ∀ i : Fin m, Block.HoldsList (base + i.val * 7)
    ((fields m u src picks out tbl i.val).map Prod.snd) x.mem
  orbits : ∀ i j : Fin m, x.mem (src + i.val * m + j.val) = RowFlagsRAM.encodeOrbit (q i j)
  choices : ∀ i : Fin m, x.mem (picks + i.val) = (Deterministic.preparation q u i).val
  table : ∀ (p r : Bool) (a : Fin 12) (w : ℕ), w < 16 →
    x.mem (tbl + 192 * (2 * p.toNat + r.toNat) + 16 * a.val + w) = TagRAM.entry p r a w

theorem exec {m u W base src picks out tbl : ℕ} (q : Board (Fin m) (Fin m)) (x : Data 16)
    (h : Input (u := u) q W base src picks out tbl x) (hm : 0 < m) :
    ∃ y, ExecWithin W code x y (32 * m ^ 2 + 2) ∧
      (∀ i j : Fin m, y.mem (RoutePassRAM.taggedSlot out i j) =
        RouteLabelsRAM.taggedOrbit (parity (i.val / wide u)) (parity (i.val / dense u))
          (Deterministic.prepared q u i j)) ∧
      ∀ a < out, y.mem a = x.mem a := by
  let P (k : ℕ) (y : Data 16) :=
    (∀ i j : Fin m, i.val < k → y.mem (RoutePassRAM.taggedSlot out i j) =
      RouteLabelsRAM.taggedOrbit (parity (i.val / wide u)) (parity (i.val / dense u))
        (Deterministic.prepared q u i j)) ∧
    ∀ a < out, y.mem a = x.mem a
  have hrange (i : Fin m) : i.val * m + m ≤ m * m := by
    simpa only [Nat.add_mul, Nat.one_mul] using
      Nat.mul_le_mul_right m (show i.val + 1 ≤ m from i.isLt)
  have htable (i : Fin m) : parityBase tbl u i.val + 192 ≤ out := by
    unfold parityBase
    have hs := h.tableSpace
    cases parity (i.val / wide u) <;> cases parity (i.val / dense u) <;> simp <;> omega
  have hbody (i : Fin m) (z a : Data 16) (hz : P i.val z) (hm' : a.mem = z.mem)
      (hf : ∀ p ∈ fields m u src picks out tbl i.val, a.regs p.1 = p.2) :
      ∃ y, ExecWithin W body a y (9 * m + 6) ∧ P (i.val + 1) y ∧
        y.regs cursor = a.regs cursor ∧ y.regs stop = a.regs stop ∧ y.regs one = a.regs one := by
    let d := src + i.val * m
    let b := out + i.val * m
    let p := parityBase tbl u i.val
    have hreg : TagRAM.Registers (a.comap bank) m d b (picks + i.val) p :=
      ⟨hf (r RowFlagsRAM.limit, m) (by simp [fields]),
        hf (r RowFlagsRAM.source, d) (by simp [fields, d]),
        hf (r RowFlagsRAM.target, b) (by simp [fields, b]),
        hf (r RowFlagsRAM.one, 1) (by simp [fields]),
        hf (r RowFlagsRAM.index, 0) (by simp [fields]),
        hf (bank TagRAM.selected, picks + i.val) (by simp [fields]),
        hf (bank TagRAM.parityTable, p) (by simp [fields, p])⟩
    have hread (p : ℕ) (hp : p < out) : a.mem p = x.mem p :=
      (congrFun hm' p).trans (hz.2 p hp)
    have h₀ : d + m ≤ out := by unfold d; have := hrange i; have := h.sourceSpace; omega
    have hi := i.isLt
    have hreadPick : a.mem (picks + i.val) = (Deterministic.preparation q u i).val := by
      rw [hread _ (by have := h.picksSpace; omega)]
      exact h.choices i
    obtain ⟨y, hy, ⟨hyData, hyMem⟩, hyReg⟩ := ExecWithin.rename_post bank_injective
      (TagRAM.exec (u := u) q i (Deterministic.preparation q u i) (a.comap bank) hreg
        (h₀.trans (Nat.le_add_right ..)) ((htable i).trans (Nat.le_add_right ..))
        (h.fit.of_le (by unfold b; have := hrange i; omega)) hreadPick
        (fun j => (hread _ (by have := j.isLt; omega)).trans (h.orbits i j))
        (fun k w hw => by
          have hk := k.isLt
          simp only [Data.comap_mem]
          rw [hread (p + 16 * k.val + w) (by have hp : p + 192 ≤ out := htable i; omega)]
          exact h.table _ _ _ _ hw))
    have hkeep (r : Fin 16) (hr : 13 ≤ r.val) : y.regs r = a.regs r := hyReg _ (fun s he => by
      have hv := congrArg Fin.val he
      change s.val = r.val at hv
      omega)
    refine ⟨y, hy, ⟨?_, ?_⟩, hkeep _ (by decide), hkeep _ (by decide), hkeep _ (by decide)⟩
    · intro k j hk
      by_cases he : k = i
      · subst k
        exact hyData j
      · have hne : k.val ≠ i.val := fun h => he (Fin.ext h)
        have hk' : k.val < i.val := by omega
        have hs := Nat.mul_le_mul_right m (show k.val + 1 ≤ i.val from hk')
        rw [Nat.add_mul, Nat.one_mul] at hs
        let p := RoutePassRAM.taggedSlot out k j
        have hp : p < b := by have := j.isLt; unfold p b RoutePassRAM.taggedSlot; omega
        exact (hyMem p (by omega)).trans ((congrFun hm' p).trans (hz.1 k j hk'))
    · intro p hp
      exact (hyMem p (by unfold b; omega)).trans (hread p hp)
  let remaining (i : ℕ) := (9 * m + 23) * (m - i)
  obtain ⟨y, hy, hyP⟩ := RAMRegisterHeader.exec_stream cursor stop one registers body
    (fun i : Fin m => fields m u src picks out tbl i.val) P (fun _ => 9 * m + 6)
    remaining x (by decide) (by decide) (by decide) (fun _ => rfl) (by decide)
    (h.fit.of_le (h.headerSpace.trans (Nat.le_add_right ..)))
    (by
      intro j hj
      change 17 + (9 * m + 6) + remaining (j + 1) ≤ remaining j
      unfold remaining
      rw [show m - j = m - (j + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega)
    (by
      intro i z hz
      apply (h.headers i).frame
      intro p _ hp
      change p < base + i.val * 7 + 7 at hp
      have hi := i.isLt
      have := h.headerSpace
      exact hz.2 p (by omega))
    (fun i z a hz hm _ _ _ _ hf => hbody i z a hz hm hf)
    (by decide) (by decide) (⟨by simp, fun _ _ => rfl⟩ : P 0 x) h.start h.finish h.step
  have htime : remaining 0 + 2 ≤ 32 * m ^ 2 + 2 := by
    have h₁ := Nat.le_mul_of_pos_right m hm
    calc
      _ = 9 * (m * m) + 23 * m + 2 := by simp [remaining]; ring
      _ ≤ _ := by rw [pow_two]; omega
  exact ⟨y, hy.mono htime, fun i j => hyP.1 i j i.isLt, hyP.2⟩

end Rubik.Flat.FourChoice.TagPassRAM
