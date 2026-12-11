module

public import Rubik.FlatFourChoiceRouteLabelsRAM
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Prepare the orbit in each cell of a row and attach its two strip
parities. A fixed table covers the local orbit actions. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.TagRAM

open Cslib.WordRAM
open RouteLabelsRAM (taggedOrbit)

def entry (p r : Bool) (a : Fin 12) (w : ℕ) : ℕ :=
  taggedOrbit p r (Sparse.sample a (RowFlagsRAM.decodeOrbit w))

def bank (i : Fin 9) : Fin 13 := Fin.castLE (by decide) i
private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev selected : Fin 13 := 9
abbrev parityTable : Fin 13 := 10
abbrev offset : Fin 13 := 11
abbrev span : Fin 13 := 12
abbrev table := bank RowFlagsRAM.table

def setup : Code .standard 13 := ram[
  offset ← *selected;
  span ← #16;
  offset ← offset * span;
  table ← parityTable + offset ]

def code : Code .standard 13 := .seq setup (RowFlagsRAM.code.rename bank)

structure Registers (x : Data 13) (m src out pickAddr base : ℕ) : Prop where
  limit_eq : (x.comap bank).regs RowFlagsRAM.limit = m
  source_eq : (x.comap bank).regs RowFlagsRAM.source = src
  target_eq : (x.comap bank).regs RowFlagsRAM.target = out
  one_eq : (x.comap bank).regs RowFlagsRAM.one = 1
  index_eq : (x.comap bank).regs RowFlagsRAM.index = 0
  pick_eq : x.regs selected = pickAddr
  base_eq : x.regs parityTable = base

/-- Read the stored preparation and tag every orbit of the row. -/
theorem exec {W m u src out pickAddr base : ℕ} (q : Board (Fin m) (Fin m)) (i : Fin m)
    (pick : Fin 12) (x : Data 13) (hr : Registers x m src out pickAddr base)
    (hsrc : src + m ≤ out) (ht : base + 192 ≤ out) (hout : Fits W (out + m))
    (hp : x.mem pickAddr = pick.val)
    (hrow : ∀ j : Fin m, x.mem (src + j.val) = RowFlagsRAM.encodeOrbit (q i j))
    (htbl : ∀ a : Fin 12, ∀ w < 16, x.mem (base + 16 * a.val + w) =
      entry (Conjugated.parity (i.val / wide u)) (Conjugated.parity (i.val / dense u)) a w) :
    ∃ y, ExecWithin W code x y (9 * m + 6) ∧
      (∀ j : Fin m, y.mem (out + j.val) =
        taggedOrbit (Conjugated.parity (i.val / wide u)) (Conjugated.parity (i.val / dense u))
          (Sparse.sample pick (q i j))) ∧
      ∀ a, ¬(out ≤ a ∧ a < out + m) → y.mem a = x.mem a := by
  let disp := 16 * pick.val
  let atTable := base + disp
  let a := (((x.set offset pick.val).set span 16).set offset disp).set table atTable
  have hdisp : disp + 16 ≤ 192 := by have := pick.isLt; unfold disp; omega
  have hfit := hout.of_le (show 16 ≤ out + m by omega)
  have ht' : atTable + 16 ≤ out := by unfold atTable; omega
  have hsetup : ExecWithin W setup x a 4 := by
    have hDisp := hout.of_le (show disp ≤ out + m by omega)
    have hTable := hout.of_le (show atTable ≤ out + m by omega)
    unfold setup
    ram_eval [a, disp, atTable, hr.pick_eq, hr.base_eq, hp, hfit, hDisp, hTable,
      Nat.mul_comm pick.val 16]
  have ha : RowFlagsRAM.Registers (a.comap bank) m src out atTable :=
    ⟨by simpa +decide [a, Data.comap, bank] using hr.limit_eq,
      by simpa +decide [a, Data.comap, bank] using hr.source_eq,
      by simpa +decide [a, Data.comap, bank] using hr.target_eq,
      by simp [a, table, Data.comap],
      by simpa +decide [a, Data.comap, bank] using hr.one_eq⟩
  have hai : (a.comap bank).regs RowFlagsRAM.index = 0 := by
    simpa +decide [a, Data.comap, bank] using hr.index_eq
  obtain ⟨y, hy, ⟨_, hval, hyMem⟩, _⟩ := ExecWithin.rename_post bank_injective
    (RowFlagsRAM.exec (a.comap bank) ha hai hsrc ht' hout
      (fun j hj => by
        change x.mem (src + j) < 16
        rw [hrow ⟨j, hj⟩]
        exact RowFlagsRAM.encodeOrbit_lt _))
  refine ⟨y, (hsetup.seq hy).mono (by omega), ?_, hyMem⟩
  intro j
  have h := hval j.val j.isLt
  change y.mem (out + j.val) = x.mem (base + 16 * pick.val + x.mem (src + j.val)) at h
  rw [h, hrow j, htbl _ _ (RowFlagsRAM.encodeOrbit_lt _), entry, RowFlagsRAM.decode_encode]

end Rubik.Flat.FourChoice.TagRAM
