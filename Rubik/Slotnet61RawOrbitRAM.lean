module

public import Rubik.Slotnet61OrbitLookup
public import Rubik.OrbitInputRAM
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Read one raw orbit and query its mask for hypothetical row choices. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RawOrbitRAM

open Cslib.WordRAM Network IntegerScores

def packBank (r : Fin 10) : Fin 19 := Fin.castLE (by decide) r
def lookupBank (r : Fin 9) : Fin 19 := Fin.natAdd 10 r

abbrev packedKey : Fin 19 := packBank OrbitInputRAM.key
abbrev orbitReg : Fin 19 := lookupBank OrbitLookup.orbitReg
abbrev mask : Fin 19 := lookupBank OrbitLookup.output

def copyKey : Code .standard 19 := .op (.copy orbitReg packedKey)

def code : Code .standard 19 := .seq (OrbitInputRAM.pack.rename packBank)
  (.seq copyKey (OrbitLookup.code.rename lookupBank))

private theorem pack_injective : Function.Injective packBank := Fin.castLE_injective (by decide)

private theorem lookup_injective : Function.Injective lookupBank := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem pack_ne_lookup (a : Fin 10) (b : Fin 9) : packBank a ≠ lookupBank b := by
  intro h
  have he := congrArg Fin.val h
  change a.val = 10 + b.val at he
  have := a.isLt
  omega

structure PackRegisters (x : Data 19) (base : ℕ) : Prop where
  cursor : (x.comap packBank).regs OrbitInputRAM.cursor = 0
  count : (x.comap packBank).regs OrbitInputRAM.limit = 24
  input : (x.comap packBank).regs OrbitInputRAM.lastAddr = base + 23
  one : (x.comap packBank).regs OrbitInputRAM.one = 1
  six : (x.comap packBank).regs OrbitInputRAM.six = 6
  key : (x.comap packBank).regs OrbitInputRAM.key = 0

structure LookupRegisters (x : Data 19) (rowFirst : Bool) (column row : Fin letters) (base : ℕ) : Prop where
  order : (x.comap lookupBank).regs OrbitLookup.orderReg = rowFirst.toNat
  columnRank : (x.comap lookupBank).regs OrbitLookup.columnReg = column.val
  rowRank : (x.comap lookupBank).regs OrbitLookup.rowReg = row.val
  letters : (x.comap lookupBank).regs OrbitLookup.alphabetSize = letters
  orbitSize : (x.comap lookupBank).regs OrbitLookup.orbitSize = 6 ^ 24
  table : (x.comap lookupBank).regs OrbitLookup.tableBase = base

theorem exec {W base table : ℕ} (x : Data 19) (q : Fin 24 → Color)
    (alphabet : Fin letters → EvenWires) (rowFirst : Bool) (column row : Fin letters)
    (hr : PackRegisters x base) (hl : LookupRegisters x rowFirst column row table)
    (hcolors : ∀ i : Fin 24, x.mem (base + i.val) = (q i).val)
    (htable : ∀ i < OrbitLookup.tableLength, x.mem (table + i) = OrbitLookup.table alphabet i)
    (haddr : Fits W (base + 23)) (hsize : Fits W (6 ^ 24))
    (hspace : Fits W (table + OrbitLookup.tableLength)) :
    ∃ y, ExecWithin W code x y 179 ∧ y.mem = x.mem ∧
      y.regs mask = OrbitLookup.value alphabet (OrbitLookup.query rowFirst column row q) := by
  obtain ⟨a, ha, ⟨ham, hak, _⟩, haRegs⟩ := ExecWithin.rename_post pack_injective
    (OrbitInputRAM.exec_pack (x.comap packBank) q hr.cursor hr.count hr.input hr.one hr.six hr.key
      hcolors hsize haddr)
  let b := a.set orbitReg (orbitKey q)
  have hb : ExecWithin W copyKey a b 1 := by
    change a.regs packedKey = orbitKey q at hak
    simpa only [copyKey, b, hak] using
      (ExecWithin.copy (B := .standard) (w := W) (x := a) (d := orbitReg) (s := packedKey))
  have hreg (i : Fin 9) (hi : i ≠ OrbitLookup.orbitReg) :
      (b.comap lookupBank).regs i = (x.comap lookupBank).regs i := by
    have hne : lookupBank i ≠ orbitReg := fun h => hi (lookup_injective h)
    simp only [b, Data.comap_regs, Data.set_regs, Function.update_of_ne hne]
    exact haRegs _ (fun j => pack_ne_lookup j i)
  have hm : (b.comap lookupBank).mem = x.mem := ham
  let k := OrbitLookup.query rowFirst column row q
  obtain ⟨y, hy, ⟨hym, hyv⟩, _⟩ := ExecWithin.rename_post lookup_injective
    (OrbitLookup.exec (b.comap lookupBank) alphabet k
      ((hreg _ (by decide)).trans hl.order) ((hreg _ (by decide)).trans hl.columnRank)
      ((hreg _ (by decide)).trans hl.rowRank) (by simp [b, k, Data.comap, orbitReg, OrbitLookup.query])
      ((hreg _ (by decide)).trans hl.letters) ((hreg _ (by decide)).trans hl.orbitSize)
      ((hreg _ (by decide)).trans hl.table) hspace (by rwa [hm]))
  exact ⟨y, ha.seq (hb.seq hy), hym.trans hm, hyv⟩

theorem exec_values {W base table : ℕ} (x : Data 19) (q : Fin 24 → Color)
    (values : OrbitLookup.Key → ℕ) (rowFirst : Bool) (column row : Fin letters)
    (hr : PackRegisters x base) (hl : LookupRegisters x rowFirst column row table)
    (hcolors : ∀ i : Fin 24, x.mem (base + i.val) = (q i).val)
    (htable : ∀ k : OrbitLookup.Key, x.mem (table + k.index) = values k)
    (haddr : Fits W (base + 23)) (hsize : Fits W (6 ^ 24))
    (hspace : Fits W (table + OrbitLookup.tableLength)) :
    ∃ y, ExecWithin W code x y 179 ∧ y.mem = x.mem ∧
      y.regs mask = values (OrbitLookup.query rowFirst column row q) := by
  obtain ⟨a, ha, ⟨ham, hak, _⟩, haRegs⟩ := ExecWithin.rename_post pack_injective
    (OrbitInputRAM.exec_pack (x.comap packBank) q hr.cursor hr.count hr.input hr.one hr.six hr.key
      hcolors hsize haddr)
  let b := a.set orbitReg (orbitKey q)
  have hb : ExecWithin W copyKey a b 1 := by
    change a.regs packedKey = orbitKey q at hak
    simpa only [copyKey, b, hak] using
      (ExecWithin.copy (B := .standard) (w := W) (x := a) (d := orbitReg) (s := packedKey))
  have hreg (i : Fin 9) (hi : i ≠ OrbitLookup.orbitReg) :
      (b.comap lookupBank).regs i = (x.comap lookupBank).regs i := by
    have hne : lookupBank i ≠ orbitReg := fun h => hi (lookup_injective h)
    simp only [b, Data.comap_regs, Data.set_regs, Function.update_of_ne hne]
    exact haRegs _ (fun j => pack_ne_lookup j i)
  have hm : (b.comap lookupBank).mem = x.mem := ham
  let k := OrbitLookup.query rowFirst column row q
  obtain ⟨y, hy, ⟨hym, hyv, _⟩, _⟩ := ExecWithin.rename_post lookup_injective
    (OrbitLookup.exec_value_frame (v := values k) (b.comap lookupBank) k
      ((hreg _ (by decide)).trans hl.order) ((hreg _ (by decide)).trans hl.columnRank)
      ((hreg _ (by decide)).trans hl.rowRank) (by simp [b, k, Data.comap, orbitReg, OrbitLookup.query])
      ((hreg _ (by decide)).trans hl.letters) ((hreg _ (by decide)).trans hl.orbitSize)
      ((hreg _ (by decide)).trans hl.table) hspace (by rw [hm]; exact htable k))
  exact ⟨y, ha.seq (hb.seq hy), hym.trans hm, hyv⟩

end Rubik.Cube.Slotnet61.RawOrbitRAM
