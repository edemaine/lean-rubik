module

public import Rubik.FlatFourChoiceRouteLabelsRAM
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Route one padded column block from its tagged orbits, producing packed
move labels for the unpadded prefix of the block. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.BlockRouteRAM

open Cslib.WordRAM BlockTable
open RouteLabelsRAM (allowedWord routeTable)

attribute [local irreducible] blockSize

def queryBank (i : Fin 9) : Fin 33 := Fin.castLE (by decide) i
def lookupBank (i : Fin 12) : Fin 33 := Fin.castLE (by decide) (Fin.natAdd 9 i)
def routeBank (i : Fin 12) : Fin 33 := Fin.natAdd 21 i

private theorem queryBank_injective : Function.Injective queryBank := Fin.castLE_injective (by decide)
private theorem lookupBank_injective : Function.Injective lookupBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private theorem routeBank_injective : Function.Injective routeBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

abbrev answer := lookupBank BlockLookupRAM.key
abbrev packed := routeBank RouteLabelsRAM.packed

def loadMask : Code .standard 33 := .op (.copy packed answer)

def queryCode : Code .standard 33 :=
  .seq (RowFlagsRAM.code.rename queryBank) (BlockLookupRAM.code.rename lookupBank)

def decodeCode : Code .standard 33 := .seq loadMask (RouteLabelsRAM.code.rename routeBank)

def code : Code .standard 33 := .seq queryCode decodeCode

structure Layout where
  realRows : ℕ
  source : ℕ
  digits : ℕ
  output : ℕ
  allowedBase : ℕ
  maskBase : ℕ
  labelsBase : ℕ

structure Registers (l : Layout) (x : Data 33) : Prop where
  query : RowFlagsRAM.Registers (x.comap queryBank) blockSize l.source l.digits l.allowedBase
  queryIndex : (x.comap queryBank).regs RowFlagsRAM.index = 0
  lookup : Rubik.Flat.Ternary.PackRAM.Registers ((x.comap lookupBank).comap BlockLookupRAM.bank) blockSize l.digits 1 65536
  lookupIndex : ((x.comap lookupBank).comap BlockLookupRAM.bank).regs Rubik.Flat.Ternary.PackRAM.index = 0
  lookupPower : ((x.comap lookupBank).comap BlockLookupRAM.bank).regs Rubik.Flat.Ternary.PackRAM.power = 1
  lookupOutput : x.regs answer = 0
  lookupTable : (x.comap lookupBank).regs BlockLookupRAM.tableBase = l.maskBase
  route : RouteLabelsRAM.Registers (x.comap routeBank) l.realRows l.source l.output l.labelsBase
  routeIndex : (x.comap routeBank).regs RouteLabelsRAM.index = 0

private theorem query_exec {W : ℕ} (l : Layout) (r : Request) (x : Data 33) (hr : Registers l x)
    (hsource : l.source + blockSize ≤ l.digits) (hallowed : l.allowedBase + 65 ≤ l.digits)
    (hmasks : l.maskBase + 65536 ^ blockSize ≤ l.digits) (hd : Fits W (l.digits + blockSize))
    (hraw : ∀ i < blockSize, x.mem (l.source + i) < 65)
    (hrequest : ∀ i : Fin blockSize, allowedWord (x.mem (l.source + i.val)) = BlockLookupRAM.bitmap (r i))
    (hallowedTable : ∀ i < 65, x.mem (l.allowedBase + i) = allowedWord i)
    (hmaskTable : ∀ i < 65536 ^ blockSize, x.mem (l.maskBase + i) = BlockLookupRAM.tableEntry i) :
    ∃ b, ExecWithin W queryCode x b (18 * blockSize + 6) ∧
      b.regs answer = BlockLookupRAM.maskWord (lookup r) ∧
      (∀ p, ¬(l.digits ≤ p ∧ p < l.digits + blockSize) → b.mem p = x.mem p) ∧
      ∀ i : Fin 12, (b.comap routeBank).regs i = (x.comap routeBank).regs i := by
  obtain ⟨a, ha, ⟨_, hadigits, haframe⟩, haregs⟩ := ExecWithin.rename_post queryBank_injective
    (RowFlagsRAM.exec (x.comap queryBank) hr.query hr.queryIndex hsource hallowed hd hraw)
  have hal (i : Fin 12) : (a.comap lookupBank).regs i = (x.comap lookupBank).regs i :=
    haregs _ (fun j he => by have hh := congrArg Fin.val he; change j.val = 9 + i.val at hh; omega)
  have haPack : ((a.comap lookupBank).comap BlockLookupRAM.bank).regs =
      ((x.comap lookupBank).comap BlockLookupRAM.bank).regs :=
    funext fun i => hal (BlockLookupRAM.bank i)
  have haLookup : Rubik.Flat.Ternary.PackRAM.Registers ((a.comap lookupBank).comap BlockLookupRAM.bank)
      blockSize l.digits 1 65536 := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hr.lookup
    exact ⟨by rwa [haPack], by rwa [haPack], by rwa [haPack], by rwa [haPack], by rwa [haPack]⟩
  have hdigits (i : Fin blockSize) :
      (a.comap lookupBank).mem (l.digits + i.val * 1) = BlockLookupRAM.bitmap (r i) := by
    simpa only [mul_one, Data.comap_mem] using (hadigits i.val i.isLt).trans
      ((hallowedTable _ (hraw _ i.isLt)).trans (hrequest i))
  have hmask (i : ℕ) (hi : i < 65536 ^ blockSize) :
      (a.comap lookupBank).mem (l.maskBase + i) = BlockLookupRAM.tableEntry i := by
    exact (haframe _ (by omega)).trans (hmaskTable _ hi)
  obtain ⟨b, hb, ⟨hbAnswer, hbmem⟩, hbreg⟩ := ExecWithin.rename_post lookupBank_injective
    (BlockLookupRAM.exec r (a.comap lookupBank) haLookup (by rw [haPack]; exact hr.lookupIndex)
      (by rw [haPack]; exact hr.lookupPower) ((hal _).trans hr.lookupOutput) ((hal _).trans hr.lookupTable)
      (by simpa using hd) (hd.of_le (Nat.le_add_left _ _))
      (hd.of_le (hmasks.trans (Nat.le_add_right _ _))) hdigits hmask)
  refine ⟨b, (ha.seq hb).mono (by omega), hbAnswer, ?_, ?_⟩
  · intro p hp
    exact (congrFun hbmem p).trans (haframe p hp)
  · intro i
    change b.regs (routeBank i) = x.regs (routeBank i)
    rw [hbreg _ (fun j he => by have hh := congrArg Fin.val he; change 9 + j.val = 21 + i.val at hh; omega)]
    exact haregs _ (fun j he => by have hh := congrArg Fin.val he; change j.val = 21 + i.val at hh; omega)

private theorem decode_exec {W : ℕ} (l : Layout) (mask : ℕ) (x : Data 33)
    (hanswer : x.regs answer = mask)
    (hr : RouteLabelsRAM.Registers (x.comap routeBank) l.realRows l.source l.output l.labelsBase)
    (hindex : (x.comap routeBank).regs RouteLabelsRAM.index = 0)
    (hs : l.source + l.realRows ≤ l.output) (ht : l.labelsBase + 1024 ≤ l.output)
    (hspace : Fits W (l.output + l.realRows)) (hmask : Fits W mask)
    (hreal : ∀ i < l.realRows, x.mem (l.source + i) < 64) :
    ∃ y, ExecWithin W decodeCode x y (13 * l.realRows + 3) ∧
      (∀ i < l.realRows, y.mem (l.output + i) = RouteLabelsRAM.labelAt x.mem l.source l.labelsBase mask i) ∧
      ∀ p, ¬(l.output ≤ p ∧ p < l.output + l.realRows) → y.mem p = x.mem p := by
  let c := x.set packed mask
  have hcopy : ExecWithin W loadMask x c 1 := by
    simpa only [loadMask, c, hanswer] using (ExecWithin.copy (B := .standard) (w := W)
      (x := x) (d := packed) (s := answer))
  have hrr (i : Fin 12) (hi : i ≠ RouteLabelsRAM.packed) :
      (c.comap routeBank).regs i = (x.comap routeBank).regs i :=
    Data.set_regs_of_ne (x := x) (fun he => hi (routeBank_injective he)) mask
  have hcr : RouteLabelsRAM.Registers (c.comap routeBank) l.realRows l.source l.output l.labelsBase :=
    ⟨(hrr _ (by decide)).trans hr.limit_eq, (hrr _ (by decide)).trans hr.source_eq,
      (hrr _ (by decide)).trans hr.target_eq, (hrr _ (by decide)).trans hr.table_eq,
      (hrr _ (by decide)).trans hr.one_eq, (hrr _ (by decide)).trans hr.radix_eq⟩
  have hcp : (c.comap routeBank).regs RouteLabelsRAM.packed = mask := by
    simp [c, Data.comap, packed]
  obtain ⟨y, hy, ⟨_, hylabels, hyframe⟩, _⟩ := ExecWithin.rename_post routeBank_injective
    (RouteLabelsRAM.exec (c.comap routeBank) hcr ((hrr _ (by decide)).trans hindex) hcp
      hs ht hspace hmask hreal)
  exact ⟨y, (hcopy.seq hy).mono (by omega), hylabels, hyframe⟩

theorem exec {W : ℕ} (l : Layout) (r : Request) (x : Data 33) (hr : Registers l x)
    (hrows : l.realRows ≤ blockSize)
    (hsource : l.source + blockSize ≤ l.digits) (hdest : l.digits + blockSize ≤ l.output)
    (hallowed : l.allowedBase + 65 ≤ l.digits)
    (hmasks : l.maskBase + 65536 ^ blockSize ≤ l.digits)
    (hlabels : l.labelsBase + 1024 ≤ l.digits)
    (hspace : Fits W (l.output + l.realRows))
    (hraw : ∀ i < blockSize, x.mem (l.source + i) < 65)
    (hreal : ∀ i < l.realRows, x.mem (l.source + i) < 64)
    (hrequest : ∀ i : Fin blockSize, allowedWord (x.mem (l.source + i.val)) = BlockLookupRAM.bitmap (r i))
    (hallowedTable : ∀ i < 65, x.mem (l.allowedBase + i) = allowedWord i)
    (hmaskTable : ∀ i < 65536 ^ blockSize, x.mem (l.maskBase + i) = BlockLookupRAM.tableEntry i)
    (hrouteTable : ∀ i < 1024, x.mem (l.labelsBase + i) = routeTable i) :
    ∃ y, ExecWithin W code x y (18 * blockSize + 13 * l.realRows + 9) ∧
      (∀ i : Fin blockSize, i.val < l.realRows →
        y.mem (l.output + i.val) = routeTable (16 * x.mem (l.source + i.val) + (lookup r i).val)) ∧
      ∀ p, ¬(l.digits ≤ p ∧ p < l.digits + blockSize) → ¬(l.output ≤ p ∧ p < l.output + l.realRows) →
        y.mem p = x.mem p := by
  have hd : Fits W (l.digits + blockSize) := hspace.of_le (by omega)
  obtain ⟨b, hb, hbans, hbmem, hbreg⟩ :=
    query_exec l r x hr hsource hallowed hmasks hd hraw hrequest hallowedTable hmaskTable
  have hbr : RouteLabelsRAM.Registers (b.comap routeBank) l.realRows l.source l.output l.labelsBase := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hr.route
    exact ⟨(hbreg _).trans h₁, (hbreg _).trans h₂, (hbreg _).trans h₃,
      (hbreg _).trans h₄, (hbreg _).trans h₅, (hbreg _).trans h₆⟩
  have hdigit : 65536 ^ blockSize ≤ l.digits := (Nat.le_add_left _ _).trans hmasks
  have htableFit : Fits W (65536 ^ blockSize) :=
    hd.of_le (hdigit.trans (Nat.le_add_right _ _))
  have hkey : 16 ^ blockSize ≤ 65536 ^ blockSize := Nat.pow_le_pow_left (by decide) _
  have hfits : Fits W (BlockLookupRAM.maskWord (lookup r)) :=
    htableFit.of_le ((BlockLookupRAM.maskWord_lt _).le.trans hkey)
  obtain ⟨y, hy, hylabels, hyframe⟩ :=
    decode_exec l _ b hbans hbr ((hbreg _).trans hr.routeIndex) (by omega) (by omega) hspace hfits
      (fun i hi => (hbmem _ (by omega)).trans_lt (hreal i hi))
  refine ⟨y, (hb.seq hy).mono (by omega), ?_, ?_⟩
  · intro i hi
    rw [hylabels i.val hi, RouteLabelsRAM.labelAt, BlockLookupRAM.maskWord_digit _ i,
      hbmem (l.source + i.val) (by omega)]
    have hk := hreal i.val hi
    have hchoice := (lookup r i).isLt
    rw [hbmem _ (by omega), hrouteTable _ (by omega)]
  · intro p hp hq
    exact (hyframe p hq).trans (hbmem p hp)

end Rubik.Flat.FourChoice.BlockRouteRAM
