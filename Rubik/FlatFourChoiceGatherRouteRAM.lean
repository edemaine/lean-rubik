module

public import Rubik.FlatFourChoiceBlockRouteRAM
public import Rubik.StridedLookupRAM
public import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Read a strided column block from the tagged board, pad it at its
end, and execute the fixed block router. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.GatherRouteRAM

open Cslib.WordRAM BlockTable
open RouteLabelsRAM (allowedWord routeTable)

attribute [local irreducible] blockSize

def gatherBank (i : Fin 12) : Fin 51 := Fin.castLE (by decide) i
def routeBank (i : Fin 33) : Fin 51 := Fin.castLE (by decide) (Fin.natAdd 12 i)
private theorem gatherBank_injective : Function.Injective gatherBank := Fin.castLE_injective (by decide)
private theorem routeBank_injective : Function.Injective routeBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

abbrev padBase : Fin 51 := 45
abbrev padLen : Fin 51 := 46
abbrev padValue : Fin 51 := 47
abbrev one : Fin 51 := 48
abbrev padIndex : Fin 51 := 49
abbrev padAddr : Fin 51 := 50

def pad : Code .standard 51 := fillConst padBase padLen padValue one padIndex padAddr
def gatherCode : Code .standard 51 := .seq pad (StridedLookupRAM.code.rename gatherBank)
def code : Code .standard 51 := .seq gatherCode (BlockRouteRAM.code.rename routeBank)

structure Layout where
  router : BlockRouteRAM.Layout
  board : ℕ
  stride : ℕ
  identity : ℕ

def gather (l : Layout) : StridedLookupRAM.Layout :=
  ⟨l.router.realRows, l.board, l.router.source, l.stride, 1, l.identity, 64⟩

def blockWord (l : Layout) (mem : ℕ → ℕ) (i : Fin blockSize) : ℕ :=
  if i.val < l.router.realRows then mem (StridedLookupRAM.sourceAt (gather l) i.val) else 64

structure Registers (l : Layout) (x : Data 51) : Prop where
  gatherRegs : StridedLookupRAM.Registers (gather l) (x.comap gatherBank)
  start : (x.comap gatherBank).regs StridedLookupRAM.index = 0
  padStart : x.regs padBase = l.router.source + l.router.realRows
  padCount : x.regs padLen = blockSize - l.router.realRows
  sentinel : x.regs padValue = 64
  unit : x.regs one = 1
  route : BlockRouteRAM.Registers l.router (x.comap routeBank)

structure Valid (l : Layout) (W : ℕ) (mem : ℕ → ℕ) : Prop where
  real : l.router.realRows ≤ blockSize
  board : ∀ i < l.router.realRows, StridedLookupRAM.sourceAt (gather l) i < l.router.source
  identities : l.identity + 64 ≤ l.router.source
  buffer : l.router.source + blockSize ≤ l.router.digits
  digits : l.router.digits + blockSize ≤ l.router.output
  allowed : l.router.allowedBase + 65 ≤ l.router.source
  masks : l.router.maskBase + 65536 ^ blockSize ≤ l.router.source
  labels : l.router.labelsBase + 1024 ≤ l.router.source
  space : Fits W (l.router.output + l.router.realRows)
  boardWords : ∀ i < l.router.realRows, mem (StridedLookupRAM.sourceAt (gather l) i) < 64
  identityWords : ∀ i < 64, mem (l.identity + i) = i
  allowedWords : ∀ i < 65, mem (l.router.allowedBase + i) = allowedWord i
  maskWords : ∀ i < 65536 ^ blockSize, mem (l.router.maskBase + i) = BlockLookupRAM.tableEntry i
  labelWords : ∀ i < 1024, mem (l.router.labelsBase + i) = routeTable i

private theorem gather_exec {W : ℕ} (l : Layout) (x : Data 51) (hr : Registers l x)
    (h : Valid l W x.mem) :
    ∃ y, ExecWithin W gatherCode x y (16 * blockSize + 5) ∧
      ((y.comap routeBank).regs = (x.comap routeBank).regs) ∧
      (∀ i : Fin blockSize, y.mem (l.router.source + i.val) = blockWord l x.mem i) ∧
      ∀ p, ¬(l.router.source ≤ p ∧ p < l.router.source + blockSize) → y.mem p = x.mem p := by
  let n := l.router.realRows
  let src := l.router.source
  have hreal : n ≤ blockSize := h.real
  have hbuffer := h.buffer
  have hdigits := h.digits
  have hcount : src + n + (blockSize - n) = src + blockSize := by omega
  have hspace : Fits W (src + blockSize) := h.space.of_le (by omega)
  obtain ⟨a, ha, har, _, ham⟩ := fillConst_exec (w := W) (x := x) (base := padBase) (len := padLen)
    (val := padValue) (one := one) (idx := padIndex) (addr := padAddr)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hr.unit
    (by rw [hr.padStart, hr.padCount]; exact hcount.symm ▸ hspace)
    (by rw [hr.padCount]; exact hspace.of_le (by omega))
  rw [hr.padCount] at ha ham
  rw [hr.padStart, hr.sentinel] at ham
  have hbefore (p : ℕ) (hp : p < src + n) : a.mem p = x.mem p := by
    rw [ham]
    exact fill_of_not_owns (by change ¬(src + n ≤ p ∧ _); omega)
  have hgr : (a.comap gatherBank).regs = (x.comap gatherBank).regs := by
    funext i
    exact har _ (fun he => by have hv := congrArg Fin.val he; change i.val = 49 at hv; omega)
      (fun he => by have hv := congrArg Fin.val he; change i.val = 50 at hv; omega)
  have hh : StridedLookupRAM.Registers (gather l) (a.comap gatherBank) :=
    ⟨(congrFun hgr _).trans hr.gatherRegs.length_eq, (congrFun hgr _).trans hr.gatherRegs.source_eq,
      (congrFun hgr _).trans hr.gatherRegs.target_eq, (congrFun hgr _).trans hr.gatherRegs.sourceStride_eq,
      (congrFun hgr _).trans hr.gatherRegs.targetStride_eq, (congrFun hgr _).trans hr.gatherRegs.table_eq,
      (congrFun hgr _).trans hr.gatherRegs.one_eq⟩
  obtain ⟨y, hy, ⟨_, hyVal, hyMem⟩, hyReg⟩ := ExecWithin.rename_post gatherBank_injective
    (StridedLookupRAM.exec (gather l) (a.comap gatherBank) hh ((congrFun hgr _).trans hr.start)
      (Nat.zero_lt_one) h.board h.identities
      (by change Fits W (src + n * 1); rw [mul_one]; exact hspace.of_le (by omega))
      (fun j hj => by
        change a.mem (StridedLookupRAM.sourceAt (gather l) j) < 64
        rw [hbefore _ ((h.board j hj).trans_le (Nat.le_add_right ..))]
        exact h.boardWords j hj))
  have hyPres (p : ℕ) (hp : ¬(src ≤ p ∧ p < src + n)) : y.mem p = a.mem p :=
    hyMem p (fun ⟨j, hj, he⟩ => hp (by
      change j < n at hj
      change p = src + j * 1 at he
      rw [mul_one] at he
      omega))
  refine ⟨y, (ha.within.seq hy).mono (by change 5 * (blockSize - n) + 3 + (11 * n + 2) ≤ _; omega),
    ?_, ?_, ?_⟩
  · funext i
    change y.regs (routeBank i) = x.regs (routeBank i)
    rw [hyReg _ (fun j he => by have hv := congrArg Fin.val he; change j.val = 12 + i.val at hv; omega)]
    exact har _ (fun he => by have hv := congrArg Fin.val he; change 12 + i.val = 49 at hv; omega)
      (fun he => by have hv := congrArg Fin.val he; change 12 + i.val = 50 at hv; omega)
  · intro i
    by_cases hi : i.val < n
    · have hdata := hyVal i.val hi
      change y.mem (src + i.val * 1) = a.mem (l.identity + a.mem (StridedLookupRAM.sourceAt (gather l) i.val)) at hdata
      have hread := h.board i.val hi
      have hidentity := h.identities
      rw [mul_one, hbefore (StridedLookupRAM.sourceAt (gather l) i.val) (by omega),
        hbefore (l.identity + x.mem (StridedLookupRAM.sourceAt (gather l) i.val))
          (by have := h.boardWords i.val hi; omega),
        h.identityWords _ (h.boardWords i.val hi)] at hdata
      change i.val < l.router.realRows at hi
      rwa [blockWord, ite_eq_left hi]
    · have hil := i.isLt
      unfold blockWord
      rw [ite_eq_right hi, hyPres _ (by omega), ham]
      apply fill_of_owns
      change src + n ≤ src + i.val ∧ src + i.val < src + n + (blockSize - n)
      omega
  · intro p hp
    rw [hyPres _ (by omega), ham]
    apply fill_of_not_owns
    change ¬(src + n ≤ p ∧ p < src + n + (blockSize - n))
    omega

theorem exec {W : ℕ} (l : Layout) (r : Request) (x : Data 51)
    (hr : Registers l x) (h : Valid l W x.mem)
    (hreq : ∀ i : Fin blockSize, allowedWord (blockWord l x.mem i) = BlockLookupRAM.bitmap (r i)) :
    ∃ y, ExecWithin W code x y (47 * blockSize + 14) ∧
      (∀ i : Fin blockSize, i.val < l.router.realRows →
        y.mem (l.router.output + i.val) = routeTable (16 * blockWord l x.mem i + (lookup r i).val)) ∧
      ∀ p, ¬(l.router.source ≤ p ∧ p < l.router.source + blockSize) →
        ¬(l.router.digits ≤ p ∧ p < l.router.digits + blockSize) →
        ¬(l.router.output ≤ p ∧ p < l.router.output + l.router.realRows) → y.mem p = x.mem p := by
  obtain ⟨y, hy, hyReg, hyWords, hyFrame⟩ := gather_exec l x hr h
  have hreal (i : ℕ) (hi : i < l.router.realRows) :
      y.mem (l.router.source + i) < 64 := by
    let j : Fin blockSize := ⟨i, hi.trans_le h.real⟩
    change y.mem (l.router.source + j.val) < 64
    rw [hyWords j, blockWord, ite_eq_left hi]
    exact h.boardWords i hi
  have hall (i : ℕ) (hi : i < blockSize) :
      y.mem (l.router.source + i) < 65 := by
    by_cases hh : i < l.router.realRows
    · exact (hreal i hh).trans (by decide)
    · have he := hyWords ⟨i, hi⟩
      change y.mem (l.router.source + i) = (if i < l.router.realRows then _ else 64) at he
      rw [he, ite_eq_right hh]
      decide
  have hr' : BlockRouteRAM.Registers l.router (y.comap routeBank) := by
    obtain ⟨⟨hq₁, hq₂, hq₃, hq₄, hq₅⟩, hqi, ⟨hp₁, hp₂, hp₃, hp₄, hp₅⟩,
      hpi, hpp, hlo, hlt, ⟨hr₁, hr₂, hr₃, hr₄, hr₅, hr₆⟩, hri⟩ := hr.route
    have hyReg' (i : Fin 33) : y.regs (routeBank i) = x.regs (routeBank i) := congrFun hyReg i
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [Data.comap_regs] at * <;>
      rw [hyReg'] <;> assumption
  have htbl (base n : ℕ) (ht : base + n ≤ l.router.source) (i : ℕ) (hi : i < n) :
      y.mem (base + i) = x.mem (base + i) := hyFrame _ (by omega)
  have hbefore : l.router.source ≤ l.router.digits := by have := h.buffer; omega
  obtain ⟨z, hz, ⟨hresult, hframe⟩, _⟩ := ExecWithin.rename_post routeBank_injective
    (BlockRouteRAM.exec l.router r (y.comap routeBank) hr' h.real h.buffer h.digits
      (h.allowed.trans hbefore) (h.masks.trans hbefore) (h.labels.trans hbefore) h.space hall hreal
      (fun i => by change allowedWord (y.mem _) = _; rw [hyWords i]; exact hreq i)
      (fun i hi => (htbl _ _ h.allowed i hi).trans (h.allowedWords i hi))
      (fun i hi => (htbl _ _ h.masks i hi).trans (h.maskWords i hi))
      (fun i hi => (htbl _ _ h.labels i hi).trans (h.labelWords i hi)))
  refine ⟨z, (hy.seq hz).mono (by have := h.real; omega), ?_, ?_⟩
  · intro i hi
    simpa only [Data.comap_mem, hyWords i] using hresult i hi
  · intro p hs hd ho
    exact (hframe p hd ho).trans (hyFrame p hs)

end Rubik.Flat.FourChoice.GatherRouteRAM
