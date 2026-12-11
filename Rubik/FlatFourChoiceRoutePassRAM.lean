module

public import Rubik.FlatFourChoiceRoutedBlocks
public import Rubik.RAMRegisterHeader
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Visit the column blocks of every strip, producing the packed route
labels in their column-major locations. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RoutePassRAM

open Cslib.WordRAM BlockTable GatherRouteRAM

attribute [local irreducible] blockSize

def bank (i : Fin 51) : Fin 54 := Fin.castLE (by decide) i
private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev cursor : Fin 54 := 51
abbrev stop : Fin 54 := 52
abbrev unit : Fin 54 := 53

abbrev g (i : Fin 12) := bank (gatherBank i)
abbrev q (i : Fin 9) := bank (GatherRouteRAM.routeBank (BlockRouteRAM.queryBank i))
abbrev pack (i : Fin 11) :=
  bank (GatherRouteRAM.routeBank (BlockRouteRAM.lookupBank (BlockLookupRAM.bank i)))
abbrev maskBaseReg := bank (GatherRouteRAM.routeBank (BlockRouteRAM.lookupBank BlockLookupRAM.tableBase))
abbrev lab (i : Fin 12) := bank (GatherRouteRAM.routeBank (BlockRouteRAM.routeBank i))

def fields (l : Layout) : List (Fin 54 × ℕ) :=
  [(g StridedLookupRAM.index, 0), (g StridedLookupRAM.limit, l.router.realRows),
   (g StridedLookupRAM.source, l.board), (g StridedLookupRAM.target, l.router.source),
   (g StridedLookupRAM.sourceStride, l.stride), (g StridedLookupRAM.targetStride, 1),
   (g StridedLookupRAM.table, l.identity), (g StridedLookupRAM.one, 1),
   (bank padBase, l.router.source + l.router.realRows), (bank padLen, blockSize - l.router.realRows),
   (bank padValue, 64), (bank one, 1),
   (q RowFlagsRAM.index, 0), (q RowFlagsRAM.limit, blockSize),
   (q RowFlagsRAM.source, l.router.source), (q RowFlagsRAM.target, l.router.digits),
   (q RowFlagsRAM.table, l.router.allowedBase), (q RowFlagsRAM.one, 1),
   (pack Rubik.Flat.Ternary.PackRAM.index, 0), (pack Rubik.Flat.Ternary.PackRAM.limit, blockSize), (pack Rubik.Flat.Ternary.PackRAM.source, l.router.digits),
   (pack Rubik.Flat.Ternary.PackRAM.stride, 1), (pack Rubik.Flat.Ternary.PackRAM.radix, 65536), (pack Rubik.Flat.Ternary.PackRAM.one, 1),
   (pack Rubik.Flat.Ternary.PackRAM.power, 1), (pack Rubik.Flat.Ternary.PackRAM.output, 0), (maskBaseReg, l.router.maskBase),
   (lab RouteLabelsRAM.index, 0), (lab RouteLabelsRAM.limit, l.router.realRows),
   (lab RouteLabelsRAM.source, l.router.source), (lab RouteLabelsRAM.target, l.router.output),
   (lab RouteLabelsRAM.table, l.router.labelsBase), (lab RouteLabelsRAM.one, 1),
   (lab RouteLabelsRAM.radix, 16)]

def registers : List (Fin 54) := (fields ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0⟩).map Prod.fst

abbrev body : Code .standard 54 := GatherRouteRAM.code.rename bank
def code : Code .standard 54 := RAMRegisterHeader.stream cursor stop unit registers body

private theorem block_registers (l : Layout) (x : Data 54)
    (h : ∀ p ∈ fields l, x.regs p.1 = p.2) : Registers l (x.comap bank) :=
  ⟨⟨h (g StridedLookupRAM.limit, l.router.realRows) (by simp [fields]),
      h (g StridedLookupRAM.source, l.board) (by simp [fields]),
      h (g StridedLookupRAM.target, l.router.source) (by simp [fields]),
      h (g StridedLookupRAM.sourceStride, l.stride) (by simp [fields]),
      h (g StridedLookupRAM.targetStride, 1) (by simp [fields]),
      h (g StridedLookupRAM.table, l.identity) (by simp [fields]),
      h (g StridedLookupRAM.one, 1) (by simp [fields])⟩,
    h (g StridedLookupRAM.index, 0) (by simp [fields]),
    h (bank padBase, l.router.source + l.router.realRows) (by simp [fields]),
    h (bank padLen, blockSize - l.router.realRows) (by simp [fields]),
    h (bank padValue, 64) (by simp [fields]),
    h (bank one, 1) (by simp [fields]),
    ⟨⟨h (q RowFlagsRAM.limit, blockSize) (by simp [fields]),
        h (q RowFlagsRAM.source, l.router.source) (by simp [fields]),
        h (q RowFlagsRAM.target, l.router.digits) (by simp [fields]),
        h (q RowFlagsRAM.table, l.router.allowedBase) (by simp [fields]),
        h (q RowFlagsRAM.one, 1) (by simp [fields])⟩,
      h (q RowFlagsRAM.index, 0) (by simp [fields]),
      ⟨h (pack Rubik.Flat.Ternary.PackRAM.limit, blockSize) (by simp [fields]),
        h (pack Rubik.Flat.Ternary.PackRAM.source, l.router.digits) (by simp [fields]),
        h (pack Rubik.Flat.Ternary.PackRAM.stride, 1) (by simp [fields]),
        h (pack Rubik.Flat.Ternary.PackRAM.radix, 65536) (by simp [fields]),
        h (pack Rubik.Flat.Ternary.PackRAM.one, 1) (by simp [fields])⟩,
      h (pack Rubik.Flat.Ternary.PackRAM.index, 0) (by simp [fields]),
      h (pack Rubik.Flat.Ternary.PackRAM.power, 1) (by simp [fields]),
      h (pack Rubik.Flat.Ternary.PackRAM.output, 0) (by simp [fields]),
      h (maskBaseReg, l.router.maskBase) (by simp [fields]),
      ⟨h (lab RouteLabelsRAM.limit, l.router.realRows) (by simp [fields]),
        h (lab RouteLabelsRAM.source, l.router.source) (by simp [fields]),
        h (lab RouteLabelsRAM.target, l.router.output) (by simp [fields]),
        h (lab RouteLabelsRAM.table, l.router.labelsBase) (by simp [fields]),
        h (lab RouteLabelsRAM.one, 1) (by simp [fields]),
        h (lab RouteLabelsRAM.radix, 16) (by simp [fields])⟩,
      h (lab RouteLabelsRAM.index, 0) (by simp [fields])⟩⟩

def count (m u : ℕ) : ℕ := Sparse.oddStripCount m (wide u) * (m * blocks u)

abbrev BlockID (m u : ℕ) :=
  Fin (Sparse.oddStripCount m (wide u)) × Fin m × Fin (blocks u)

def blockAt (m u : ℕ) : Fin (count m u) ≃ BlockID m u :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

def outputSlot {m u : ℕ} (out : ℕ) (a : BlockID m u) : ℕ :=
  out + a.2.1.val * m + startRow u a.1.val a.2.2

def physicalSlot {m : ℕ} (out : ℕ) (i j : Fin m) : ℕ := out + j.val * m + i.val

private theorem slot_injective {m : ℕ} (out : ℕ) {i j a b : Fin m}
    (h : physicalSlot out i j = physicalSlot out a b) : i = a ∧ j = b := by
  unfold physicalSlot at h
  have he : i.val + m * j.val = a.val + m * b.val := by
    rw [Nat.mul_comm m j.val, Nat.mul_comm m b.val]
    omega
  exact (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext he))).symm.imp id id


def taggedSlot {m : ℕ} (board : ℕ) (i j : Fin m) : ℕ := board + i.val * m + j.val

structure Input {m u : ℕ} (q : Board (Fin m) (Fin m)) (W base board scratch out : ℕ)
    (layouts : BlockID m u → Layout) (x : Data 54) : Prop where
  descriptors : base + count m u * 34 ≤ scratch
  fits : Fits W (base + count m u * 34)
  taggedSpace : board + m * m ≤ scratch
  scratchSpace : scratch ≤ out
  valid : ∀ a, Valid (layouts a) W x.mem
  source : ∀ a, (layouts a).board = board + startRow u a.1.val a.2.2 * m + a.2.1.val
  stride : ∀ a, (layouts a).stride = m
  height_eq : ∀ a, (layouts a).router.realRows = height m u a.1.val a.2.2
  output : ∀ a, (layouts a).router.output = outputSlot out a
  temp : ∀ a, scratch ≤ (layouts a).router.source
  digitSpace : ∀ a, (layouts a).router.digits + blockSize ≤ out
  identityTable : ∀ a, (layouts a).identity + 64 ≤ scratch
  allowedTable : ∀ a, (layouts a).router.allowedBase + 65 ≤ scratch
  routeTable : ∀ a, (layouts a).router.labelsBase + 1024 ≤ scratch
  maskTable : ∀ a, (layouts a).router.maskBase + 65536 ^ blockSize ≤ scratch
  header : ∀ i : Fin (count m u), Block.HoldsList (base + i.val * 34)
    ((fields (layouts (blockAt m u i))).map Prod.snd) x.mem
  orbits : ∀ i j, x.mem (taggedSlot board i j) =
    RouteLabelsRAM.taggedOrbit (Conjugated.parity (i.val / wide u)) (Conjugated.parity (i.val / dense u)) (q i j)
  start : x.regs cursor = base
  finish : x.regs stop = base + count m u * 34
  step : x.regs unit = 1

private theorem tagged_lt {m : ℕ} (board : ℕ) (i j : Fin m) :
    taggedSlot board i j < board + m * m := by
  have hmul := Nat.mul_le_mul_right m (show i.val + 1 ≤ m from i.isLt)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hj := j.isLt
  unfold taggedSlot
  omega

private theorem source_eq {W m u base board scratch out : ℕ} {q : Board (Fin m) (Fin m)}
    {layouts : BlockID m u → Layout} {x : Data 54}
    (h : Input q W base board scratch out layouts x)
    (a : BlockID m u) (z : Fin blockSize) (hz : z.val < height m u a.1.val a.2.2) :
    StridedLookupRAM.sourceAt (gather (layouts a)) z.val =
      taggedSlot board (actualRow a.2.2 z hz) a.2.1 := by
  change (layouts a).board + z.val * (layouts a).stride = _
  rw [h.source, h.stride]
  simp only [taggedSlot, actualRow, Nat.add_mul]
  omega

private theorem output_eq {m u : ℕ} (out : ℕ) (a : BlockID m u)
    (z : Fin blockSize) (hz : z.val < height m u a.1.val a.2.2) :
    outputSlot out a + z.val = physicalSlot out (actualRow a.2.2 z hz) a.2.1 := by
  simp [outputSlot, physicalSlot, actualRow, Nat.add_assoc]

private theorem route_budget {m u : ℕ} (hw : wide u ≤ m) (hu : 64 ≤ u) :
    (47 * blockSize + 85) * count m u ≤ 792 * m ^ 2 := by
  have hb : 1 ≤ blockSize := by unfold blockSize; decide
  have hp : blocks u * blockSize ≤ 2 * wide u := padded_width_le hu
  let n := Sparse.oddStripCount m (wide u)
  have hn : n * wide u ≤ 3 * m := strip_count_mul_width_le hw
  calc
    _ ≤ (132 * blockSize) * count m u := Nat.mul_le_mul_right _ (by omega)
    _ = 132 * m * (n * (blocks u * blockSize)) := by unfold count n; ring
    _ ≤ 132 * m * (n * (2 * wide u)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
    _ = 264 * m * (n * wide u) := by ring
    _ ≤ 264 * m * (3 * m) := Nat.mul_le_mul_left _ hn
    _ = _ := by ring

def Label {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u)
    (i j : Fin m) (w : ℕ) : Prop :=
  w < 16 ∧ w % 4 = (Deterministic.first q hu i j).val ∧
    w.testBit 2 = Deterministic.tail q hu 0 i j ∧ w.testBit 3 = Deterministic.tail q hu 1 i j


/-- Routing all columns, including the padding of the final blocks, uses
quadratic time and leaves the packed labels for all cells. -/
theorem exec {W m u base board scratch out : ℕ} (q : Board (Fin m) (Fin m))
    (layouts : BlockID m u → Layout) (x : Data 54)
    (h : Input q W base board scratch out layouts x) (hu : 0 < u) (hu64 : 64 ≤ u) (hw : wide u ≤ m) :
    ∃ y, ExecWithin W code x y (792 * m ^ 2 + 2) ∧
      (∀ i j, Label q hu i j (y.mem (physicalSlot out i j))) ∧
      ∀ p < scratch, y.mem p = x.mem p := by
  let n := count m u
  let block := blockAt m u
  let BlockReady (z : Data 54) (b : BlockID m u) :=
    ∀ (k : Fin blockSize) (hk : k.val < height m u b.1.val b.2.2),
      let i := actualRow b.2.2 k hk
      Label q hu i b.2.1 (z.mem (physicalSlot out i b.2.1))
  let P (i : ℕ) (z : Data 54) :=
    (∀ k : Fin n, k.val < i → BlockReady z (block k)) ∧
    ∀ p < scratch, z.mem p = x.mem p
  have hstep (i : Fin n) (z a : Data 54) (hz : P i.val z) (hm : a.mem = z.mem)
      (hfields : ∀ p ∈ fields (layouts (block i)), a.regs p.1 = p.2) :
      ∃ y, ExecWithin W body a y (47 * blockSize + 14) ∧ P (i.val + 1) y ∧
        y.regs cursor = a.regs cursor ∧ y.regs stop = a.regs stop ∧ y.regs unit = a.regs unit := by
    let b := block i
    let l := layouts b
    have hread (p : ℕ) (hp : p < scratch) : a.mem p = x.mem p :=
      (congrFun hm p).trans (hz.2 p hp)
    have hboard (j : ℕ) (hj : j < l.router.realRows) : StridedLookupRAM.sourceAt (gather l) j < scratch := by
      have hbl := (h.valid b).real
      let k : Fin blockSize := ⟨j, hj.trans_le hbl⟩
      have hk : k.val < height m u b.1.val b.2.2 := h.height_eq b ▸ hj
      rw [show StridedLookupRAM.sourceAt (gather l) j = _ from source_eq h b k hk]
      exact (tagged_lt board _ _).trans_le h.taggedSpace
    have hv : Valid l W a.mem := { h.valid b with
      boardWords := fun j hj => (hread _ (hboard j hj)).symm ▸ (h.valid b).boardWords j hj
      identityWords := fun j hj => (hread _ ((Nat.add_lt_add_left hj _).trans_le
        (h.identityTable b))).trans ((h.valid b).identityWords j hj)
      allowedWords := fun j hj => (hread _ ((Nat.add_lt_add_left hj _).trans_le
        (h.allowedTable b))).trans ((h.valid b).allowedWords j hj)
      maskWords := fun j hj => (hread _ ((Nat.add_lt_add_left hj _).trans_le
        (h.maskTable b))).trans ((h.valid b).maskWords j hj)
      labelWords := fun j hj => (hread _ ((Nat.add_lt_add_left hj _).trans_le
        (h.routeTable b))).trans ((h.valid b).labelWords j hj) }
    have hinput (k : Fin blockSize) (hk : k.val < height m u b.1.val b.2.2) :
        a.mem (StridedLookupRAM.sourceAt (gather l) k.val) =
          RouteLabelsRAM.taggedOrbit (Conjugated.parity ((actualRow b.2.2 k hk).val / wide u))
            (Conjugated.parity ((actualRow b.2.2 k hk).val / dense u)) (q (actualRow b.2.2 k hk) b.2.1) := by
      rw [hread _ (hboard k.val (h.height_eq b ▸ hk)), source_eq h b k hk]
      exact h.orbits _ _
    obtain ⟨y, hy, ⟨hyResult, hyMem⟩, hyReg⟩ := ExecWithin.rename_post bank_injective
      (GatherRouteRAM.exec_correct l q hu b.2.1 b.2.2 (a.comap bank) (block_registers l a hfields)
        hv (h.height_eq b) hinput)
    have hkeep (r : Fin 54) (hr : 51 ≤ r.val) : y.regs r = a.regs r := hyReg _ (fun j he => by
      have hv := congrArg Fin.val he
      change j.val = r.val at hv
      omega)
    have hs : scratch ≤ l.router.source := h.temp b
    have ht : l.router.source + blockSize ≤ l.router.digits := hv.buffer
    have hd : l.router.digits + blockSize ≤ out := h.digitSpace b
    have hot : out ≤ l.router.output := by rw [h.output b]; exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    refine ⟨y, hy, ⟨?_, ?_⟩, hkeep _ (by decide), hkeep _ (by decide), hkeep _ (by decide)⟩
    · intro k hk
      by_cases he : k = i
      · subst k
        intro j hj
        have hv := hyResult j hj
        rw [h.output b, output_eq out b j hj] at hv
        exact hv
      · intro j hj
        let c := block k
        let row := actualRow c.2.2 j hj
        let p := physicalSlot out row c.2.1
        have hp : out ≤ p := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
        have hn : ¬(l.router.output ≤ p ∧ p < l.router.output + l.router.realRows) := by
          rintro ⟨hp₁, hp₂⟩
          let w := p - l.router.output
          have hw' : w < l.router.realRows := by unfold w; omega
          let v : Fin blockSize := ⟨w, hw'.trans_le hv.real⟩
          have hv' : v.val < height m u b.1.val b.2.2 := h.height_eq b ▸ hw'
          have hpos : p = l.router.output + v.val := by change p = l.router.output + w; unfold w; omega
          rw [h.output b, output_eq out b v hv'] at hpos
          obtain ⟨hrow, hcol⟩ := slot_injective out hpos
          obtain ⟨hstrip, hblock, _⟩ := actualRow_injective hu c.2.2 b.2.2 j v hj hv' hrow
          exact he (block.injective (Prod.ext (Fin.ext hstrip) (Prod.ext hcol hblock)))
        have hy' : y.mem p = z.mem p :=
          (hyMem p (by omega) (by omega) hn).trans (congrFun hm p)
        have hk' : k.val < i.val := by
          have hv : k.val ≠ i.val := fun h => he (Fin.ext h)
          omega
        change Label q hu row c.2.1 (y.mem p)
        rw [hy']
        exact hz.1 k hk' j hj
    · intro p hp
      exact (hyMem p (by omega) (by omega) (by have := h.scratchSpace; omega)).trans (hread p hp)
  let remaining (i : ℕ) := (47 * blockSize + 85) * (n - i)
  obtain ⟨y, hy, hfinal⟩ := RAMRegisterHeader.exec_stream cursor stop unit registers body
    (fun i => fields (layouts (block i))) P (fun _ => 47 * blockSize + 14) remaining x
    (by decide) (by decide) (by decide) (fun _ => rfl) (by decide) h.fits
    (by
      intro j hj
      change 71 + (47 * blockSize + 14) + remaining (j + 1) ≤ remaining j
      unfold remaining
      rw [show n - j = n - (j + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega)
    (by
      intro i z hz
      apply (h.header i).frame
      intro p _ hp
      have hi := i.isLt
      have hd := h.descriptors
      change p < base + i.val * 34 + 34 at hp
      exact hz.2 _ (by omega))
    (fun i z a hz hm _ _ _ _ hfields => hstep i z a hz hm hfields)
    (by decide) (by decide) (⟨by simp, fun _ _ => rfl⟩ : P 0 x) h.start h.finish h.step
  refine ⟨y, hy.mono (by simpa [remaining, n] using Nat.add_le_add_right (route_budget hw hu64) 2),
    ?_, hfinal.2⟩
  intro i j
  obtain ⟨t, b, k, hk, hrow⟩ := row_covered hu i
  let s := block.symm (t, j, b)
  have hready := hfinal.1 s s.isLt
  simp only [s, Equiv.apply_symm_apply] at hready
  simpa only [hrow] using hready k hk

end Rubik.Flat.FourChoice.RoutePassRAM
