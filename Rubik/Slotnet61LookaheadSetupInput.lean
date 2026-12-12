module

public import Rubik.Slotnet61LookaheadSetup
public import Rubik.Slotnet61GeometryInput
import all Rubik.Slotnet61GeometryInput
import all Rubik.Slotnet61GeometryImage
import Mathlib.Tactic

/-! Scalar register initialization and read-only tables for lookahead geometry. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Setup

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass GeometryEnumeration
open Rubik.Cube.Slotnet61.CoreRAM (Layout rankOrderBase padTagsBase shapeBase weightBase incidenceBase)
open Rubik.Cube.Slotnet61.GeometrySetup (StageValues stageRegistersOf shapeRegisters scheduleRegisters gridRegisters
  selector_frozen_inj selector_frozen_below)
open Rubik.Cube.Slotnet61.GeometrySetup (stage_field_0 stage_field_1 stage_field_2 stage_field_3 stage_field_4 stage_field_5 stage_field_6 stage_field_7 stage_field_8 stage_field_9 stage_field_10 stage_field_12 stage_field_13 stage_field_14 stage_field_15 stage_field_19 stage_field_20 stage_field_21 stage_field_22 stage_field_23 stage_field_24 stage_field_25 stage_field_26 stage_field_27 stage_field_28)
open Lookahead.Core (allocate allocate_space wordLimit wordWidth)

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

def stageValues (l : Layout) (s : Fin 61) : StageValues :=
  ⟨Scores.exponent l.unit, blockLimit s l.unit, Scores.inverse, Scores.den,
    Scores.height l.side l.unit s + 1, Scores.unset s, DenseCacheSetup.length l.side,
    CacheSetup.stageBase l.side l.origin s, l.active, l.width, blockWidth s l.unit, l.side * letters,
    CacheSetup.weightBase l.side (weightBase l) s⟩

def stageRegisters (l : Layout) (s : Fin 61) : Fin 39 → ℕ := stageRegistersOf (stageValues l s)

def cacheRegisters (l : Layout) (r : Fin 2379) : ℕ :=
  stageRegisters l (⟨r.val / 39, by have := r.isLt; omega⟩)
    ⟨r.val % 39, Nat.mod_lt _ (by decide)⟩

noncomputable def selectorRegisters (l : Layout) (floor : ℕ) : Fin 204 → ℕ :=
  Function.extend SelectorSetup.frozen
    (SelectorWorker.template l.grid l.origin l.raw floor l.gridDesc 0 (incidenceBase l)
      (rankOrderBase l) (weightBase l))
    (fun i => match i.val with
      | 201 => l.side
      | 202 => l.selectorDesc
      | 203 => 1
      | _ => 0)

noncomputable def registers (l : Layout) (floor : ℕ) : Fin 2677 → ℕ :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (gridRegisters l) (cacheRegisters l))
    (selectorRegisters l floor)) (RepairSetup.registers l)) (RankSetup.registers l.origin l.side))
    ![l.gridDesc, GridHeaders.registers.length, 0]

private theorem stage_slots (l : Layout) (i : Fin 61) (r : Fin 39) :
    cacheRegisters l (Cache.bank i r) = stageRegisters l i r := by
  unfold cacheRegisters
  congr 2
  · change (i.val * 39 + r.val) / 39 = i.val
    have := r.isLt
    omega
  · change (i.val * 39 + r.val) % 39 = r.val
    have := r.isLt
    omega

private theorem selector_control (l : Layout) (floor : ℕ) (i : Fin 204) (hi : 200 ≤ i.val) :
    selectorRegisters l floor i = match i.val with
      | 201 => l.side
      | 202 => l.selectorDesc
      | 203 => 1
      | _ => 0 := by
  simp only [selectorRegisters]
  apply Function.extend_apply'
  intro h
  obtain ⟨k, hk⟩ := h
  have hk' := selector_frozen_below k
  have he := congrArg Fin.val hk
  omega

private theorem cache_ready (l : Layout) (s : Fin 61) (x : Data 39)
    (h : ∀ r, x.regs r = stageRegisters l s r) :
    Cache.Ready x l.side l.active l.width l.unit (CacheSetup.weightBase l.side (weightBase l) s)
      (CacheSetup.stageBase l.side l.origin s) s := by
  have h0 : x.regs 0 = 0 := (h 0).trans (stage_field_0 (stageValues l s))
  have h1 : x.regs 1 = Scores.exponent l.unit := (h 1).trans (stage_field_1 (stageValues l s))
  have h2 : x.regs 2 = blockLimit s l.unit := (h 2).trans (stage_field_2 (stageValues l s))
  have h3 : x.regs 3 = 1 := (h 3).trans (stage_field_3 (stageValues l s))
  have h4 : x.regs 4 = Scores.inverse := (h 4).trans (stage_field_4 (stageValues l s))
  have h5 : x.regs 5 = Scores.den := (h 5).trans (stage_field_5 (stageValues l s))
  have h6 : x.regs 6 = 1 := (h 6).trans (stage_field_6 (stageValues l s))
  have h7 : x.regs 7 = 0 := (h 7).trans (stage_field_7 (stageValues l s))
  have h8 : x.regs 8 = Scores.height l.side l.unit s + 1 := (h 8).trans (stage_field_8 (stageValues l s))
  have h9 : x.regs 9 = CacheSetup.weightBase l.side (weightBase l) s := (h 9).trans (stage_field_9 (stageValues l s))
  have h10 : x.regs 10 = 1 := (h 10).trans (stage_field_10 (stageValues l s))
  have h12 : x.regs 12 = Scores.unset s := (h 12).trans (stage_field_12 (stageValues l s))
  have h13 : x.regs 13 = Scores.den := (h 13).trans (stage_field_13 (stageValues l s))
  have h14 : x.regs 14 = 1 := (h 14).trans (stage_field_14 (stageValues l s))
  have h15 : x.regs 15 = 2 := (h 15).trans (stage_field_15 (stageValues l s))
  have h19 : x.regs 19 = 0 := (h 19).trans (stage_field_19 (stageValues l s))
  have h20 : x.regs 20 = DenseCacheSetup.length l.side := (h 20).trans (stage_field_20 (stageValues l s))
  have h21 : x.regs 21 = CacheSetup.stageBase l.side l.origin s := (h 21).trans (stage_field_21 (stageValues l s))
  have h22 : x.regs 22 = l.active := (h 22).trans (stage_field_22 (stageValues l s))
  have h23 : x.regs 23 = l.width := (h 23).trans (stage_field_23 (stageValues l s))
  have h24 : x.regs 24 = blockWidth s l.unit := (h 24).trans (stage_field_24 (stageValues l s))
  have h25 : x.regs 25 = l.side * letters := (h 25).trans (stage_field_25 (stageValues l s))
  have h26 : x.regs 26 = CacheSetup.weightBase l.side (weightBase l) s := (h 26).trans (stage_field_26 (stageValues l s))
  have h27 : x.regs 27 = 1 := (h 27).trans (stage_field_27 (stageValues l s))
  have h28 : x.regs 28 = 2 := (h 28).trans (stage_field_28 (stageValues l s))
  exact ⟨⟨h1, h2, h4, h5, h6⟩, h0, h3, ⟨h8, h9, h12, h13, h14, h15⟩, h7, h10,
    ⟨h20, h22, h23, h24, h25, h26, h27, h28⟩, h19, h21⟩

theorem ready (l : Layout) (floor : ℕ) (x : Data 2677) (h : x.regs = registers l floor) : Registers l floor x := by
  have hg (i : Fin 64) : (x.comap gridBank).regs i = gridRegisters l i := by
    change x.regs (gridBank i) = _
    rw [h]
    rw [show gridBank i = Fin.castAdd 3 (Fin.castAdd 10 (Fin.castAdd 17 (Fin.castAdd 204
      (Fin.castAdd 2379 i)))) from Fin.ext (Nat.zero_add i.val)]
    simp only [registers, Fin.append_left]
  have hc (i : Fin 2379) : (x.comap cacheBank).regs i = cacheRegisters l i := by
    change x.regs (cacheBank i) = _
    rw [h]
    change registers l floor (Fin.castAdd 3 (Fin.castAdd 10 (Fin.castAdd 17 (Fin.castAdd 204 (Fin.natAdd 64 i))))) = _
    simp only [registers, Fin.append_left, Fin.append_right]
  have hs (i : Fin 204) : (x.comap selectorBank).regs i = selectorRegisters l floor i := by
    change x.regs (selectorBank i) = _
    rw [h]
    change registers l floor (Fin.castAdd 3 (Fin.castAdd 10 (Fin.castAdd 17 (Fin.natAdd 2443 i)))) = _
    simp only [registers, Fin.append_left, Fin.append_right]
  have hr (i : Fin 17) : (x.comap repairBank).regs i = RepairSetup.registers l i := by
    change x.regs (repairBank i) = _
    rw [h]
    change registers l floor (Fin.castAdd 3 (Fin.castAdd 10 (Fin.natAdd 2647 i))) = _
    simp only [registers, Fin.append_left, Fin.append_right]
  have hk (i : Fin 10) : (x.comap rankBank).regs i = RankSetup.registers l.origin l.side i := by
    change x.regs (rankBank i) = _
    rw [h]
    change registers l floor (Fin.castAdd 3 (Fin.natAdd 2664 i)) = _
    simp only [registers, Fin.append_left, Fin.append_right]
  have hsh (i : Fin 22) : ((x.comap gridBank).comap GridSetup.shapeBank).regs i = shapeRegisters l i :=
    (hg (Fin.castAdd 42 i)).trans (Fin.append_left ..)
  have hsc (i : Fin 42) : ((x.comap gridBank).comap GridSetup.scheduleBank).regs i = scheduleRegisters l i :=
    (hg (Fin.natAdd 22 i)).trans (Fin.append_right ..)
  have hca (k : Fin 61) (i : Fin 39) :
      ((x.comap cacheBank).comap (Cache.bank k)).regs i = stageRegisters l k i :=
    (hc (Cache.bank k i)).trans (stage_slots l k i)
  have hS : (x.comap selectorBank).regs ∘ SelectorSetup.frozen =
      SelectorWorker.template l.grid l.origin l.raw floor l.gridDesc 0
        (incidenceBase l) (rankOrderBase l) (weightBase l) := by
    funext i
    exact (hs (SelectorSetup.frozen i)).trans (selector_frozen_inj.extend_apply _ _ i)
  have hCtrl (i : Fin 204) (hi : 200 ≤ i.val) := (hs i).trans (selector_control l floor i hi)
  have hb : x.regs gridBase = l.gridDesc := by rw [h]; rfl
  have hstr : x.regs gridStride = GridHeaders.registers.length := by rw [h]; rfl
  exact ⟨⟨hsh 1, hsh 3, hsh 4, hsh 5, hsh 6, hsh 7, hsh 8, hsh 9, hsh 10, hsh 11⟩,
    hsh 0, hsh 2, ⟨hsc 1, hsc 2, hsc 3, hsc 4, hsc 5, hsc 6, hsc 7, hsc 8, hsc 9, hsc 10,
      hsc 38, hsc 39⟩, hsc 35, hsc 0, hsc 36,
    fun i => cache_ready l _ _ (hca i),
    hS, hCtrl _ (by decide), hCtrl _ (by decide), hCtrl _ (by decide), hCtrl _ (by decide),
    funext hr, funext hk, hb, hstr⟩

open CoreRAM (Section image image_at ordered_cons repairPointers repairPointers_at
  templateData templateData_at templateData_fits packet_memory_of_rows)

noncomputable def fixedSections (l : Layout) (floor : ℕ) (policy : RoutingPolicy)
    (rank : EvenWires ≃ Fin letters) : List Section :=
  [⟨floor, OrbitLookup.tableLength, TrialRecord.table policy rank.symm⟩,
    ⟨l.routeTable, OrbitLookup.tableLength, RouteRAM.table policy rank.symm⟩,
    ⟨l.repairPointers, OrbitLookup.tableLength, repairPointers⟩,
    ⟨l.repairTable, RepairRAM.templateWords, templateData rank.symm⟩]

/-- Install only dimension-independent tables alongside the input. -/
noncomputable def inputMemory (l : Layout) (floor : ℕ) (policy : RoutingPolicy)
    (rank : EvenWires ≃ Fin letters) (input : ℕ → ℕ) (a : ℕ) : ℕ :=
  if a < floor then input a
  else if a < rankOrderBase l then image (fixedSections l floor policy rank) a
  else if a < padTagsBase l then ((columnRanks rank).map Fin.val)[a - rankOrderBase l]?.getD 0
  else if a < shapeBase l then GridStep.padTagFor (GridRAM.parameters l.unit)
    (Fin.ofNat 61 (a - padTagsBase l))
  else 0

theorem inputMemory_input (l : Layout) (floor : ℕ) (policy : RoutingPolicy)
    (rank : EvenWires ≃ Fin letters) (input : ℕ → ℕ) {a : ℕ} (ha : a < floor) :
    inputMemory l floor policy rank input a = input a := ite_eq_left ha

theorem input_tables (m d raw floor : ℕ) (policy : RoutingPolicy) (rank : EvenWires ≃ Fin letters)
    (input : ℕ → ℕ) :
    let l := allocate m d raw floor
    Tables l floor policy rank (inputMemory l floor policy rank input) := by
  intro l
  let mem := inputMemory l floor policy rank input
  let a : Section := ⟨floor, OrbitLookup.tableLength, TrialRecord.table policy rank.symm⟩
  let b : Section := ⟨l.routeTable, OrbitLookup.tableLength, RouteRAM.table policy rank.symm⟩
  let c : Section := ⟨l.repairPointers, OrbitLookup.tableLength, repairPointers⟩
  let e : Section := ⟨l.repairTable, RepairRAM.templateWords, templateData rank.symm⟩
  let ss := [a, b, c, e]
  have hOrder : ss.Pairwise (fun x y => x.finish ≤ y.base) :=
    ordered_cons _ _ _ le_rfl (ordered_cons _ _ _ le_rfl
      (ordered_cons _ _ _ le_rfl (List.Pairwise.cons (by simp) List.Pairwise.nil)))
  have hEnd : e.finish = rankOrderBase l := rfl
  have hst : floor ≤ rankOrderBase l := by
    change floor ≤ floor + OrbitLookup.tableLength + OrbitLookup.tableLength +
      OrbitLookup.tableLength + RepairRAM.templateWords
    omega
  have fetch (s : Section) (hs : s ∈ ss) (hlo : floor ≤ s.base) (hhi : s.finish ≤ rankOrderBase l)
      (j : ℕ) (hj : j < s.size) : mem (s.base + j) = s.value j := by
    unfold mem inputMemory
    rw [ite_eq_right (not_lt.mpr (hlo.trans (Nat.le_add_right ..)))]
    have hl : s.base + j < rankOrderBase l := (Nat.add_lt_add_left hj _).trans_le hhi
    rw [ite_eq_left hl]
    exact image_at ss hOrder s hs j hj
  have hab : a.finish = b.base := rfl
  have hbc : b.finish = c.base := rfl
  have hce : c.finish = e.base := rfl
  have h₁ : floor ≤ b.base := Nat.le_add_right ..
  have h₂ : floor ≤ c.base := h₁.trans (Nat.le_add_right ..)
  have h₃ : floor ≤ e.base := h₂.trans (Nat.le_add_right ..)
  have he' : e.base ≤ rankOrderBase l := (Nat.le_add_right ..).trans_eq hEnd
  have hc' : c.finish ≤ rankOrderBase l := hce.le.trans he'
  have hb' : b.finish ≤ rankOrderBase l := hbc.le.trans ((Nat.le_add_right ..).trans hc')
  have ha' : a.finish ≤ rankOrderBase l := hab.le.trans ((Nat.le_add_right ..).trans hb')
  refine ⟨⟨fun i hi => fetch b (by simp [ss]) h₁ hb' i hi,
    fun i hi => fetch a (by simp [ss]) le_rfl ha' i hi,
    fun k => (fetch c (by simp [ss]) h₂ hc' k.index k.index_lt).trans (repairPointers_at k), ?_⟩, ?_, ?_⟩
  · apply packet_memory_of_rows RepairRAM.offset (RepairTemplate.forKey rank.symm) l.repairTable mem
    intro k i hi
    rw [Nat.add_assoc]
    exact (fetch e (by simp [ss]) h₃ hEnd.le _ (templateData_fits _ k hi)).trans (templateData_at _ k hi)
  · intro k
    let cs := (columnRanks rank).map Fin.val
    have hlen : cs.length = letters := by
      simp only [cs, List.length_map, SelectorCandidate.columnRanks_length]
    have hk : k.val < letters := by have h := k.isLt; change k.val < cs.length at h; omega
    change inputMemory l floor policy rank input (rankOrderBase l + k.val) = cs[k.val]
    unfold inputMemory padTagsBase
    rw [ite_eq_right (not_lt.mpr (hst.trans (Nat.le_add_right ..))),
      ite_eq_right (not_lt.mpr (Nat.le_add_right ..)), ite_eq_left (Nat.add_lt_add_left hk _),
      Nat.add_sub_cancel_left]
    exact congrArg (·.getD 0) (List.getElem?_eq_getElem k.isLt)
  · intro i
    have hrs : rankOrderBase l ≤ padTagsBase l := Nat.le_add_right ..
    have hlo : padTagsBase l ≤ padTagsBase l + i.val := Nat.le_add_right ..
    have hh : padTagsBase l + i.val < shapeBase l := Nat.add_lt_add_left i.isLt _
    unfold inputMemory
    rw [ite_eq_right (not_lt.mpr (hst.trans (hrs.trans hlo))),
      ite_eq_right (not_lt.mpr (hrs.trans hlo)), ite_eq_right (not_lt.mpr hlo),
      ite_eq_left hh, Nat.add_sub_cancel_left]
    exact congrArg (GridStep.padTagFor (GridRAM.parameters l.unit)) (Fin.ext (Nat.mod_eq_of_lt i.isLt))

theorem setup_width {m d raw floor prior : ℕ} (hd : d ≤ m)
    (hu : 0 < integerWidthUnitFor defaultBits (m + 1)) (hW : 0 < (176 * integerWidthUnit (m + 1)) ^ 2)
    (hraw : raw + 24 * (m * m) ≤ floor) :
    let l := allocate m d raw floor
    Width l (wordWidth l hd prior) := by
  intro l
  let w := wordWidth l hd prior
  have hcore : Core.Space l floor hd w := allocate_space hd hu hW hraw
  have hf : Fits w l.output := hcore.outputFit.of_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have hFit : Fits ((Core.wordLimit l hd).log2 + 1) (Core.wordLimit l hd) :=
    (Nat.log2_lt (by unfold Core.wordLimit; omega)).mp (Nat.lt_succ_self _)
  have hLim : Fits w (Core.wordLimit l hd) := hFit.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hSide : Fits w (m + l.width + 1) := hLim.of_le (by unfold Core.wordLimit; change m + l.width + 1 ≤ l.output + Core.gridTime l hd + 144 * (m * m) + 18 * (m + 1) + m + l.width + 246; omega)
  have hBlock : Fits w (Geometry.maxWidthFactor * l.unit) := by
    have hscore := hcore.score
    rw [show Geometry.maxWidthFactor * l.unit = Scores.exponent l.unit by
      simp only [Geometry.maxWidthFactor, Scores.exponent, Nat.mul_assoc]]
    unfold Scores.wordWidth at hscore
    exact (show _ ≤ w by omega).trans_lt Nat.lt_two_pow_self
  refine ⟨hSide, hBlock, hf, hcore.score, ?_, ?_⟩
  · intro i
    have hbit := hcore.grid.keys i
    have hStrict : (GridRAM.parameters l.unit).width i < w := by
      change (GridRAM.parameters l.unit).width i + (m + 1).log2 + 1 < w at hbit
      omega
    have hTemp := hcore.grid.temp
    have hOut := hcore.grid.records
    refine ⟨hSide.of_le (show m ≤ m + l.width + 1 by omega), hf.of_le ?_, hf.of_le (by omega),
      Nat.pow_lt_pow_right (by decide : 1 < 2) hStrict, hcore.grid.tag.of_le (by decide)⟩
    have hMask := hcore.grid.masks
    have hm' : m * m ≤ (m + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ m)
    change l.grid.masks + (m + 1) * m ≤ l.grid.temp at hMask
    change l.grid.masks + m * m ≤ l.output
    change l.grid.temp + 2 * m ≤ l.grid.records at hTemp
    change l.grid.records + m ≤ l.output at hOut
    omega
  · intro i
    exact (hcore.grid.keys i).trans_le Nat.lt_two_pow_self.le

end Rubik.Cube.Slotnet61.Lookahead.Setup
