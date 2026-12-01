module

public import Rubik.Slotnet61GeometrySetup
import Mathlib.Tactic

/-! Entry registers and the fixed input tables for geometry generation. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GeometrySetup

open Cslib.WordRAM CoreRAM IntegerScores IntegerScores.DepthPass GeometryEnumeration

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

def shapeRegisters (l : Layout) (r : Fin 22) : ℕ :=
  match r.val with
  | 1 => GridShape.size l.side l.width
  | 2 => shapeBase l
  | 3 => l.active
  | 4 => l.unit
  | 5 => l.width
  | 6 => 1
  | 8 => 31
  | 9 => 61
  | 10 => 4
  | 11 => 5
  | _ => 0

def scheduleRegisters (l : Layout) (r : Fin 42) : ℕ :=
  match r.val with
  | 0 => l.gridDesc
  | 2 => 1
  | 3 => 4
  | 4 => 18
  | 5 => l.side
  | 6 => l.active
  | 7 => l.width
  | 8 => l.grid.masks
  | 9 => l.grid.temp
  | 10 => l.grid.records
  | 35 => shapeBase l
  | 36 => shapeBase l + 7 * GridShape.size l.side l.width
  | 38 => (l.side + 1).log2 + 1
  | 39 => padTagsBase l
  | _ => 0

def gridRegisters (l : Layout) : Fin 64 → ℕ :=
  Fin.append (shapeRegisters l) (scheduleRegisters l)

structure StageValues where
  seedBase : ℕ
  seedLimit : ℕ
  inv : ℕ
  denom : ℕ
  height : ℕ
  seed : ℕ
  len : ℕ
  out : ℕ
  active : ℕ
  width : ℕ
  subwidth : ℕ
  stride : ℕ
  table : ℕ

def stageRegistersOf (v : StageValues) (r : Fin 39) : ℕ :=
  match r.val with
  | 1 => v.seedBase
  | 2 => v.seedLimit
  | 3 => 1
  | 4 => v.inv
  | 5 => v.denom
  | 6 => 1
  | 8 => v.height
  | 9 => v.table
  | 10 => 1
  | 12 => v.seed
  | 13 => v.denom
  | 14 => 1
  | 15 => 2
  | 20 => v.len
  | 21 => v.out
  | 22 => v.active
  | 23 => v.width
  | 24 => v.subwidth
  | 25 => v.stride
  | 26 => v.table
  | 27 => 1
  | 28 => 2
  | _ => 0

def stageValues (l : Layout) (s : Fin 61) : StageValues :=
  ⟨11440 * l.unit, substripLimit s l.unit, IntegerScores.inverse, den,
    tableHeight l.side l.unit s + 1, unset s, DenseCacheSetup.length l.side,
    CacheSetup.stageBase l.side l.origin s, l.active, l.width, substripWidth s l.unit, l.side * letters,
    CacheSetup.weightBase l.side (weightBase l) s⟩

def stageRegisters (l : Layout) (s : Fin 61) : Fin 39 → ℕ := stageRegistersOf (stageValues l s)

def cacheRegisters (l : Layout) (r : Fin 429) : ℕ :=
  stageRegisters l (CacheSetup.stageID ⟨r.val / 39, by have := r.isLt; omega⟩)
    ⟨r.val % 39, Nat.mod_lt _ (by decide)⟩

noncomputable def selectorRegisters (l : Layout) : Fin 204 → ℕ :=
  Function.extend SelectorSetup.frozen
    (SelectorWorker.template l.grid l.origin l.raw l.routeTable l.gridDesc 0 (incidenceBase l)
      (rankOrderBase l) (weightBase l))
    (fun i => match i.val with
      | 201 => l.side
      | 202 => l.selectorDesc
      | 203 => 1
      | _ => 0)

noncomputable def registers (l : Layout) : Fin 727 → ℕ :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (gridRegisters l) (cacheRegisters l))
    (selectorRegisters l)) (RepairSetup.registers l)) (RankSetup.registers l.origin l.side))
    ![l.gridDesc, GridHeaders.registers.length, 0]

private theorem stage_slots (l : Layout) (i : Fin 11) (r : Fin 39) :
    cacheRegisters l (CacheSetup.bank i r) = stageRegisters l (CacheSetup.stageID i) r := by
  unfold cacheRegisters
  congr 2
  · apply Fin.ext
    change (i.val * 39 + r.val) / 39 = i.val
    have := r.isLt
    omega
  · change (i.val * 39 + r.val) % 39 = r.val
    have := r.isLt
    omega

private theorem selector_frozen_inj : Function.Injective SelectorSetup.frozen :=
  (Fin.castAdd_injective 200 4).comp (Fin.natAdd_injective 100 100)

private theorem selector_frozen_below (i : Fin 100) : (SelectorSetup.frozen i).val < 200 := by
  change 100 + i.val < 200
  have := i.isLt
  omega

private theorem selector_control (l : Layout) (i : Fin 204) (hi : 200 ≤ i.val) :
    selectorRegisters l i = match i.val with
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

private theorem stage_field_0 (v : StageValues) : stageRegistersOf v 0 = 0 := rfl
private theorem stage_field_1 (v : StageValues) : stageRegistersOf v 1 = v.seedBase := rfl
private theorem stage_field_2 (v : StageValues) : stageRegistersOf v 2 = v.seedLimit := rfl
private theorem stage_field_3 (v : StageValues) : stageRegistersOf v 3 = 1 := rfl
private theorem stage_field_4 (v : StageValues) : stageRegistersOf v 4 = v.inv := rfl
private theorem stage_field_5 (v : StageValues) : stageRegistersOf v 5 = v.denom := rfl
private theorem stage_field_6 (v : StageValues) : stageRegistersOf v 6 = 1 := rfl
private theorem stage_field_7 (v : StageValues) : stageRegistersOf v 7 = 0 := rfl
private theorem stage_field_8 (v : StageValues) : stageRegistersOf v 8 = v.height := rfl
private theorem stage_field_9 (v : StageValues) : stageRegistersOf v 9 = v.table := rfl
private theorem stage_field_10 (v : StageValues) : stageRegistersOf v 10 = 1 := rfl
private theorem stage_field_12 (v : StageValues) : stageRegistersOf v 12 = v.seed := rfl
private theorem stage_field_13 (v : StageValues) : stageRegistersOf v 13 = v.denom := rfl
private theorem stage_field_14 (v : StageValues) : stageRegistersOf v 14 = 1 := rfl
private theorem stage_field_15 (v : StageValues) : stageRegistersOf v 15 = 2 := rfl
private theorem stage_field_19 (v : StageValues) : stageRegistersOf v 19 = 0 := rfl
private theorem stage_field_20 (v : StageValues) : stageRegistersOf v 20 = v.len := rfl
private theorem stage_field_21 (v : StageValues) : stageRegistersOf v 21 = v.out := rfl
private theorem stage_field_22 (v : StageValues) : stageRegistersOf v 22 = v.active := rfl
private theorem stage_field_23 (v : StageValues) : stageRegistersOf v 23 = v.width := rfl
private theorem stage_field_24 (v : StageValues) : stageRegistersOf v 24 = v.subwidth := rfl
private theorem stage_field_25 (v : StageValues) : stageRegistersOf v 25 = v.stride := rfl
private theorem stage_field_26 (v : StageValues) : stageRegistersOf v 26 = v.table := rfl
private theorem stage_field_27 (v : StageValues) : stageRegistersOf v 27 = 1 := rfl
private theorem stage_field_28 (v : StageValues) : stageRegistersOf v 28 = 2 := rfl
private theorem cache_ready (l : Layout) (s : Fin 61) (x : Data 39)
    (h : ∀ r, x.regs r = stageRegisters l s r) :
    CacheSetup.Ready x l.side l.active l.width l.unit (CacheSetup.weightBase l.side (weightBase l) s)
      (CacheSetup.stageBase l.side l.origin s) s := by
  have h0 : x.regs 0 = 0 := (h 0).trans (stage_field_0 (stageValues l s))
  have h1 : x.regs 1 = 11440 * l.unit := (h 1).trans (stage_field_1 (stageValues l s))
  have h2 : x.regs 2 = substripLimit s l.unit := (h 2).trans (stage_field_2 (stageValues l s))
  have h3 : x.regs 3 = 1 := (h 3).trans (stage_field_3 (stageValues l s))
  have h4 : x.regs 4 = IntegerScores.inverse := (h 4).trans (stage_field_4 (stageValues l s))
  have h5 : x.regs 5 = den := (h 5).trans (stage_field_5 (stageValues l s))
  have h6 : x.regs 6 = 1 := (h 6).trans (stage_field_6 (stageValues l s))
  have h7 : x.regs 7 = 0 := (h 7).trans (stage_field_7 (stageValues l s))
  have h8 : x.regs 8 = tableHeight l.side l.unit s + 1 := (h 8).trans (stage_field_8 (stageValues l s))
  have h9 : x.regs 9 = CacheSetup.weightBase l.side (weightBase l) s := (h 9).trans (stage_field_9 (stageValues l s))
  have h10 : x.regs 10 = 1 := (h 10).trans (stage_field_10 (stageValues l s))
  have h12 : x.regs 12 = unset s := (h 12).trans (stage_field_12 (stageValues l s))
  have h13 : x.regs 13 = den := (h 13).trans (stage_field_13 (stageValues l s))
  have h14 : x.regs 14 = 1 := (h 14).trans (stage_field_14 (stageValues l s))
  have h15 : x.regs 15 = 2 := (h 15).trans (stage_field_15 (stageValues l s))
  have h19 : x.regs 19 = 0 := (h 19).trans (stage_field_19 (stageValues l s))
  have h20 : x.regs 20 = DenseCacheSetup.length l.side := (h 20).trans (stage_field_20 (stageValues l s))
  have h21 : x.regs 21 = CacheSetup.stageBase l.side l.origin s := (h 21).trans (stage_field_21 (stageValues l s))
  have h22 : x.regs 22 = l.active := (h 22).trans (stage_field_22 (stageValues l s))
  have h23 : x.regs 23 = l.width := (h 23).trans (stage_field_23 (stageValues l s))
  have h24 : x.regs 24 = substripWidth s l.unit := (h 24).trans (stage_field_24 (stageValues l s))
  have h25 : x.regs 25 = l.side * letters := (h 25).trans (stage_field_25 (stageValues l s))
  have h26 : x.regs 26 = CacheSetup.weightBase l.side (weightBase l) s := (h 26).trans (stage_field_26 (stageValues l s))
  have h27 : x.regs 27 = 1 := (h 27).trans (stage_field_27 (stageValues l s))
  have h28 : x.regs 28 = 2 := (h 28).trans (stage_field_28 (stageValues l s))
  exact ⟨⟨h1, h2, h4, h5, h6⟩, h0, h3, ⟨h8, h9, h12, h13, h14, h15⟩, h7, h10,
    ⟨h20, h22, h23, h24, h25, h26, h27, h28⟩, h19, h21⟩

theorem ready (l : Layout) (x : Data 727) (h : x.regs = registers l) : Registers l x := by
  have hg (i : Fin 64) : (x.comap gridBank).regs i = gridRegisters l i := by
    change x.regs (gridBank i) = _
    rw [h]
    rw [show gridBank i = Fin.castAdd 3 (Fin.castAdd 10 (Fin.castAdd 17 (Fin.castAdd 204
      (Fin.castAdd 429 i)))) from Fin.ext (Nat.zero_add i.val)]
    simp only [registers, Fin.append_left]
  have hc (i : Fin 429) : (x.comap cacheBank).regs i = cacheRegisters l i := by
    change x.regs (cacheBank i) = _
    rw [h]
    change registers l (Fin.castAdd 3 (Fin.castAdd 10 (Fin.castAdd 17 (Fin.castAdd 204 (Fin.natAdd 64 i))))) = _
    simp only [registers, Fin.append_left, Fin.append_right]
  have hs (i : Fin 204) : (x.comap selectorBank).regs i = selectorRegisters l i := by
    change x.regs (selectorBank i) = _
    rw [h]
    change registers l (Fin.castAdd 3 (Fin.castAdd 10 (Fin.castAdd 17 (Fin.natAdd 493 i)))) = _
    simp only [registers, Fin.append_left, Fin.append_right]
  have hr (i : Fin 17) : (x.comap repairBank).regs i = RepairSetup.registers l i := by
    change x.regs (repairBank i) = _
    rw [h]
    change registers l (Fin.castAdd 3 (Fin.castAdd 10 (Fin.natAdd 697 i))) = _
    simp only [registers, Fin.append_left, Fin.append_right]
  have hk (i : Fin 10) : (x.comap rankBank).regs i = RankSetup.registers l.origin l.side i := by
    change x.regs (rankBank i) = _
    rw [h]
    change registers l (Fin.castAdd 3 (Fin.natAdd 714 i)) = _
    simp only [registers, Fin.append_left, Fin.append_right]
  have hsh (i : Fin 22) : ((x.comap gridBank).comap GridSetup.shapeBank).regs i = shapeRegisters l i :=
    (hg (Fin.castAdd 42 i)).trans (Fin.append_left ..)
  have hsc (i : Fin 42) : ((x.comap gridBank).comap GridSetup.scheduleBank).regs i = scheduleRegisters l i :=
    (hg (Fin.natAdd 22 i)).trans (Fin.append_right ..)
  have hca (k : Fin 11) (i : Fin 39) :
      ((x.comap cacheBank).comap (CacheSetup.bank k)).regs i = stageRegisters l (CacheSetup.stageID k) i :=
    (hc (CacheSetup.bank k i)).trans (stage_slots l k i)
  have hS : (x.comap selectorBank).regs ∘ SelectorSetup.frozen =
      SelectorWorker.template l.grid l.origin l.raw l.routeTable l.gridDesc 0
        (incidenceBase l) (rankOrderBase l) (weightBase l) := by
    funext i
    exact (hs (SelectorSetup.frozen i)).trans (selector_frozen_inj.extend_apply _ _ i)
  have hCtrl (i : Fin 204) (hi : 200 ≤ i.val) := (hs i).trans (selector_control l i hi)
  have hb : x.regs gridBase = l.gridDesc := by rw [h]; rfl
  have hstr : x.regs gridStride = GridHeaders.registers.length := by rw [h]; rfl
  exact ⟨⟨hsh 1, hsh 3, hsh 4, hsh 5, hsh 6, hsh 7, hsh 8, hsh 9, hsh 10, hsh 11⟩,
    hsh 0, hsh 2, ⟨hsc 1, hsc 2, hsc 3, hsc 4, hsc 5, hsc 6, hsc 7, hsc 8, hsc 9, hsc 10,
      hsc 38, hsc 39⟩, hsc 35, hsc 0, hsc 36,
    fun i => cache_ready l _ _ (hca i),
    hS, hCtrl _ (by decide), hCtrl _ (by decide), hCtrl _ (by decide), hCtrl _ (by decide),
    funext hr, funext hk, hb, hstr⟩

/-- Only the fixed lookup tables are included in the input memory. -/
noncomputable def inputMemory {m d raw floor : ℕ} (hd : d ≤ m) (rank : EvenWires ≃ Fin letters)
    (input : ℕ → ℕ) : ℕ → ℕ :=
  let l := allocate m d raw floor hd
  fun a => if a < rankOrderBase l then initialFixedMemory (raw := raw) (floor := floor) hd rank input a
    else if a < padTagsBase l then ((columnRanks rank).map Fin.val)[a - rankOrderBase l]?.getD 0
    else if a < shapeBase l then GridStep.padTag (Fin.ofNat 61 (a - padTagsBase l))
    else 0

theorem inputMemory_input {m d raw floor : ℕ} (hd : d ≤ m) (rank : EvenWires ≃ Fin letters)
    (input : ℕ → ℕ) {a : ℕ} (ha : a < floor) :
    inputMemory (raw := raw) (floor := floor) hd rank input a = input a := by
  have hb : floor ≤ rankOrderBase (allocate m d raw floor hd) := by
    change floor ≤ floor + OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords
    omega
  unfold inputMemory
  rw [ite_eq_left (ha.trans_le hb)]
  exact initialFixedMemory_input hd rank input ha

theorem input_tables {m d raw floor : ℕ} (hd : d ≤ m) (rank : EvenWires ≃ Fin letters)
    (input : ℕ → ℕ) :
    Tables (allocate m d raw floor hd) rank (inputMemory (raw := raw) (floor := floor) hd rank input) := by
  let l := allocate m d raw floor hd
  have he : padTagsBase l = rankOrderBase l + letters := rfl
  have hf : shapeBase l = padTagsBase l + 61 := rfl
  refine ⟨fixed_frame hd rank (initialFixedGeometry (raw := raw) (floor := floor) hd rank input)
    (fun a ha => ite_eq_left ha), ?_, ?_⟩
  · let cs := (columnRanks rank).map Fin.val
    intro k
    let i := k.val
    change inputMemory (raw := raw) (floor := floor) hd rank input (rankOrderBase l + i) = cs[i]
    have hlen : cs.length = letters := by
      simp only [cs, List.length_map, SelectorCandidate.columnRanks_length]
    have hi : i < letters := hlen ▸ k.isLt
    unfold inputMemory
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right ..)), ite_eq_left (by omega : rankOrderBase l + i < padTagsBase l),
      Nat.add_sub_cancel_left]
    exact congrArg (·.getD 0) (List.getElem?_eq_getElem k.isLt)
  · intro i
    unfold inputMemory
    have h₁ : ¬padTagsBase l + i.val < rankOrderBase l := by omega
    have h₂ : ¬padTagsBase l + i.val < padTagsBase l := by omega
    have h₃ : padTagsBase l + i.val < shapeBase l := by have := i.isLt; omega
    rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃, Nat.add_sub_cancel_left]
    exact congrArg GridStep.padTag (Fin.ext (Nat.mod_eq_of_lt i.isLt))


theorem setup_width {m d raw floor prior : ℕ} (hd : d ≤ m) (hm : 88 ≤ m + 1)
    (hraw : raw + 24 * (m * m) ≤ floor) :
    let l := allocate m d raw floor hd
    Width l (CoreRAM.wordWidth l hd prior) := by
  intro l
  let w := CoreRAM.wordWidth l hd prior
  have hcore : CoreRAM.Space l hd w := allocate_space hd hraw
  have hf : Fits w l.output := hcore.outputFit.of_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have hcap : l.repairDesc + 7 * (m * m) = l.origin := repairCapacityEnd hd
  have hLower : l.origin ≤ l.grid.masks := by
    have hb := headerEnd_le_incidence (raw := raw) (floor := floor) hd
    change l.origin + 3 * m ≤ l.grid.masks at hb
    omega
  have hTemp : l.grid.masks + (m + 1) * m ≤ l.grid.temp := hcore.grid.masks
  have hGridEnd : l.grid.temp + 2 * m ≤ l.grid.records := hcore.grid.temp
  have hOut : l.grid.records + m ≤ l.output := hcore.grid.records
  have hBudget : 7 * (m * m) ≤ l.output := by omega
  have hN : (m + 1).log2 ≤ m + 1 := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self _ _
  have hU : 176 * l.unit ≤ m + 1 := (integerWidthUnit_le (m + 1)).trans hN
  have hW : l.width ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left hU _
  have hSq : 23 * m ≤ m * m := Nat.mul_le_mul_right _ (by omega)
  have hExpand : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
  have hSmall : 11264 * l.unit ≤ 64 * (m + 1) := by omega
  have hSize : Fits w m := hf.of_le (by omega)
  refine ⟨hf.of_le (by change m + l.width + 1 ≤ l.output; rw [hExpand] at hW; omega),
    hf.of_le (by omega), hf, hcore.score.le, ?_, ?_⟩
  · intro i
    have hbit := hcore.grid.keys i
    have hStrict : substripWidth i l.unit < w := by
      change substripWidth i l.unit + (m + 1).log2 + 1 < w at hbit
      omega
    exact ⟨hSize, hf.of_le (by
      change l.grid.masks + m * m ≤ l.output
      have hm' : m * m ≤ (m + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ m)
      omega), hf.of_le (by change l.grid.temp + m ≤ l.output; omega),
      Nat.pow_lt_pow_right (by decide : 1 < 2) hStrict,
      hcore.grid.tag.of_le (by decide)⟩
  · intro i
    have hbit := hcore.grid.keys i
    have hlen : GridJobs.bits l.side l.unit i < 2 ^ w := hbit.trans_le
      Nat.lt_two_pow_self.le
    exact hlen

end Rubik.Cube.Slotnet61.GeometrySetup
