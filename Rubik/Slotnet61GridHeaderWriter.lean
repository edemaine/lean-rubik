module

public import Rubik.Slotnet61GridHeaders
public import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Compute the fields of a grid job from its strip and block coordinates. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridHeaderWriter

open Cslib.WordRAM

abbrev dest : Fin 24 := 0
abbrev zero : Fin 24 := 1
abbrev one : Fin 24 := 2
abbrev four : Fin 24 := 3
abbrev eighteen : Fin 24 := 4
abbrev side : Fin 24 := 5
abbrev active : Fin 24 := 6
abbrev superWidth : Fin 24 := 7
abbrev masks : Fin 24 := 8
abbrev temp : Fin 24 := 9
abbrev records : Fin 24 := 10
abbrev strip : Fin 24 := 11
abbrev stage : Fin 24 := 12
abbrev first : Fin 24 := 13
abbrev height : Fin 24 := 14
abbrev frame : Fin 24 := 15
abbrev bits : Fin 24 := 16
abbrev padTurn : Fin 24 := 17
abbrev tag : Fin 24 := 18
abbrev start : Fin 24 := 19
abbrev secondTemp : Fin 24 := 20
abbrev sentinel : Fin 24 := 21
abbrev mask : Fin 24 := 22
abbrev rot : Fin 24 := 23

def blank : GridStep.Layout := ⟨0, 0, 0, 0, 0, 0, 0⟩

def blockInputs : List (Fin 24) :=
  [tag, zero, start, temp, height, side, stage, one, side, temp, secondTemp, bits,
    zero, records, records, side, side, active, superWidth, strip, one, height, first,
    mask, side, records, zero, zero, height, first, side, records, zero, sentinel]

def padInputs : List (Fin 24) :=
  [tag, zero, active, superWidth, strip, padTurn, one, eighteen]

def ordered (targets : List (Fin 100)) (inputs : List (Fin 24)) : List (Fin 24) :=
  GridHeaders.registers.map fun r => (((targets.zip inputs).find? fun p => p.1 == r).map Prod.snd).getD zero

def blockSources : List (Fin 24) :=
  ordered ((GridStep.blockFields blank 0 0 0 0 0).map Prod.fst) blockInputs

def padSources : List (Fin 24) :=
  ordered ((GridStep.padFields blank 0 0).map Prod.fst) padInputs

private theorem ordered_length (targets : List (Fin 100)) (inputs : List (Fin 24)) :
    (ordered targets inputs).length = GridHeaders.registers.length := List.length_map _

private theorem in_zip_right {as : List (Fin 100)} {bs : List (Fin 24)} {p : Fin 100 × Fin 24}
    (h : p ∈ as.zip bs) : p.2 ∈ bs := by
  induction as generalizing bs with
  | nil => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem ordered_safe (targets : List (Fin 100)) (inputs : List (Fin 24))
    (hs : ∀ r ∈ inputs, r ≠ dest) : ∀ r ∈ ordered targets inputs, r ≠ dest := by
  intro r hr
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
  cases he : (targets.zip inputs).find? (fun p => p.1 == k) with
  | none => decide
  | some p =>
    simp only [Option.map_some, Option.getD_some]
    exact hs p.2 (in_zip_right (List.mem_of_find?_eq_some he))

private theorem ordered_values (regs : Fin 24 → ℕ) (targets : List (Fin 100)) (inputs : List (Fin 24))
    (hz : regs zero = 0) :
    (ordered targets inputs).map regs =
      GridHeaders.registers.map (GridHeaders.value ((targets.zip inputs).map fun (r, v) => (r, regs v))) := by
  unfold ordered
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  rw [GridHeaders.value, List.find?_map]
  cases h : (targets.zip inputs).find? (fun p => p.1 == k) <;>
    simp [h, hz]

private theorem zip_values (v : Fin 24 → ℕ) (targets : List (Fin 100 × ℕ))
    (inputs : List (Fin 24)) (hs : inputs.map v = targets.map Prod.snd) :
    ((targets.map Prod.fst).zip inputs).map (fun (r, q) => (r, v q)) = targets := by
  change List.map (Prod.map id v) _ = _
  rw [← List.zip_map_right, hs]
  clear hs
  induction targets with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨r, q⟩ := a
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, ih]

def blockCompute : Code .standard 24 := ram[
  rot ← frame % four;
  tag ← stage * four;
  tag ← tag + rot;
  start ← first * side;
  start ← masks + start;
  secondTemp ← temp + side;
  sentinel ← one <<< height;
  mask ← sentinel - one ]

def blockCode : Code .standard 24 :=
  .seq blockCompute (RAMDescriptorWriter.store dest one blockSources)

def padCompute : Code .standard 24 := ram[tag ← #244]

def padCode : Code .standard 24 :=
  .seq padCompute (RAMDescriptorWriter.store dest one padSources)

structure Common (x : Data 24) (l : GridStep.Layout) (k : ℕ) : Prop where
  const0 : x.regs zero = 0
  const1 : x.regs one = 1
  limit : x.regs side = l.side
  limitActive : x.regs active = l.active
  width : x.regs superWidth = l.superWidth
  group : x.regs strip = k

structure BlockRegisters (x : Data 24) (l : GridStep.Layout) (i : Fin 61)
    (k : ℕ) (b : SubstripInterval l.side) (f : ℕ) : Prop extends Common x l k where
  const4 : x.regs four = 4
  maskBase : x.regs masks = l.masks
  tempBase : x.regs temp = l.temp
  recordBase : x.regs records = l.records
  stageID : x.regs stage = i.val
  firstRow : x.regs first = b.first
  rowCount : x.regs height = b.height
  frameID : x.regs frame = f
  keyBits : x.regs bits = GridJobs.bits l.side l.unit i

structure BlockRegistersFor (cfg : GridStep.Parameters) (x : Data 24) (l : GridStep.Layout) (i : Fin 61)
    (k : ℕ) (b : SubstripInterval l.side) (f : ℕ) : Prop extends Common x l k where
  const4 : x.regs four = 4
  maskBase : x.regs masks = l.masks
  tempBase : x.regs temp = l.temp
  recordBase : x.regs records = l.records
  stageID : x.regs stage = i.val
  firstRow : x.regs first = b.first
  rowCount : x.regs height = b.height
  frameID : x.regs frame = f
  keyBits : x.regs bits = GridJobs.bitsFor l.side cfg.width i

private theorem block_fieldsFor (cfg : GridStep.Parameters) {l : GridStep.Layout} (i : Fin 61) (k : ℕ)
    (b : SubstripInterval l.side) (f : ℕ) (v : Fin 24 → ℕ)
    (hs : blockInputs.map v = (GridStep.blockFieldsFor cfg l i k b.first b.height f).map Prod.snd)
    (hzero : v zero = 0) :
    blockSources.map v = (GridHeaders.fieldsFor cfg l ⟨k, i, .block b f⟩).map Prod.snd := by
  have hkeys : (GridStep.blockFields blank 0 0 0 0 0).map Prod.fst =
      (GridStep.blockFieldsFor cfg l i k b.first b.height f).map Prod.fst := rfl
  rw [blockSources, ordered_values _ _ _ hzero, hkeys]
  rw [zip_values v _ _ hs]
  simp only [GridHeaders.fieldsFor, GridHeaders.usedFieldsFor, List.map_map, Function.comp_def]

private theorem pad_fieldsFor (cfg : GridStep.Parameters) {l : GridStep.Layout} (i : Fin 61) (k : ℕ) (v : Fin 24 → ℕ)
    (hs : padInputs.map v = (GridStep.padFieldsFor cfg l i k).map Prod.snd)
    (hzero : v zero = 0) :
    padSources.map v = (GridHeaders.fieldsFor cfg l ⟨k, i, .pad⟩).map Prod.snd := by
  have hkeys : (GridStep.padFields blank 0 0).map Prod.fst =
      (GridStep.padFieldsFor cfg l i k).map Prod.fst := rfl
  rw [padSources, ordered_values _ _ _ hzero, hkeys]
  rw [zip_values v _ _ hs]
  simp only [GridHeaders.fieldsFor, GridHeaders.usedFieldsFor, List.map_map, Function.comp_def]

/-- The loop controls and coordinate inputs are unchanged by writing one
record. The six high registers are scratch space. -/
theorem block_execFor (cfg : GridStep.Parameters) {w out : ℕ} (l : GridStep.Layout) (i : Fin 61) (k : ℕ)
    (b : SubstripInterval l.side) (f : ℕ) (x : Data 24)
    (hr : BlockRegistersFor cfg x l i k b f) (hd : x.regs dest = out)
    (hfit : Fits w (out + GridHeaders.registers.length))
    (hstart : Fits w (l.masks + b.first * l.side)) (htemp : Fits w (l.temp + l.side))
    (hpow : Fits w (2 ^ b.height)) (htag : Fits w 244) :
    ∃ y, ExecWithin w blockCode x y (2 * GridHeaders.registers.length + 9) ∧
      Block.HoldsList out ((GridHeaders.fieldsFor cfg l ⟨k, i, .block b f⟩).map Prod.snd) y.mem ∧
      y.regs dest = out + GridHeaders.registers.length ∧
      (∀ a, a < out ∨ out + GridHeaders.registers.length ≤ a → y.mem a = x.mem a) ∧
      ∀ j : Fin 24, 0 < j.val → j.val < 18 → y.regs j = x.regs j := by
  let q := f % 4
  let t := i.val * 4 + q
  let s := l.masks + b.first * l.side
  let p := 2 ^ b.height
  have hq : q < 4 := Nat.mod_lt _ (by decide)
  have hi := i.isLt
  have hqFit := htag.of_le (show q ≤ 244 by omega)
  have htFit := htag.of_le (show t ≤ 244 by dsimp [t]; omega)
  have hmFit := htag.of_le (show i.val * 4 ≤ 244 by omega)
  have hfFit := hstart.of_le (Nat.le_add_left ..)
  have hsub := hpow.of_le (Nat.sub_le p 1)
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (by dsimp [p]; positivity)
  have hshift : (1 : ℕ) <<< b.height = p := by simp [p, Nat.shiftLeft_eq]
  let z := (x.set rot q).set tag (i.val * 4) |>.set tag t |>.set start (b.first * l.side) |>.set start s
    |>.set secondTemp (l.temp + l.side) |>.set sentinel p |>.set mask (p - 1)
  have he : ExecWithin w blockCompute x z 8 := by
    unfold blockCompute
    ram_eval [z, s, p, q, t, hr.frameID, hr.const4, hr.stageID, hr.firstRow, hr.limit, hr.maskBase,
      hr.tempBase, hr.const1, hr.rowCount, hqFit, htFit, hmFit, hfFit, htemp, hpow, hsub, hp, hshift, hstart]
  have hz (j : Fin 24) (hj : j.val < 18) : z.regs j = x.regs j := by
    have hne (a : Fin 24) (ha : 18 ≤ a.val) : j ≠ a := fun h => by
      have := congrArg Fin.val h
      omega
    simp only [z, Data.set_regs_of_ne (hne rot (by decide)), Data.set_regs_of_ne (hne tag (by decide)),
      Data.set_regs_of_ne (hne start (by decide)), Data.set_regs_of_ne (hne secondTemp (by decide)),
      Data.set_regs_of_ne (hne sentinel (by decide)), Data.set_regs_of_ne (hne mask (by decide))]
  have hblock : blockInputs.map z.regs = (GridStep.blockFieldsFor cfg l i k b.first b.height f).map Prod.snd := by
    simp +decide [blockInputs, GridStep.blockFieldsFor, z, GridStep.blockID, q, t, s, p,
      hr.stageID, hr.const0, hr.tempBase, hr.rowCount, hr.limit, hr.const1, hr.keyBits, hr.recordBase,
      hr.limitActive, hr.width, hr.group, hr.firstRow]
  have hv := block_fieldsFor cfg i k b f z.regs hblock ((hz zero (by decide)).trans hr.const0)
  have hlen : blockSources.length = GridHeaders.registers.length := ordered_length _ _
  obtain ⟨y, hy, hyd, hym, hyf, hyr⟩ := RAMDescriptorWriter.store_exec dest one z blockSources
    ((hz dest (by decide)).trans hd) ((hz one (by decide)).trans hr.const1) (by decide)
    (ordered_safe _ _ (by decide)) (by rwa [hlen])
  refine ⟨y, (he.seq hy).mono (by rw [hlen]; omega), hv ▸ hym, by simpa only [hlen] using hyd,
    ?_, fun j hpos hj => (hyr j (fun h => by subst j; change 0 < 0 at hpos; omega)).trans (hz j hj)⟩
  have hem : z.mem = x.mem := rfl
  simpa only [hlen, hem] using hyf

theorem pad_execFor (cfg : GridStep.Parameters) {w out : ℕ} (l : GridStep.Layout) (i : Fin 61) (k : ℕ) (x : Data 24)
    (hr : Common x l k) (hd : x.regs dest = out) (h18 : x.regs eighteen = 18)
    (hturn : x.regs padTurn = GridStep.padTagFor cfg i)
    (hfit : Fits w (out + GridHeaders.registers.length)) (htag : Fits w 244) :
    ∃ y, ExecWithin w padCode x y (2 * GridHeaders.registers.length + 2) ∧
      Block.HoldsList out ((GridHeaders.fieldsFor cfg l ⟨k, i, .pad⟩).map Prod.snd) y.mem ∧
      y.regs dest = out + GridHeaders.registers.length ∧
      (∀ a, a < out ∨ out + GridHeaders.registers.length ≤ a → y.mem a = x.mem a) ∧
      ∀ j : Fin 24, 0 < j.val → j.val < 18 → y.regs j = x.regs j := by
  let z := x.set tag 244
  have hpre : ExecWithin w padCompute x z 1 := ExecWithin.const htag
  have hvals : padInputs.map z.regs = (GridStep.padFieldsFor cfg l i k).map Prod.snd := by
    simp +decide [padInputs, GridStep.padFieldsFor, GridStep.padDispatchFor, z, hr.const0, hr.const1,
      hr.limitActive, hr.width, hr.group, h18, hturn]
  have hzero : z.regs zero = 0 := by simpa +decide [z] using hr.const0
  have hv := pad_fieldsFor cfg i k z.regs hvals hzero
  have hlen : padSources.length = GridHeaders.registers.length := ordered_length _ _
  obtain ⟨y, hy, hyd, hym, hyf, hyr⟩ := RAMDescriptorWriter.store_exec dest one z padSources
    (by simpa +decide [z] using hd) (by simpa +decide [z] using hr.const1) (by decide)
    (ordered_safe _ _ (by decide)) (by rwa [hlen])
  refine ⟨y, (hpre.seq hy).mono (by rw [hlen]; omega), hv ▸ hym, by simpa only [hlen] using hyd, ?_, ?_⟩
  · have hm : z.mem = x.mem := rfl
    simpa only [hlen, hm] using hyf
  · intro j hpos hj
    have hd' : j ≠ dest := fun h => by subst j; change 0 < 0 at hpos; omega
    have ht' : j ≠ tag := fun h => by subst j; change 18 < 18 at hj; omega
    exact (hyr j hd').trans (Data.set_regs_of_ne ht' _)

theorem block_exec {w out : ℕ} (l : GridStep.Layout) (i : Fin 61) (k : ℕ)
    (b : SubstripInterval l.side) (f : ℕ) (x : Data 24)
    (hr : BlockRegisters x l i k b f) (hd : x.regs dest = out)
    (hfit : Fits w (out + GridHeaders.registers.length))
    (hstart : Fits w (l.masks + b.first * l.side)) (htemp : Fits w (l.temp + l.side))
    (hpow : Fits w (2 ^ b.height)) (htag : Fits w 244) :
    ∃ y, ExecWithin w blockCode x y (2 * GridHeaders.registers.length + 9) ∧
      Block.HoldsList out ((GridHeaders.fields l ⟨k, i, .block b f⟩).map Prod.snd) y.mem ∧
      y.regs dest = out + GridHeaders.registers.length ∧
      (∀ a, a < out ∨ out + GridHeaders.registers.length ≤ a → y.mem a = x.mem a) ∧
      ∀ j : Fin 24, 0 < j.val → j.val < 18 → y.regs j = x.regs j := by
  let cfg := GridStep.standardParameters l.unit
  obtain ⟨hcommon, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hr
  exact block_execFor cfg l i k b f x ⟨hcommon, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
    hd hfit hstart htemp hpow htag

theorem pad_exec {w out : ℕ} (l : GridStep.Layout) (i : Fin 61) (k : ℕ) (x : Data 24)
    (hr : Common x l k) (hd : x.regs dest = out) (h18 : x.regs eighteen = 18)
    (hturn : x.regs padTurn = GridStep.padTag i)
    (hfit : Fits w (out + GridHeaders.registers.length)) (htag : Fits w 244) :
    ∃ y, ExecWithin w padCode x y (2 * GridHeaders.registers.length + 2) ∧
      Block.HoldsList out ((GridHeaders.fields l ⟨k, i, .pad⟩).map Prod.snd) y.mem ∧
      y.regs dest = out + GridHeaders.registers.length ∧
      (∀ a, a < out ∨ out + GridHeaders.registers.length ≤ a → y.mem a = x.mem a) ∧
      ∀ j : Fin 24, 0 < j.val → j.val < 18 → y.regs j = x.regs j :=
  pad_execFor (GridStep.standardParameters l.unit) l i k x hr hd h18 hturn hfit htag

end Rubik.Cube.Slotnet61.GridHeaderWriter
