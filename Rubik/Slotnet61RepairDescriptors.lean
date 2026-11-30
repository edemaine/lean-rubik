module

public import Rubik.Slotnet61RepairRAM
public import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import Mathlib.Tactic

/-! Generate the repair headers by scanning pairs of active depths. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RepairDescriptors

open Cslib.WordRAM

def record (m d W source table j : ℕ) : List ℕ :=
  let a := j / m
  let b := j % m
  if a < d ∧ b < d ∧ a ≠ b ∧ a / W = b / W then
    [source + (b * m + a), table, a + 1, b + 1, 0, 1, 18]
  else []

theorem record_length_le (m d W source table j : ℕ) :
    (record m d W source table j).length ≤ 7 := by
  unfold record
  dsimp only
  split <;> simp

private theorem record_prefix_bound (m d W source table n : ℕ) :
    ((List.range n).flatMap (record m d W source table)).length ≤ 7 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    have h := record_length_le m d W source table n
    omega

private theorem index_lt {m : ℕ} (a b : Fin m) : a.val * m + b.val < m * m := by
  calc
    _ < (a.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left b.isLt _
    _ ≤ _ := Nat.mul_le_mul_right _ a.isLt

private theorem product_at {m j : ℕ} (hj : j < m * m) :
    let hm : 0 < m := by by_contra! h; simp [show m = 0 by omega] at hj
    ((List.finRange m).product (List.finRange m))[j]'(by
      rw [show ((List.finRange m).product (List.finRange m)).length = m * m from
        (List.length_product _ _).trans (by simp only [List.length_finRange])]
      exact hj) =
      (⟨j / m, (Nat.div_lt_iff_lt_mul hm).mpr hj⟩, ⟨j % m, Nat.mod_lt j hm⟩) := by
  intro hm
  let a := j / m
  let b := j % m
  have ha : a < (List.finRange m).length := by
    simpa only [List.length_finRange] using (Nat.div_lt_iff_lt_mul hm).mpr hj
  have hb : b < ((List.finRange m).map ((List.finRange m)[a], ·)).length := by
    simpa only [List.length_map, List.length_finRange] using Nat.mod_lt j hm
  have h := List.getElem_flatMap_prefix_add (List.finRange m) (fun c => (List.finRange m).map (c, ·)) ha hb
  have ht : ((List.finRange m).take a |>.flatMap (fun c => (List.finRange m).map (c, ·))).length = a * m := by
    simp only [List.length_flatMap, List.length_map, List.length_finRange]
    change (List.map (Function.const _ m) ((List.finRange m).take a)).sum = _
    simp only [List.map_const, List.sum_replicate, List.length_take, List.length_finRange,
      min_eq_left (show a ≤ m by simpa using ha.le), nsmul_eq_mul]
    rfl
  have he : a * m + b = j := by simpa only [a, b, Nat.mul_comm (j / m)] using Nat.div_add_mod j m
  convert h using 1
  · simp only [List.product, ht, he]
  · apply Prod.ext <;> apply Fin.ext <;> simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, a, b]

/-- The stream is in the same pair order as the repair emission pass. -/
theorem records_eq (m d W source table : ℕ) :
    (List.range (m * m)).flatMap (record m d W source table) =
      (RepairRAM.items m d W source).flatMap fun p => (TablePacketStream.fields table p).map Prod.snd := by
  let ps := (List.finRange m).product (List.finRange m)
  let f (p : Fin m × Fin m) := if p.1 ≠ p.2 ∧ p.1.val / W = p.2.val / W ∧
      p.1.val < d ∧ p.2.val < d then (TablePacketStream.fields table (RepairRAM.item source p)).map Prod.snd else []
  have hf : ps.flatMap f = (RepairRAM.items m d W source).flatMap
      fun p => (TablePacketStream.fields table p).map Prod.snd := by
    simp only [ps, RepairRAM.items, RepairRAM.pairList, List.flatMap_map]
    generalize (List.finRange m).product (List.finRange m) = ls
    induction ls with
    | nil => rfl
    | cons p ls ih =>
      obtain ⟨a, b⟩ := p
      by_cases h : a ≠ b ∧ a.val / W = b.val / W ∧ a.val < d ∧ b.val < d <;>
        simp [f, h, ih]
  rw [← hf]
  simp only [List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · exact (List.length_map ..).trans (List.length_range.trans
      (((List.length_product (List.finRange m) (List.finRange m)).trans
        (by simp only [List.length_finRange])).symm.trans (List.length_map ..).symm))
  · intro j hj hj'
    have hlt : j < m * m := by simpa only [List.length_map, List.length_range] using hj
    simp only [List.getElem_map, List.getElem_range]
    have h := product_at hlt
    change ps[j]'(by simpa only [List.length_map] using hj') = _ at h
    simp only [h, record, f, RepairRAM.item, TablePacketStream.fields, List.map_cons, List.map_nil,
      Fin.val_succ, ne_eq, Fin.ext_iff]
    congr 1
    exact propext (by tauto)

abbrev index : Fin 17 := 0
abbrev limit : Fin 17 := 1
abbrev dest : Fin 17 := 2
abbrev side : Fin 17 := 3
abbrev active : Fin 17 := 4
abbrev width : Fin 17 := 5
abbrev source : Fin 17 := 6
abbrev table : Fin 17 := 7
abbrev zero : Fin 17 := 8
abbrev one : Fin 17 := 9
abbrev eighteen : Fin 17 := 10
abbrev first : Fin 17 := 11
abbrev second : Fin 17 := 12
abbrev firstStrip : Fin 17 := 13
abbrev secondStrip : Fin 17 := 14
abbrev slot : Fin 17 := 15

def divide : Code .standard 17 := ram[
  first ← index / side;
  second ← index % side;
  firstStrip ← first / width;
  secondStrip ← second / width ]

def fields : List (Fin 17) := [slot, table, first, second, zero, one, eighteen]

def emit : Code .standard 17 := .seq (ram[
  slot ← second * side;
  slot ← slot + first;
  slot ← source + slot;
  first ← first + one;
  second ← second + one ]) (RAMDescriptorWriter.store dest one fields)

def skip : Code .standard 17 := .op (.copy dest dest)

def select : Code .standard 17 :=
  .branch (.lt first active) (.branch (.lt second active)
    (.branch (.eq first second) skip (.branch (.eq firstStrip secondStrip) emit skip)) skip) skip

def advance : Code .standard 17 := ram[index ← index + one]

def step : Code .standard 17 := .seq divide (.seq select advance)

def code : Code .standard 17 := .loop (.lt index limit) step

structure Registers (x : Data 17) (m d W src tbl : ℕ) : Prop where
  total : x.regs limit = m * m
  mSide : x.regs side = m
  mActive : x.regs active = d
  stripWidth : x.regs width = W
  sourceBase : x.regs source = src
  tableBase : x.regs table = tbl
  constZero : x.regs zero = 0
  constOne : x.regs one = 1
  const18 : x.regs eighteen = 18

private theorem Registers.frame {x y : Data 17} {m d W src tbl : ℕ} (hx : Registers x m d W src tbl)
    (hf : ∀ i : Fin 17, 3 ≤ i.val → i.val ≤ 10 → y.regs i = x.regs i)
    (hl : y.regs limit = x.regs limit) : Registers y m d W src tbl :=
  ⟨hl.trans hx.total, (hf _ (by decide) (by decide)).trans hx.mSide,
    (hf _ (by decide) (by decide)).trans hx.mActive, (hf _ (by decide) (by decide)).trans hx.stripWidth,
    (hf _ (by decide) (by decide)).trans hx.sourceBase, (hf _ (by decide) (by decide)).trans hx.tableBase,
    (hf _ (by decide) (by decide)).trans hx.constZero, (hf _ (by decide) (by decide)).trans hx.constOne,
    (hf _ (by decide) (by decide)).trans hx.const18⟩

private theorem select_exec {w m d W src tbl j out : ℕ} (x : Data 17)
    (hr : Registers x m d W src tbl) (hj : j < m * m)
    (ha : x.regs first = j / m) (hb : x.regs second = j % m)
    (hfa : x.regs firstStrip = (j / m) / W) (hfb : x.regs secondStrip = (j % m) / W)
    (hd : x.regs dest = out) (hsrc : Fits w (src + m * m))
    (hout : Fits w (out + 7)) :
    ∃ y, ExecWithin w select x y 28 ∧ Registers y m d W src tbl ∧ y.regs index = x.regs index ∧
      y.regs dest = out + (record m d W src tbl j).length ∧
      Block.HoldsList out (record m d W src tbl j) y.mem ∧
      ∀ a, a < out ∨ out + (record m d W src tbl j).length ≤ a → y.mem a = x.mem a := by
  let a := j / m
  let b := j % m
  have hm : 0 < m := by by_contra! h; simp [show m = 0 by omega] at hj
  have hla : a < m := (Nat.div_lt_iff_lt_mul hm).mpr hj
  have hlb : b < m := Nat.mod_lt _ hm
  have haFit : Fits w (a + 1) := hsrc.of_le
    ((Nat.succ_le_of_lt hla).trans ((Nat.le_mul_of_pos_right _ hm).trans (Nat.le_add_left ..)))
  have hbFit : Fits w (b + 1) := hsrc.of_le
    ((Nat.succ_le_of_lt hlb).trans ((Nat.le_mul_of_pos_right _ hm).trans (Nat.le_add_left ..)))
  have hpair := index_lt (⟨b, hlb⟩ : Fin m) ⟨a, hla⟩
  change b * m + a < m * m at hpair
  have hsv : Fits w (src + (b * m + a)) := hsrc.of_le (by omega)
  have hsv₁ : Fits w (b * m) := hsv.of_le (by omega)
  have hsv₂ : Fits w (b * m + a) := hsv.of_le (by omega)
  have hskip : ExecWithin w skip x x 1 := by
    have h : x.set dest (x.regs dest) = x := by cases x; simp [Data.set]
    simpa only [skip, h] using (ExecWithin.copy (B := .standard) (w := w) (x := x) (d := dest) (s := dest))
  have hbranch (he : ¬(a < d ∧ b < d ∧ a ≠ b ∧ a / W = b / W))
      (h : ExecWithin w select x x 28) :
      ∃ y, ExecWithin w select x y 28 ∧ Registers y m d W src tbl ∧ y.regs index = x.regs index ∧
        y.regs dest = out + (record m d W src tbl j).length ∧
        Block.HoldsList out (record m d W src tbl j) y.mem ∧
        ∀ a, a < out ∨ out + (record m d W src tbl j).length ≤ a → y.mem a = x.mem a := by
    have hnil : record m d W src tbl j = [] := ite_eq_right he
    exact ⟨x, h, hr, rfl, by simpa [hnil] using hd, by rw [hnil]; exact Block.holdsList_nil _ _, fun _ _ => rfl⟩
  have htest₁ : (Cond.lt first active).Holds x ↔ a < d := by simp [Cond.holds_lt, ha, hr.mActive, a]
  have htest₂ : (Cond.lt second active).Holds x ↔ b < d := by simp [Cond.holds_lt, hb, hr.mActive, b]
  have htest₃ : (Cond.eq first second).Holds x ↔ a = b := by simp [Cond.holds_eq, ha, hb, a, b]
  have htest₄ : (Cond.eq firstStrip secondStrip).Holds x ↔ a / W = b / W := by
    simp [Cond.holds_eq, hfa, hfb, a, b]
  by_cases h₁ : a < d
  · by_cases h₂ : b < d
    · by_cases h₃ : a = b
      · apply hbranch (by tauto)
        exact (ExecWithin.branch_pos (htest₁.mpr h₁) (ExecWithin.branch_pos (htest₂.mpr h₂)
          (ExecWithin.branch_pos (htest₃.mpr h₃) hskip))).mono (by decide)
      · by_cases h₄ : a / W = b / W
        · let v := src + (b * m + a)
          let t := (x.set slot (b * m)).set slot (b * m + a) |>.set slot v
            |>.set first (a + 1) |>.set second (b + 1)
          have ht : ExecWithin w (ram[
              slot ← second * side; slot ← slot + first; slot ← source + slot;
              first ← first + one; second ← second + one] : Code .standard 17) x t 5 := by
            ram_eval [t, ha, hb, hr.mSide, hr.sourceBase, hr.constOne, a, b, v, hsv, hsv₁, hsv₂, haFit, hbFit]
          have htd : t.regs dest = out := by simpa +decide [t] using hd
          have ht1 : t.regs one = 1 := by simpa +decide [t] using hr.constOne
          obtain ⟨y, hy, hyd, hmem, hyf, hyr⟩ := RAMDescriptorWriter.store_exec dest one t fields
            htd ht1 (by decide) (by decide) hout
          have hre : fields.map t.regs = record m d W src tbl j := by
            have he : record m d W src tbl j = [v, tbl, a + 1, b + 1, 0, 1, 18] :=
              ite_eq_left ⟨h₁, h₂, h₃, h₄⟩
            rw [he]
            simp +decide [fields, t, hr.tableBase, hr.constZero, hr.constOne, hr.const18]
          have hf (i : Fin 17) (h₁ : i ≠ dest) (h₂ : i.val < 11) : y.regs i = x.regs i := by
            rw [hyr i h₁]
            have hne (k : Fin 17) (hk : 11 ≤ k.val) : i ≠ k := fun e => by
              have := congrArg Fin.val e
              omega
            simp only [t, Data.set_regs_of_ne (hne first (by decide)),
              Data.set_regs_of_ne (hne second (by decide)), Data.set_regs_of_ne (hne slot (by decide))]
          refine ⟨y, ?_, hr.frame (fun i hi hi' => hf i (fun h => by subst i; change 3 ≤ 2 at hi; omega) (by omega))
            (hf limit (by decide) (by decide)), hf index (by decide) (by decide), ?_, ?_, ?_⟩
          · have hrun : ExecWithin w emit x y (5 + (2 * fields.length + 1)) := ht.seq hy
            exact (ExecWithin.branch_pos (htest₁.mpr h₁) (ExecWithin.branch_pos (htest₂.mpr h₂)
              (ExecWithin.branch_neg (mt htest₃.mp h₃) (ExecWithin.branch_pos (htest₄.mpr h₄) hrun)))).mono
              (by decide)
          · simpa only [← hre, List.length_map] using hyd
          · exact hre ▸ hmem
          · have hm : t.mem = x.mem := rfl
            simpa only [← hre, List.length_map, hm] using hyf
        · apply hbranch (by tauto)
          exact (ExecWithin.branch_pos (htest₁.mpr h₁) (ExecWithin.branch_pos (htest₂.mpr h₂)
            (ExecWithin.branch_neg (mt htest₃.mp h₃) (ExecWithin.branch_neg (mt htest₄.mp h₄) hskip)))).mono
            (by decide)
    · apply hbranch (by tauto)
      exact (ExecWithin.branch_pos (htest₁.mpr h₁) (ExecWithin.branch_neg (mt htest₂.mp h₂) hskip)).mono
        (by decide)
  · apply hbranch (by tauto)
    exact (ExecWithin.branch_neg (mt htest₁.mp h₁) hskip).mono (by decide)

/-- Charge the square scan and every store of an accepted pair's header. -/
theorem exec {w m d W src tbl out : ℕ} (x : Data 17)
    (hr : Registers x m d W src tbl) (hi : x.regs index = 0)
    (hd : x.regs dest = out)
    (hsrc : Fits w (src + m * m)) (hout : Fits w (out + 7 * (m * m))) :
    ∃ y, ExecWithin w code x y (35 * (m * m) + 2) ∧
      let xs := (RepairRAM.items m d W src).flatMap fun p => (TablePacketStream.fields tbl p).map Prod.snd
      y.regs dest = out + xs.length ∧ Block.HoldsList out xs y.mem ∧
      ∀ a, a < out ∨ out + xs.length ≤ a → y.mem a = x.mem a := by
  have hbody (y : Data 17) (hy : Registers y m d W src tbl) (hj : y.regs index < m * m)
      (hp : y.regs dest = out + ((List.range (y.regs index)).flatMap (record m d W src tbl)).length) :
      let j := y.regs index
      let p := y.regs dest
      ∃ z, ExecWithin w step y z 33 ∧ Registers z m d W src tbl ∧ z.regs index = j + 1 ∧
        z.regs dest = p + (record m d W src tbl j).length ∧ Block.HoldsList p (record m d W src tbl j) z.mem ∧
        ∀ a, a < p ∨ p + (record m d W src tbl j).length ≤ a → z.mem a = y.mem a := by
    let j := y.regs index
    let p := y.regs dest
    let a := j / m
    let b := j % m
    have hm : 0 < m := by by_contra! h; simp [show m = 0 by omega] at hj
    have hidx : Fits w (j + 1) := hsrc.of_le (by omega)
    have ha := hidx.of_le ((Nat.div_le_self j m).trans (Nat.le_succ _))
    have hb := hidx.of_le ((Nat.mod_le j m).trans (Nat.le_succ _))
    have hfa := ha.of_le (Nat.div_le_self a W)
    have hfb := hb.of_le (Nat.div_le_self b W)
    have hpFit : Fits w (p + 7) := hout.of_le (by
      have hh := record_prefix_bound m d W src tbl j
      change p = out + ((List.range j).flatMap (record m d W src tbl)).length at hp
      omega)
    let t := (y.set first a).set second b |>.set firstStrip (a / W) |>.set secondStrip (b / W)
    have ht : ExecWithin w divide y t 4 := by
      unfold divide
      ram_eval [t, j, a, b, hy.mSide, hy.stripWidth, hm, ha, hb, hfa, hfb]
    have htr : Registers t m d W src tbl := by
      refine hy.frame (fun i hi hi' => ?_) (by simp +decide [t])
      have hne (k : Fin 17) (hk : 11 ≤ k.val) : i ≠ k := fun e => by
        have := congrArg Fin.val e
        omega
      simp only [t, Data.set_regs_of_ne (hne first (by decide)), Data.set_regs_of_ne (hne second (by decide)),
        Data.set_regs_of_ne (hne firstStrip (by decide)), Data.set_regs_of_ne (hne secondStrip (by decide))]
    obtain ⟨s, hs, hsr, hsi, hsd, hsh, hsf⟩ := select_exec (j := j) (out := p) t htr hj
      (by simp +decide [t, a]) (by simp +decide [t, b]) (by simp +decide [t, a])
      (by simp [t, b]) (by simp +decide [t, p]) hsrc hpFit
    have hsi' : s.regs index = j := hsi.trans (by simp +decide [t, j])
    let z := s.set index (j + 1)
    have hz : ExecWithin w advance s z 1 := by
      unfold advance
      ram_eval [z, hsi', hsr.constOne, hidx]
    have hzr : Registers z m d W src tbl := by
      refine hsr.frame (fun i hi _ => Data.set_regs_of_ne (fun e => ?_) _) (by simp +decide [z])
      subst i
      change 3 ≤ 0 at hi
      omega
    exact ⟨z, ht.seq (hs.seq hz), hzr, Data.set_regs_self .., by simpa +decide [z] using hsd, hsh, hsf⟩
  obtain ⟨y, he, _, hdest, hmem, hf⟩ := RAMDescriptorWriter.stream_exec index limit dest step
    (record m d W src tbl) (fun y => Registers y m d W src tbl) x hr hi hd (fun _ h => h.total) hbody
  rw [records_eq] at hdest hmem hf
  exact ⟨y, he, hdest, hmem, hf⟩

/-- Establish the individual header assertions used by the repair pass. -/
theorem exec_headers {w m d W src tbl out : ℕ} (x : Data 17)
    (hr : Registers x m d W src tbl) (hi : x.regs index = 0)
    (hd : x.regs dest = out) (hsrc : Fits w (src + m * m)) (hout : Fits w (out + 7 * (m * m))) :
    let items := RepairRAM.items m d W src
    ∃ y, ExecWithin w code x y (35 * (m * m) + 2) ∧
      y.regs dest = out + items.length * TablePacketStream.registers.length ∧
      (∀ i : Fin items.length,
        Block.HoldsList (out + i.val * TablePacketStream.registers.length)
          ((TablePacketStream.fields tbl (items.get i)).map Prod.snd) y.mem) ∧
      ∀ a, a < out ∨ out + items.length * TablePacketStream.registers.length ≤ a → y.mem a = x.mem a := by
  intro items
  let f := fun p : TablePacketStream.Item m => (TablePacketStream.fields tbl p).map Prod.snd
  have hl (p : TablePacketStream.Item m) : (f p).length = TablePacketStream.registers.length := rfl
  have he := RAMDescriptorWriter.records_length items f hl
  obtain ⟨y, hy, hd, hmem, hf⟩ := exec x hr hi hd hsrc hout
  change y.regs dest = out + (items.flatMap f).length at hd
  change ∀ a, a < out ∨ out + (items.flatMap f).length ≤ a → y.mem a = x.mem a at hf
  rw [he] at hd hf
  exact ⟨y, hy, hd, (RAMDescriptorWriter.holds_records_iff f hl).mp hmem, hf⟩

end Rubik.Cube.Slotnet61.RepairDescriptors
