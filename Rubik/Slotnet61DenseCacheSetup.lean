module

public import Rubik.Slotnet61GeometryFields
public import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Initialize a whole cache stage by an arithmetic sweep of its addresses. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.DenseCacheSetup

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters

def length (m : ℕ) := m * (m * letters)
def heightAt (m d W b j : ℕ) : ℕ := rowBlockHeight d W b (j / (m * letters))

theorem heightAt_le (m d W b j : ℕ) (hd : d ≤ m) :
    heightAt m d W b j ≤ min m b := by
  unfold heightAt rowBlockHeight substripHeight stripHeight stripEnd
  exact le_min (min_le_right .. |>.trans ((Nat.sub_le ..).trans ((Nat.sub_le ..).trans
    ((min_le_left ..).trans hd)))) (min_le_left ..)

abbrev index : Fin 20 := 0
abbrev limit : Fin 20 := 1
abbrev dest : Fin 20 := 2
abbrev active : Fin 20 := 3
abbrev stripW : Fin 20 := 4
abbrev blockW : Fin 20 := 5
abbrev rowSize : Fin 20 := 6
abbrev powers : Fin 20 := 7
abbrev one : Fin 20 := 8
abbrev two : Fin 20 := 9
abbrev row : Fin 20 := 10
abbrev low : Fin 20 := 11
abbrev high : Fin 20 := 12
abbrev tmp : Fin 20 := 13
abbrev value : Fin 20 := 14

def strip : Code .standard 20 := ram[
  row ← index / rowSize;
  tmp ← row / stripW;
  low ← tmp * stripW;
  high ← low + stripW ]

def clamp (i : Fin 20) : Code .standard 20 :=
  .branch (.lt active i) (ram[i ← active]) (ram[i ← i])

def block : Code .standard 20 := ram[
  row ← row - low;
  row ← row / blockW;
  row ← row * blockW;
  high ← high - low;
  high ← high - row ]

def clampBlock : Code .standard 20 :=
  .branch (.lt blockW high) (ram[high ← blockW]) (ram[high ← high])

def read : Code .standard 20 := ram[
  tmp ← high * two;
  tmp ← powers + tmp;
  value ← *tmp ]

def write : Code .standard 20 := ram[
  *dest ← value;
  dest ← dest + one;
  index ← index + one ]

def calculate : Code .standard 20 :=
  .seq strip (.seq (clamp low) (.seq (clamp high) (.seq block clampBlock)))

def step : Code .standard 20 := .seq calculate (.seq read write)
def code : Code .standard 20 := .loop (.lt index limit) step

structure Registers (x : Data 20) (m d W b table : ℕ) : Prop where
  stop : x.regs limit = length m
  count : x.regs active = d
  width : x.regs stripW = W
  subwidth : x.regs blockW = b
  stride : x.regs rowSize = m * letters
  tableBase : x.regs powers = table
  c1 : x.regs one = 1
  c2 : x.regs two = 2

private theorem copy_min {w : ℕ} (x : Data 20) (cap arg : Fin 20) (d j : ℕ)
    (hd : x.regs cap = d) (hj : x.regs arg = j) :
    ExecWithin (B := .standard) w (.branch (.lt cap arg) (ram[arg ← cap]) (ram[arg ← arg]))
      x (x.set arg (min d j)) 3 := by
  have ht : (Cond.lt cap arg).Holds x ↔ d < j := by simp [Cond.holds_lt, hd, hj]
  by_cases h : d < j
  · rw [min_eq_left h.le]
    have he : ExecWithin w (ram[arg ← cap] : Code .standard 20) x (x.set arg d) 1 := by
      simpa only [hd] using (ExecWithin.copy (B := .standard) (w := w) (x := x) (d := arg) (s := cap))
    exact (ExecWithin.branch_pos (ht.mpr h) he).mono (by decide)
  · rw [min_eq_right (by omega : j ≤ d)]
    have he : ExecWithin w (ram[arg ← arg] : Code .standard 20) x (x.set arg j) 1 := by
      simpa only [hj] using (ExecWithin.copy (B := .standard) (w := w) (x := x) (d := arg) (s := arg))
    exact ExecWithin.branch_neg (mt ht.mp h) he

private theorem Registers.frame {x y : Data 20} {m d W b table : ℕ} (hr : Registers x m d W b table)
    (frame : ∀ i : Fin 20, 0 < i.val → i.val < 10 → i ≠ dest → y.regs i = x.regs i) :
    Registers y m d W b table :=
  ⟨(frame _ (by decide) (by decide) (by decide)).trans hr.stop,
    (frame _ (by decide) (by decide) (by decide)).trans hr.count,
    (frame _ (by decide) (by decide) (by decide)).trans hr.width,
    (frame _ (by decide) (by decide) (by decide)).trans hr.subwidth,
    (frame _ (by decide) (by decide) (by decide)).trans hr.stride,
    (frame _ (by decide) (by decide) (by decide)).trans hr.tableBase,
    (frame _ (by decide) (by decide) (by decide)).trans hr.c1,
    (frame _ (by decide) (by decide) (by decide)).trans hr.c2⟩

private theorem strip_exec {w j stride W : ℕ} (x : Data 20)
    (hi : x.regs index = j) (hs : x.regs rowSize = stride) (hw : x.regs stripW = W)
    (hf : Fits w (j / stride + W)) :
    let r := j / stride
    let a := r / W * W
    ∃ y, ExecWithin w strip x y 4 ∧ y.regs row = r ∧ y.regs low = a ∧ y.regs high = a + W ∧
      y.mem = x.mem ∧ ∀ i : Fin 20, i.val < 10 → y.regs i = x.regs i := by
  intro r a
  let k := r / W
  have hka : a ≤ r := Nat.div_mul_le_self ..
  have hk : k ≤ r := Nat.div_le_self ..
  have hrFit : Fits w r := hf.of_le (Nat.le_add_right ..)
  have hkFit := hrFit.of_le hk
  have haFit := hrFit.of_le hka
  have hzFit : Fits w (a + W) := hf.of_le (Nat.add_le_add_right hka _)
  let t := (x.set row r).set tmp k |>.set low a |>.set high (a + W)
  have ht : ExecWithin w strip x t 4 := by
    unfold strip
    ram_eval [t, r, k, a, hi, hs, hw, hrFit, hkFit, haFit, hzFit]
  refine ⟨t, ht, by simp +decide [t], by simp +decide [t], by simp [t], rfl, ?_⟩
  intro i hi
  have hne (j : Fin 20) (hj : 10 ≤ j.val) : i ≠ j := fun e => by
    have := congrArg Fin.val e
    omega
  simp only [t, Data.set_regs_of_ne (hne row (by decide)), Data.set_regs_of_ne (hne tmp (by decide)),
    Data.set_regs_of_ne (hne low (by decide)), Data.set_regs_of_ne (hne high (by decide))]

private theorem block_exec {w r l t b : ℕ} (x : Data 20) (hr : x.regs row = r)
    (hl : x.regs low = l) (ht : x.regs high = t) (hw : x.regs blockW = b)
    (hf : Fits w (max r t)) :
    let h := (t - l) - ((r - l) / b * b)
    ∃ y, ExecWithin w block x y 5 ∧ y.regs high = h ∧ y.mem = x.mem ∧
      ∀ i : Fin 20, i.val < 10 → y.regs i = x.regs i := by
  intro h
  let dr := r - l
  let q := dr / b
  let u := q * b
  let dh := t - l
  have hrel := hf.of_le ((Nat.sub_le r l).trans (le_max_left ..))
  have hq := hrel.of_le (Nat.div_le_self dr b)
  have hu := hrel.of_le (Nat.div_mul_le_self dr b)
  have hh := hf.of_le ((Nat.sub_le t l).trans (le_max_right ..))
  have hh' := hh.of_le (Nat.sub_le dh u)
  let y := (x.set row dr).set row q |>.set row u |>.set high dh |>.set high h
  have he : ExecWithin w block x y 5 := by
    unfold block
    ram_eval [y, h, dr, q, u, dh, hr, hl, ht, hw, hrel, hq, hu, hh, hh']
  refine ⟨y, he, by simp [y], rfl, ?_⟩
  intro i hi
  have hne (j : Fin 20) (hj : 10 ≤ j.val) : i ≠ j := fun e => by
    have := congrArg Fin.val e
    omega
  simp only [y, Data.set_regs_of_ne (hne row (by decide)), Data.set_regs_of_ne (hne high (by decide))]

private theorem height_exec {w m d W b table j : ℕ} (x : Data 20) (hr : Registers x m d W b table)
    (hd : d ≤ m) (hj : j < length m) (hi : x.regs index = j)
    (hf : Fits w (m + W)) :
    ∃ y, ExecWithin w calculate x y 18 ∧ y.regs high = heightAt m d W b j ∧ y.mem = x.mem ∧
      ∀ i : Fin 20, i.val < 10 → y.regs i = x.regs i := by
  let r := j / (m * letters)
  let a := r / W * W
  let z := a + W
  let lo := min d a
  let top := min d z
  let h := top - lo - ((r - lo) / b * b)
  have hm : 0 < m := by by_contra! h; simp [length, show m = 0 by omega] at hj
  have hl : 0 < letters := by rw [letters_eq]; exact Fintype.card_pos
  have hrm : r < m := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hm hl)).mpr hj
  obtain ⟨t, ht, htr, hta, htz, htm, hkeep⟩ := strip_exec x hi hr.stride hr.width
    (hf.of_le (Nat.add_le_add_right hrm.le _))
  let x₁ := t.set low lo
  let x₂ := x₁.set high top
  have h₁ : ExecWithin w (clamp low) t x₁ 3 :=
    copy_min t active low d a ((hkeep active (by decide)).trans hr.count) hta
  have h₂ : ExecWithin w (clamp high) x₁ x₂ 3 :=
    copy_min x₁ active high d z (by simpa +decide [x₁] using (hkeep active (by decide)).trans hr.count)
      (by simpa +decide [x₁] using htz)
  have hx₂ (i : Fin 20) (hi : i.val < 10) : x₂.regs i = x.regs i := by
    have hne (j : Fin 20) (hj : 10 ≤ j.val) : i ≠ j := fun e => by
      have := congrArg Fin.val e
      omega
    simpa only [x₁, x₂, Data.set_regs_of_ne (hne low (by decide)), Data.set_regs_of_ne (hne high (by decide))]
      using hkeep i hi
  have hfit : Fits w (max r top) := hf.of_le <| max_le
    (hrm.le.trans (Nat.le_add_right ..)) ((min_le_left ..).trans (hd.trans (Nat.le_add_right ..)))
  obtain ⟨x₃, he, hh, hmem, hframe⟩ := block_exec x₂
    (show x₂.regs row = r from by simpa +decide [x₂, x₁] using htr)
    (show x₂.regs low = lo from by simp +decide [x₂, x₁])
    (show x₂.regs high = top from by simp [x₂]) ((hx₂ blockW (by decide)).trans hr.subwidth) hfit
  let y := x₃.set high (min b h)
  have hy : ExecWithin w clampBlock x₃ y 3 :=
    copy_min x₃ blockW high b h ((hframe blockW (by decide)).trans ((hx₂ blockW (by decide)).trans hr.subwidth)) hh
  refine ⟨y, ht.seq (h₁.seq (h₂.seq (he.seq hy))), ?_, hmem.trans htm, ?_⟩
  · simp only [y, Data.set_regs_self, heightAt, rowBlockHeight, substripHeight, rowBlockIndex, stripHeight,
      stripStart, stripEnd, lo, top, a, z, r, h, Nat.add_mul, Nat.one_mul]
  · intro i hi
    have hne : i ≠ high := fun e => by subst i; change 12 < 10 at hi; omega
    exact (Data.set_regs_of_ne hne _).trans ((hframe i hi).trans (hx₂ i hi))

/-- Fill one stage of the cache. The stage-height table has an initial
product in the first word of each pair, and a weight in the second. -/
theorem exec {w m d W b table out factor : ℕ} (x : Data 20) (hr : Registers x m d W b table)
    (hd : d ≤ m) (hi : x.regs index = 0) (ho : x.regs dest = out)
    (hf : Fits w (m + W)) (hspace : Fits w (out + length m))
    (hTable : table + 2 * min m b < out)
    (hPowers : ∀ h ≤ min m b, x.mem (table + 2 * h) = factor ^ h) :
    ∃ y, ExecWithin w code x y (26 * length m + 2) ∧
      (∀ j < length m, y.mem (out + j) = factor ^ heightAt m d W b j) ∧
      ∀ a, a < out ∨ out + length m ≤ a → y.mem a = x.mem a := by
  let P (j : ℕ) (y : Data 20) := Registers y m d W b table ∧ y.regs dest = out + j ∧
    (∀ i < j, y.mem (out + i) = factor ^ heightAt m d W b i) ∧
    ∀ a, a < out ∨ out + j ≤ a → y.mem a = x.mem a
  have hstep (y : Data 20) (hy : P (y.regs index) y) (hj : y.regs index < length m) :
      ∃ z, ExecWithin w step y z 24 ∧ P (y.regs index + 1) z ∧ z.regs index = y.regs index + 1 := by
    let j := y.regs index
    let h := heightAt m d W b j
    let v := factor ^ h
    let p := out + j
    obtain ⟨t, ht, hth, htm, htr⟩ := height_exec y hy.1 hd hj (j := j) rfl hf
    have hbound := heightAt_le m d W b j hd
    have ha : table + 2 * h < out := lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hbound) _) hTable
    have haFit : Fits w (table + 2 * h) := hspace.of_le (ha.le.trans (Nat.le_add_right ..))
    have hmulFit := haFit.of_le (Nat.le_add_left (2 * h) table)
    have hmem : t.mem (table + 2 * h) = v :=
      (congrFun htm _).trans ((hy.2.2.2 _ (.inl ha)).trans (hPowers h hbound))
    let u := (t.set tmp (h * 2)).set tmp (table + 2 * h) |>.set value v
    have hu : ExecWithin w read t u 3 := by
      have htwo := (htr two (by decide)).trans hy.1.c2
      have htab := (htr powers (by decide)).trans hy.1.tableBase
      have he : h * 2 = 2 * h := Nat.mul_comm ..
      unfold read
      ram_eval [u, htwo, htab, show t.regs high = h from hth, haFit, hmulFit, hmem, he]
    have hur (i : Fin 20) (hi : i.val < 10) : u.regs i = y.regs i := by
      have hne (k : Fin 20) (hk : 10 ≤ k.val) : i ≠ k := fun e => by
        have := congrArg Fin.val e
        omega
      simpa only [u, Data.set_regs_of_ne (hne tmp (by decide)), Data.set_regs_of_ne (hne value (by decide))]
        using htr i hi
    have hd' : u.regs dest = p := (hur dest (by decide)).trans hy.2.1
    have hidx : u.regs index = j := hur index (by decide)
    have h1 := (hur one (by decide)).trans hy.1.c1
    have hv : u.regs value = v := Data.set_regs_self ..
    have hp : Fits w (p + 1) := hspace.of_le (by change out + j + 1 ≤ _; omega)
    have hjFit : Fits w (j + 1) := hspace.of_le (by omega)
    let z := (u.write p v).set dest (p + 1) |>.set index (j + 1)
    have hz : ExecWithin w write u z 3 := by
      unfold write
      ram_eval [z, hd', hidx, h1, hv, hp, hjFit]
    have hzr : Registers z m d W b table := hy.1.frame (fun i hpos hi hne => by
      have hi' : i ≠ index := fun he => by subst i; change 0 < 0 at hpos; omega
      simpa only [z, Data.set_regs_of_ne hi', Data.set_regs_of_ne hne, Data.write_regs_apply] using hur i hi)
    have hzm : z.mem = Function.update y.mem (out + j) (factor ^ heightAt m d W b j) := by
      change Function.update t.mem _ _ = Function.update y.mem _ _
      rw [htm]
    have hold : ∀ i < j, y.mem (out + i) = factor ^ heightAt m d W b i := hy.2.2.1
    have hframe : ∀ a, ¬(out ≤ a ∧ a < out + j) → y.mem a = x.mem a :=
      fun a ha => hy.2.2.2 a (by omega)
    obtain ⟨hnew, hfnew⟩ := prefix_write_step hold hframe hzm
    refine ⟨z, ht.seq (hu.seq hz), ⟨hzr, ?_, hnew, fun a ha => hfnew a (by omega)⟩, Data.set_regs_self ..⟩
    simp +decide [z, p, j, Nat.add_assoc]
  have hs : P (x.regs index) x := by
    rw [hi]
    exact ⟨hr, by simpa using ho, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1.stop) hstep (by omega) hs
  exact ⟨y, by simpa only [code, hi, Nat.sub_zero, Nat.mul_comm] using he, hy.2.2⟩

/-- The dense sweep computes exactly the values used by the geometrical
cache addresses for this stage. -/
theorem cacheValueFor {m d W : ℕ} (stages : List (Fin 61)) (width : Fin 61 → ℕ) (hw : ∀ i, 0 < width i) (hd : d ≤ m) (hW : 0 < W)
    (rank : EvenWires ≃ Fin letters) (e : Entry m)
    (he : e ∈ entries (gridSelectionFor stages width W (activeDepths m d))) (c : EvenWires) :
    let offset := ((firstRow e).val * m + e.column.val) * letters + (rank c).val
    offset < length m ∧
      heightAt m d W (width e.stage) offset = e.rows.card := by
  intro offset
  let r := (firstRow e).val
  let p := e.column.val * letters + (rank c).val
  have hl : 0 < letters := by rw [letters_eq]; exact Fintype.card_pos
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) e.column.isLt
  have hp : p < m * letters := by
    calc
      _ < (e.column.val + 1) * letters := by
        dsimp [p]
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left (rank c).isLt _
      _ ≤ _ := Nat.mul_le_mul_right _ e.column.isLt
  have ho : offset = r * (m * letters) + p := by dsimp [offset, r, p]; ring
  constructor
  · rw [ho, length]
    have hr := (firstRow e).isLt
    calc
      _ < (r + 1) * (m * letters) := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hp _
      _ ≤ _ := Nat.mul_le_mul_right _ hr
  · unfold heightAt
    rw [ho, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.mul_pos hm hl), Nat.div_eq_of_lt hp, Nat.zero_add]
    exact GeometryEnumeration.cacheHeight_eqFor stages width hw hd hW e he

theorem cacheValue {m d W u : ℕ} (hd : d ≤ m) (hu : 0 < u) (hW : 0 < W)
    (rank : EvenWires ≃ Fin letters) (e : Entry m)
    (he : e ∈ entries (gridSelection u W (activeDepths m d))) (c : EvenWires) :
    let offset := ((firstRow e).val * m + e.column.val) * letters + (rank c).val
    offset < length m ∧
      heightAt m d W (substripWidth e.stage u) offset = e.rows.card :=
  cacheValueFor sparseStages (fun i => substripWidth i u) (fun i => substripWidth_pos i hu) hd hW rank e he c

end Rubik.Cube.Slotnet61.DenseCacheSetup
