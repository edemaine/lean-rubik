module

public import Rubik.Slotnet61OrbitLookup
public import Rubik.OrbitInputRAM
public import Rubik.CenterPlanInput
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Compute the entire array of stage masks in row-major order from the
preprocessed color array and the sampled permutation ranks. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RoutePass

open Cslib.WordRAM IntegerScores

def packBank (r : Fin 10) : Fin 30 := Fin.castLE (by decide) r
def lookupBank (r : Fin 9) : Fin 30 := Fin.castLE (by decide) (Fin.natAdd 10 r)

abbrev cursor : Fin 30 := 19
abbrev side : Fin 30 := 20
abbrev cells : Fin 30 := 21
abbrev source : Fin 30 := 22
abbrev choices : Fin 30 := 23
abbrev dest : Fin 30 := 24
abbrev one : Fin 30 := 25
abbrev colors : Fin 30 := 26
abbrev row : Fin 30 := 27
abbrev column : Fin 30 := 28
abbrev addr : Fin 30 := 29

private theorem pack_injective : Function.Injective packBank := Fin.castLE_injective (by decide)
private theorem lookup_injective : Function.Injective lookupBank := by
  intro a b h
  have hn := congrArg Fin.val h
  change 10 + a.val = 10 + b.val at hn
  exact Fin.ext (by omega)

private theorem not_pack {r : Fin 30} (hr : 10 ≤ r.val) (i : Fin 10) : packBank i ≠ r :=
  fun h => by have hn := congrArg Fin.val h; change i.val = r.val at hn; omega

private theorem not_lookup {r : Fin 30} (hr : r.val < 10 ∨ 19 ≤ r.val) (i : Fin 9) :
    lookupBank i ≠ r :=
  fun h => by have hn := congrArg Fin.val h; change 10 + i.val = r.val at hn; omega

abbrev last : Fin 30 := packBank OrbitInputRAM.lastAddr

abbrev digitCursor : Fin 30 := packBank OrbitInputRAM.cursor

abbrev digitLimit : Fin 30 := packBank OrbitInputRAM.limit

abbrev digitOne : Fin 30 := packBank OrbitInputRAM.one

abbrev digitSix : Fin 30 := packBank OrbitInputRAM.six

abbrev packed : Fin 30 := packBank OrbitInputRAM.key

abbrev rankCol : Fin 30 := lookupBank OrbitLookup.columnReg

abbrev rankRow : Fin 30 := lookupBank OrbitLookup.rowReg

abbrev orderReg : Fin 30 := lookupBank OrbitLookup.orderReg

abbrev orbitReg : Fin 30 := lookupBank OrbitLookup.orbitReg

abbrev mask : Fin 30 := lookupBank OrbitLookup.output

def init : Code .standard 30 := ram[
  row ← cursor / side;
  column ← cursor % side;
  addr ← column * side;
  addr ← addr + row;
  addr ← addr * colors;
  addr ← source + addr;
  last ← #23;
  last ← addr + last;
  digitCursor ← #0;
  digitLimit ← colors;
  digitOne ← one;
  digitSix ← #6;
  packed ← #0;
  addr ← choices + column;
  rankCol ← *addr;
  addr ← choices + row;
  rankRow ← *addr ]

def order : Code .standard 30 :=
  .branch (.lt row column) (ram[orderReg ← #1])
    (ram[orderReg ← #0])

def query : Code .standard 30 := ram[
  ⟪order⟫;
  orbitReg ← packed;
  ⟪OrbitLookup.code.rename lookupBank⟫ ]

def save : Code .standard 30 := ram[
  addr ← dest + cursor;
  *addr ← mask;
  cursor ← cursor + one ]

def step : Code .standard 30 :=
  .seq init (.seq (OrbitInputRAM.pack.rename packBank) (.seq query save))

def code : Code .standard 30 := .loop (.lt cursor cells) step

structure Registers (x : Data 30) (m raw ranks out table : ℕ) : Prop where
  width : x.regs side = m
  count : x.regs cells = m * m
  input : x.regs source = raw
  lettersBase : x.regs choices = ranks
  output : x.regs dest = out
  constOne : x.regs one = 1
  constColors : x.regs colors = 24
  alphabetSize : x.regs (lookupBank OrbitLookup.alphabetSize) = letters
  orbitSize : x.regs (lookupBank OrbitLookup.orbitSize) = 6 ^ 24
  tableBase : x.regs (lookupBank OrbitLookup.tableBase) = table

private theorem linear_lt {m : ℕ} (i j : Fin m) : i.val * m + j.val < m * m :=
  (show i.val * m + j.val < (i.val + 1) * m by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left j.isLt _).trans_le (Nat.mul_le_mul_right _ i.isLt)

def mappedWord {m : ℕ} (q : State m) (values : OrbitLookup.Key → ℕ)
    (ranks : Fin m → Fin letters) (p : ℕ) : ℕ :=
  if h : p < m * m then
    let hm : 0 < m := by
      by_contra! hn
      have he : m = 0 := by omega
      simp [he] at h
    let r : Fin m := ⟨p / m, (Nat.div_lt_iff_lt_mul hm).mpr h⟩
    let c : Fin m := ⟨p % m, Nat.mod_lt _ hm⟩
    values (OrbitLookup.query (decide (r < c)) (ranks c) (ranks r)
      (CenterPlanRAM.cellColors q c r))
  else 0

theorem mappedWord_at {m : ℕ} (q : State m) (values : OrbitLookup.Key → ℕ)
    (ranks : Fin m → Fin letters) (r c : Fin m) :
    mappedWord q values ranks (r.val * m + c.val) =
      values (OrbitLookup.query (decide (r < c)) (ranks c) (ranks r)
        (CenterPlanRAM.cellColors q c r)) := by
  rw [mappedWord, dite_eq_left (linear_lt r c)]
  have hr : (r.val * m + c.val) / m = r.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ c.pos, Nat.div_eq_of_lt c.isLt, Nat.zero_add]
  have hc : (r.val * m + c.val) % m = c.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  simp only [hr, hc, Fin.eta]

noncomputable def outputWord {m : ℕ} (q : State m) (alphabet : Fin letters → EvenWires)
    (ranks : Fin m → Fin letters) (p : ℕ) : ℕ := mappedWord q (OrbitLookup.value alphabet) ranks p

theorem outputWord_at {m : ℕ} (q : State m) (alphabet : Fin letters → EvenWires)
    (ranks : Fin m → Fin letters) (r c : Fin m) :
    outputWord q alphabet ranks (r.val * m + c.val) =
      OrbitLookup.value alphabet (OrbitLookup.query (decide (r < c)) (ranks c) (ranks r)
        (CenterPlanRAM.cellColors q c r)) :=
  mappedWord_at q (OrbitLookup.value alphabet) ranks r c

theorem outputWord_bit {m : ℕ} (scramble : List (Move m))
    (alphabet : Fin letters → EvenWires) (ranks : Fin m → Fin letters)
    (r c : Fin m) (hne : r ≠ c) (i : Fin 61) :
    (outputWord (execute scramble solved) alphabet ranks (r.val * m + c.val)).testBit i.val =
      choicesFor (scramble ++ sampleRows (alphabet ∘ ranks)) (stageAt i) c.succ r.succ := by
  rw [outputWord_at]
  rw [CenterPlanRAM.cellColors, ite_eq_right hne.symm]
  exact OrbitLookup.value_routeBit alphabet scramble r c hne ranks i

theorem outputWord_lt {m : ℕ} (q : State m) (alphabet : Fin letters → EvenWires)
    (ranks : Fin m → Fin letters) (p : ℕ) : outputWord q alphabet ranks p < 2 ^ 61 := by
  unfold outputWord mappedWord
  split
  · exact OrbitLookup.value_lt _ _
  · decide

private theorem order_exec {W : ℕ} (x : Data 30) (h : Fits W 1) :
    ExecWithin W order x
      (x.set (lookupBank OrbitLookup.orderReg) (if x.regs row < x.regs column then 1 else 0)) 3 := by
  unfold order
  split
  · rename_i hl
    exact (ExecWithin.branch_pos (cond := .lt row column) hl (.const h)).mono (by decide)
  · rename_i hn
    exact ExecWithin.branch_neg (cond := .lt row column) hn (.const (fits_zero W))

/-- Visit each ordered pair once, transpose its raw address, pack its 24 colors
and look up the stage mask after the selected row permutations. -/
theorem exec_values {m W raw ranks out table : ℕ} (q : State m) (values : OrbitLookup.Key → ℕ)
    (sample : Fin m → Fin letters) (x : Data 30)
    (hr : Registers x m raw ranks out table) (hc : x.regs cursor = 0)
    (hinput : raw + 24 * (m * m) ≤ out) (hrank : ranks + m ≤ out)
    (htable : table + OrbitLookup.tableLength ≤ out ∨ out + m * m ≤ table)
    (hw : Fits W (table + OrbitLookup.tableLength)) (houtFit : Fits W (out + m * m))
    (hcolors : CenterPlanRAM.InputColors raw q x.mem)
    (hchoices : ∀ j : Fin m, x.mem (ranks + j.val) = (sample j).val)
    (hkeys : ∀ k : OrbitLookup.Key, x.mem (table + k.index) = values k) :
    ∃ y, ExecWithin W code x y (204 * (m * m) + 2) ∧
      (∀ i < m * m, y.mem (out + i) = mappedWord q values sample i) ∧
      ∀ a, a < out ∨ out + m * m ≤ a → y.mem a = x.mem a := by
  have hoFit : Fits W out := houtFit.of_le (Nat.le_add_right ..)
  have hkeyFit : Fits W (6 ^ 24) := by
    have hletters : 0 < letters := by rw [letters_eq]; exact Fintype.card_pos
    have h : 6 ^ 24 ≤ OrbitLookup.tableLength := by
      apply Nat.le_mul_of_pos_left
      exact Nat.mul_pos (Nat.mul_pos (by decide) hletters) hletters
    exact hw.of_le (h.trans (Nat.le_add_left ..))
  have hsmall (n : ℕ) (hn : n ≤ 24) : Fits W n := hkeyFit.of_le (hn.trans (by decide))
  let P (j : ℕ) (y : Data 30) : Prop :=
    Registers y m raw ranks out table ∧
    (∀ i < j, y.mem (out + i) = mappedWord q values sample i) ∧
    ∀ a, a < out ∨ out + j ≤ a → y.mem a = x.mem a
  have hbody (y : Data 30) (hy : P (y.regs cursor) y) (hj : y.regs cursor < m * m) :
      ∃ z, ExecWithin W step y z 202 ∧ P (y.regs cursor + 1) z ∧
        z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨⟨hm, hn, hin, hchoicesBase, hout, hone, h24, hletters, hsize, htab⟩, hprefix, hmem⟩ := hy
    let j := y.regs cursor
    have hmpos : 0 < m := by by_contra! h; rw [show m = 0 by omega] at hj; simp at hj
    let r : Fin m := ⟨j / m, (Nat.div_lt_iff_lt_mul hmpos).mpr hj⟩
    let c : Fin m := ⟨j % m, Nat.mod_lt _ hmpos⟩
    let p := c.val * m + r.val
    let start := raw + 24 * p
    let finish := start + 23
    let orbit := CenterPlanRAM.cellColors q c r
    let k := OrbitLookup.query (decide (r < c)) (sample c) (sample r) orbit
    have hp := linear_lt c r
    have hfinish : finish < out := by dsimp [finish, start, p]; omega
    have hrowRank : y.mem (ranks + r.val) = (sample r).val :=
      (hmem _ (Or.inl (by have := r.isLt; omega))).trans (hchoices r)
    have hcolRank : y.mem (ranks + c.val) = (sample c).val :=
      (hmem _ (Or.inl (by have := c.isLt; omega))).trans (hchoices c)
    have horbit (i : Fin 24) : y.mem (start + i.val) = (orbit i).val := by
      have hi := i.isLt
      rw [hmem _ (Or.inl (by omega))]
      simpa only [p, start, orbit, CenterPlanRAM.orbitColors_eq] using hcolors p hp i
    let v := (y.set row r.val).set column c.val
      |>.set addr (c.val * m) |>.set addr p |>.set addr (24 * p) |>.set addr start
      |>.set (packBank OrbitInputRAM.lastAddr) 23 |>.set (packBank OrbitInputRAM.lastAddr) finish
      |>.set (packBank OrbitInputRAM.cursor) 0 |>.set (packBank OrbitInputRAM.limit) 24
      |>.set (packBank OrbitInputRAM.one) 1 |>.set (packBank OrbitInputRAM.six) 6
      |>.set (packBank OrbitInputRAM.key) 0 |>.set addr (ranks + c.val)
      |>.set (lookupBank OrbitLookup.columnReg) (sample c).val |>.set addr (ranks + r.val)
      |>.set (lookupBank OrbitLookup.rowReg) (sample r).val
    have hf (a : ℕ) (ha : a ≤ out) : Fits W a := hoFit.of_le ha
    have hrFit : Fits W r.val := hf _ (by have := r.isLt; omega)
    have hcFit : Fits W c.val := hf _ (by have := c.isLt; omega)
    have hmulFit : Fits W (c.val * m) := hf _ (by dsimp [finish, start, p] at hfinish; omega)
    have hpFit : Fits W p := hf _ (by dsimp [finish, start] at hfinish; omega)
    have hoffFit : Fits W (24 * p) := hf _ (by dsimp [finish, start] at hfinish; omega)
    have hbaseFit : Fits W start := hf _ (by dsimp [finish] at hfinish; omega)
    have hfinFit : Fits W finish := hf _ hfinish.le
    have hrcFit : Fits W (ranks + c.val) := hf _ (by have := c.isLt; omega)
    have hrrFit : Fits W (ranks + r.val) := hf _ (by have := r.isLt; omega)
    have hv : ExecWithin W init y v 17 := by
      have hrval : y.regs cursor / y.regs side = r.val := by rw [hm]
      have hcval : y.regs cursor % y.regs side = c.val := by rw [hm]
      have hoff : p * 24 = 24 * p := Nat.mul_comm ..
      unfold init
      ram_eval [v, r, c, p, start, finish, j, hm, hin, hchoicesBase, hone, h24, hcolRank,
        hrowRank, hrval, hcval, hoff, hrFit, hcFit, hmulFit, hpFit, hoffFit, hbaseFit, hfinFit,
        hrcFit, hrrFit, hsmall 0 (by decide), hsmall 6 (by decide), hsmall 23 (by decide)]
    obtain ⟨u, hu, ⟨hum, huk, _⟩, huframe⟩ := ExecWithin.rename_post pack_injective
      (OrbitInputRAM.exec_pack (v.comap packBank) orbit
        (by simp +decide [v, Data.comap, packBank, lookupBank])
        (by simp +decide [v, Data.comap, packBank, lookupBank])
        (by simp +decide [v, Data.comap, packBank, lookupBank, finish])
        (by simp +decide [v, Data.comap, packBank, lookupBank])
        (by simp +decide [v, Data.comap, packBank, lookupBank])
        (by simp +decide [v, Data.comap, packBank, lookupBank])
        horbit hkeyFit hfinFit)
    change u.mem = y.mem at hum
    have hup (a : Fin 30) (ha : 10 ≤ a.val) : u.regs a = v.regs a :=
      huframe a (not_pack ha)
    have hur : u.regs row = r.val := by rw [hup row (by decide)]; simp +decide [v, packBank, lookupBank]
    have huc : u.regs column = c.val := by rw [hup column (by decide)]; simp +decide [v, packBank, lookupBank]
    change u.regs (packBank OrbitInputRAM.key) = orbitKey orbit at huk
    let v₁ := u.set (lookupBank OrbitLookup.orderReg) k.order.val
    let v₂ := v₁.set (lookupBank OrbitLookup.orbitReg) k.orbit.val
    have he₁ : ExecWithin W order u v₁ 3 := by
      have he := order_exec u (hsmall 1 (by decide))
      rw [hur, huc] at he
      have hv₁ : (if r.val < c.val then 1 else 0) = k.order.val := by
        change _ = (decide (r < c)).toNat
        by_cases hl : r.val < c.val <;> simp [hl, Fin.lt_def]
      simpa only [v₁, hv₁] using he
    have he₂ : ExecWithin W (ram[orbitReg ← packed]
        : Code .standard 30) v₁ v₂ 1 := by
      have hk' : v₁.regs (packBank OrbitInputRAM.key) = k.orbit.val := by
        change _ = orbitKey orbit
        simpa +decide [v₁, packBank, lookupBank] using huk
      simpa only [v₂, hk'] using (ExecWithin.copy (w := W) (B := .standard) (x := v₁)
        (d := lookupBank OrbitLookup.orbitReg) (s := packBank OrbitInputRAM.key))
    have htab' : (v₂.comap lookupBank).mem (table + k.index) = values k := by
      have hi := k.index_lt
      change u.mem (table + k.index) = _
      rw [hum, hmem _ (by omega)]
      exact hkeys k
    have frame₂ (a : Fin 30) (ha : 10 ≤ a.val) (hh : a ≠ lookupBank OrbitLookup.orderReg)
        (hj' : a ≠ lookupBank OrbitLookup.orbitReg) : v₂.regs a = v.regs a := by
      simp only [v₂, v₁, Data.set_regs, Function.update_of_ne hh, Function.update_of_ne hj', hup a ha]
    obtain ⟨t, ht, ⟨htm, htv, htregs⟩, htframe⟩ := ExecWithin.rename_post lookup_injective
      (OrbitLookup.exec_value_frame (v₂.comap lookupBank) k
        (by simp +decide [v₂, v₁, Data.comap, lookupBank])
        (by change v₂.regs rankCol = (sample c).val; rw [frame₂ _ (by decide) (by decide) (by decide)]
            simp +decide [v, packBank, lookupBank])
        (by change v₂.regs rankRow = (sample r).val; rw [frame₂ _ (by decide) (by decide) (by decide)]
            simp +decide [v, packBank, lookupBank])
        (by simp only [v₂, Data.comap_regs, Data.set_regs, Function.update_self])
        (by change v₂.regs (lookupBank OrbitLookup.alphabetSize) = letters
            rw [frame₂ _ (by decide) (by decide) (by decide)]
            simpa +decide [v, packBank, lookupBank] using hletters)
        (by change v₂.regs (lookupBank OrbitLookup.orbitSize) = 6 ^ 24
            rw [frame₂ _ (by decide) (by decide) (by decide)]
            simpa +decide [v, packBank, lookupBank] using hsize)
        (by change v₂.regs (lookupBank OrbitLookup.tableBase) = table
            rw [frame₂ _ (by decide) (by decide) (by decide)]
            simpa +decide [v, packBank, lookupBank] using htab)
        hw htab')
    change t.mem = u.mem at htm
    have hframe (a : Fin 30) (ha : 19 ≤ a.val)
        (hrow : a ≠ row) (hcol : a ≠ column) (haddr : a ≠ addr) : t.regs a = y.regs a := by
      rw [htframe a (not_lookup (Or.inr ha))]
      have contra_order : a ≠ lookupBank OrbitLookup.orderReg :=
        fun h => not_lookup (Or.inr ha) _ h.symm
      have contra_orbit : a ≠ lookupBank OrbitLookup.orbitReg :=
        fun h => not_lookup (Or.inr ha) _ h.symm
      rw [frame₂ a (by omega) contra_order contra_orbit]
      have hpreg (i : Fin 10) : a ≠ packBank i := fun h => not_pack (by omega) i h.symm
      have hlreg (i : Fin 9) : a ≠ lookupBank i := fun h => not_lookup (Or.inr ha) i h.symm
      simp only [v, Data.set_regs, Function.update_of_ne hrow, Function.update_of_ne hcol,
        Function.update_of_ne haddr, Function.update_of_ne (hpreg _), Function.update_of_ne (hlreg _)]
    have hval : t.regs (lookupBank OrbitLookup.output) = mappedWord q values sample j := by
      have hfin : r.val * m + c.val = j := by
        simpa only [r, c, Nat.mul_comm] using Nat.div_add_mod j m
      rw [← hfin, mappedWord_at]
      exact htv
    have htout := (hframe dest (by decide) (by decide) (by decide) (by decide)).trans hout
    have htj : t.regs cursor = j := hframe cursor (by decide) (by decide) (by decide) (by decide)
    have htone := (hframe one (by decide) (by decide) (by decide) (by decide)).trans hone
    let z := (t.set addr (out + j)).write (out + j) (mappedWord q values sample j)
      |>.set cursor (j + 1)
    have hs : ExecWithin W save t z 3 := by
      have haFit : Fits W (out + j) := houtFit.of_le (by omega)
      have hjFit : Fits W (j + 1) := houtFit.of_le (by omega)
      unfold save
      ram_eval [z, htout, htj, htone, hval, haFit, hjFit]
    have hrun : ExecWithin W step y z 202 := hv.seq (hu.seq ((he₁.seq (he₂.seq ht)).seq hs))
    have hz : z.mem = Function.update y.mem (out + j) (mappedWord q values sample j) := by
      change Function.update t.mem _ _ = _
      rw [htm, hum]
    have hfixed (a : Fin 30) (ha : 19 ≤ a.val) (hrow : a ≠ row) (hcol : a ≠ column)
        (haddr : a ≠ addr) (hcursor : a ≠ cursor) : z.regs a = y.regs a := by
      rw [show z.regs a = t.regs a by simp only [z, Data.set_regs, Data.write_regs,
        Function.update_of_ne hcursor, Function.update_of_ne haddr]]
      exact hframe a ha hrow hcol haddr
    have htlookup (a : Fin 9) (ha : a ≠ OrbitLookup.address) (hb : a ≠ OrbitLookup.output)
        (hc' : a ≠ OrbitLookup.orderReg) (hd : a ≠ OrbitLookup.orbitReg)
        (he : a ≠ OrbitLookup.columnReg) (hf' : a ≠ OrbitLookup.rowReg) :
        z.regs (lookupBank a) = y.regs (lookupBank a) := by
      have hlt : (lookupBank a).val < 19 := by
        change 10 + a.val < 19
        have := a.isLt
        omega
      have check (r : Fin 30) (hr' : 19 ≤ r.val) : lookupBank a ≠ r :=
        fun h => by rw [h] at hlt; omega
      simp only [z, Data.set_regs, Data.write_regs, Function.update_of_ne (check _ (by decide : 19 ≤ addr.val)),
        Function.update_of_ne (check _ (by decide : 19 ≤ cursor.val))]
      change (t.comap lookupBank).regs a = _
      rw [htregs a ha hb]
      change v₂.regs (lookupBank a) = _
      rw [frame₂ _ (show 10 ≤ 10 + a.val by omega)
        (fun h => hc' (lookup_injective h)) (fun h => hd (lookup_injective h))]
      have hpack (i : Fin 10) : lookupBank a ≠ packBank i := by
        intro h
        have hh := congrArg Fin.val h
        change 10 + a.val = i.val at hh
        have := i.isLt
        omega
      simp only [v, Data.set_regs, Function.update_of_ne (hpack _),
        Function.update_of_ne (check _ (by decide : 19 ≤ row.val)),
        Function.update_of_ne (check _ (by decide : 19 ≤ column.val)),
        Function.update_of_ne (check _ (by decide : 19 ≤ addr.val)),
        Function.update_of_ne (fun h => he (lookup_injective h)),
        Function.update_of_ne (fun h => hf' (lookup_injective h))]
    refine ⟨z, hrun, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, by simp [z, j]⟩
    · exact (hfixed side (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm
    · exact (hfixed cells (by decide) (by decide) (by decide) (by decide) (by decide)).trans hn
    · exact (hfixed source (by decide) (by decide) (by decide) (by decide) (by decide)).trans hin
    · exact (hfixed choices (by decide) (by decide) (by decide) (by decide) (by decide)).trans hchoicesBase
    · exact (hfixed dest (by decide) (by decide) (by decide) (by decide) (by decide)).trans hout
    · exact (hfixed one (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone
    · exact (hfixed colors (by decide) (by decide) (by decide) (by decide) (by decide)).trans h24
    · exact (htlookup OrbitLookup.alphabetSize (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hletters
    · exact (htlookup OrbitLookup.orbitSize (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hsize
    · exact (htlookup OrbitLookup.tableBase (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans htab
    · intro i hi
      rw [hz]
      by_cases hij : i = j
      · subst i
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega : out + i ≠ out + j)]
        exact hprefix i (by omega)
    · intro a ha
      rw [hz, Function.update_of_ne (by omega : a ≠ out + j)]
      exact hmem a (by omega)
  have hstart : P (x.regs cursor) x := ⟨hr, by simp [hc], fun _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1.count) hbody (by omega) hstart
  exact ⟨y, by simpa [code, hc, Nat.mul_comm] using he, hy.2⟩

theorem exec {m W raw ranks out table : ℕ} (q : State m) (alphabet : Fin letters → EvenWires)
    (sample : Fin m → Fin letters) (x : Data 30)
    (hr : Registers x m raw ranks out table) (hc : x.regs cursor = 0)
    (hinput : raw + 24 * (m * m) ≤ out) (hrank : ranks + m ≤ out)
    (htable : table + OrbitLookup.tableLength ≤ out ∨ out + m * m ≤ table)
    (hw : Fits W (table + OrbitLookup.tableLength)) (houtFit : Fits W (out + m * m))
    (hcolors : CenterPlanRAM.InputColors raw q x.mem)
    (hchoices : ∀ j : Fin m, x.mem (ranks + j.val) = (sample j).val)
    (hkeys : ∀ i < OrbitLookup.tableLength, x.mem (table + i) = OrbitLookup.table alphabet i) :
    ∃ y, ExecWithin W code x y (204 * (m * m) + 2) ∧
      (∀ i < m * m, y.mem (out + i) = outputWord q alphabet sample i) ∧
      ∀ a, a < out ∨ out + m * m ≤ a → y.mem a = x.mem a :=
  exec_values q (OrbitLookup.value alphabet) sample x hr hc hinput hrank htable hw houtFit hcolors hchoices
    (fun k => (hkeys k.index k.index_lt).trans (OrbitLookup.table_index alphabet k))

theorem exec_reachable {m W raw ranks out table : ℕ} (scramble : List (Move m))
    (alphabet : Fin letters → EvenWires) (sample : Fin m → Fin letters) (x : Data 30)
    (hr : Registers x m raw ranks out table) (hc : x.regs cursor = 0)
    (hinput : raw + 24 * (m * m) ≤ out) (hrank : ranks + m ≤ out)
    (htable : table + OrbitLookup.tableLength ≤ out ∨ out + m * m ≤ table)
    (hw : Fits W (table + OrbitLookup.tableLength)) (houtFit : Fits W (out + m * m))
    (hcolors : CenterPlanRAM.InputColors raw (execute scramble solved) x.mem)
    (hchoices : ∀ j : Fin m, x.mem (ranks + j.val) = (sample j).val)
    (hkeys : ∀ i < OrbitLookup.tableLength, x.mem (table + i) = OrbitLookup.table alphabet i) :
    ∃ y, ExecWithin W code x y (204 * m ^ 2 + 2) ∧
      (∀ r c : Fin m, r ≠ c → ∀ i : Fin 61,
        (y.mem (out + (r.val * m + c.val))).testBit i.val =
          choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt i) c.succ r.succ) ∧
      (∀ j < m * m, y.mem (out + j) < 2 ^ 61) ∧
      ∀ a, a < out ∨ out + m * m ≤ a → y.mem a = x.mem a := by
  obtain ⟨y, he, hm, hf⟩ := exec (execute scramble solved) alphabet sample x hr hc
    hinput hrank htable hw houtFit hcolors hchoices hkeys
  refine ⟨y, by simpa only [pow_two] using he, ?_, ?_, hf⟩
  · intro r c hne i
    rw [hm _ (linear_lt r c), outputWord_bit scramble alphabet sample r c hne i]
  · intro j hj
    rw [hm j hj]
    exact outputWord_lt _ _ _ _

end Rubik.Cube.Slotnet61.RoutePass
