module

public import Rubik.FlatJointTable
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Materialize the two virtual row planes for one pass. Each output cell
reads at most one fixed-size block from the immutable input board. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.LookupRAM

open Cslib.WordRAM Lookup
open Rubik.Flat.Ternary
open Conjugated (parity)

abbrev cursor : Fin 33 := 0
abbrev stop : Fin 33 := 1
abbrev dim : Fin 33 := 2
abbrev stripWidth : Fin 33 := 3
abbrev blockSize : Fin 33 := 4
abbrev keyRange : Fin 33 := 5
abbrev input : Fin 33 := 6
abbrev output : Fin 33 := 7
abbrev table : Fin 33 := 8
abbrev stage : Fin 33 := 9
abbrev one : Fin 33 := 10
abbrev two : Fin 33 := 11
abbrev fields : Fin 33 := 12
abbrev row : Fin 33 := 13
abbrev column : Fin 33 := 14
abbrev startRow : Fin 33 := 15
abbrev source : Fin 33 := 16
abbrev side : Fin 33 := 17
abbrev key : Fin 33 := 18
abbrev offset : Fin 33 := 19
abbrev addr : Fin 33 := 20
abbrev result : Fin 33 := 21

def packBank (i : Fin 11) : Fin 33 := Fin.natAdd 22 i
private theorem packBank_injective : Function.Injective packBank :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

abbrev pIndex := packBank PackRAM.index
abbrev pLimit := packBank PackRAM.limit
abbrev pSource := packBank PackRAM.source
abbrev pStride := packBank PackRAM.stride
abbrev pRadix := packBank PackRAM.radix
abbrev pOne := packBank PackRAM.one
abbrev pPower := packBank PackRAM.power
abbrev pOutput := packBank PackRAM.output

def prepare : Code .standard 33 := ram[
  row ← cursor / dim;
  side ← row % two;
  row ← row / two;
  column ← cursor % dim;
  startRow ← row / blockSize;
  startRow ← startRow * blockSize;
  source ← startRow * dim;
  source ← source + column;
  source ← source + input;
  pIndex ← #0;
  pLimit ← blockSize;
  pSource ← source;
  pStride ← dim;
  pRadix ← #16;
  pOne ← one;
  pPower ← one;
  pOutput ← #0 ]

def finish : Code .standard 33 := ram[
  key ← row / stripWidth;
  key ← key % two;
  key ← key * keyRange;
  key ← key + pOutput;
  key ← key * blockSize;
  offset ← row % blockSize;
  key ← key + offset;
  key ← key * fields;
  offset ← stage * two;
  offset ← offset + side;
  key ← key + offset;
  addr ← table + key;
  result ← *addr;
  addr ← output + cursor;
  *addr ← result;
  cursor ← cursor + one ]

def step : Code .standard 33 := .seq prepare (.seq (PackRAM.code.rename packBank) finish)
def code : Code .standard 33 := .loop (.lt cursor stop) step

structure Layout where
  m : ℕ
  w : ℕ
  t : ℕ
  source : ℕ
  target : ℕ
  table : ℕ
  stage : JointCover.Pass

def Layout.cells (l : Layout) : ℕ := 2 * l.m * l.m

structure Bounds (W : ℕ) (l : Layout) : Prop where
  inputEnd : Fits W (l.source + (l.m + blockRows l.t) * l.m)
  outputEnd : Fits W (l.target + l.cells)
  tableEnd : Fits W (l.table + Lookup.tableEnd l.t)
  block : Fits W (blockRows l.t)
  key : Fits W (16 ^ blockRows l.t)
  constant : Fits W 42

structure Registers (l : Layout) (x : Data 33) : Prop where
  count : x.regs stop = l.cells
  rows : x.regs dim = l.m
  width : x.regs stripWidth = l.w
  block : x.regs blockSize = blockRows l.t
  radix : x.regs keyRange = 16 ^ blockRows l.t
  src : x.regs input = l.source
  dst : x.regs output = l.target
  tbl : x.regs table = l.table
  pass : x.regs stage = l.stage.val
  unit : x.regs one = 1
  pair : x.regs two = 2
  size : x.regs fields = 42

private theorem registers_congr {l : Layout} {x y : Data 33} (h : Registers l x)
    (he : ∀ i : Fin 33, 1 ≤ i.val → i.val ≤ 12 → y.regs i = x.regs i) : Registers l y := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := h
  exact ⟨(he _ (by decide) (by decide)).trans a, (he _ (by decide) (by decide)).trans b,
    (he _ (by decide) (by decide)).trans c, (he _ (by decide) (by decide)).trans d,
    (he _ (by decide) (by decide)).trans e, (he _ (by decide) (by decide)).trans f,
    (he _ (by decide) (by decide)).trans g, (he _ (by decide) (by decide)).trans h,
    (he _ (by decide) (by decide)).trans i, (he _ (by decide) (by decide)).trans j,
    (he _ (by decide) (by decide)).trans k, (he _ (by decide) (by decide)).trans l⟩

set_option maxHeartbeats 1000000 in
private theorem prepare_exec {W cursorValue : ℕ} (l : Layout) (x : Data 33)
    (h : Registers l x) (hc : x.regs cursor = cursorValue) (hi : cursorValue < l.cells)
    (hf : Bounds W l) :
    ∃ y, ExecWithin W prepare x y 17 ∧ y.mem = x.mem ∧ Registers l y ∧
      y.regs cursor = cursorValue ∧ y.regs row = cursorValue / l.m / 2 ∧
      y.regs side = cursorValue / l.m % 2 ∧
      PackRAM.Registers (y.comap packBank) (blockRows l.t)
        (l.source + (cursorValue / l.m / 2 / blockRows l.t * blockRows l.t) * l.m +
          cursorValue % l.m) l.m 16 ∧
      (y.comap packBank).regs PackRAM.index = 0 ∧
      (y.comap packBank).regs PackRAM.power = 1 ∧
      (y.comap packBank).regs PackRAM.output = 0 := by
  let r := cursorValue / l.m
  let i := r / 2
  let j := cursorValue % l.m
  let B := blockRows l.t
  let b := i / B * B
  let start := l.source + b * l.m + j
  have hm : 0 < l.m := by
    by_contra! h
    have hm : l.m = 0 := by omega
    simp [Layout.cells, hm] at hi
  have hj : j < l.m := Nat.mod_lt _ hm
  have hr : r < 2 * l.m := (Nat.div_lt_iff_lt_mul hm).mpr hi
  have hir : i < l.m := by dsimp [i]; omega
  have hb : b ≤ i := Nat.div_mul_le_self _ _
  have hs : b * l.m + j < l.m * l.m := by
    have hmul : (b + 1) * l.m ≤ l.m * l.m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hmBound : Fits W l.m := hf.inputEnd.of_le
    ((Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ hm).trans (Nat.le_add_left _ _)))
  have hvR : Fits W r := hf.outputEnd.of_le (hr.le.trans
    ((Nat.le_mul_of_pos_right _ hm).trans (Nat.le_add_left _ _)))
  have hvI : Fits W i := hvR.of_le (Nat.div_le_self _ _)
  have hvJ : Fits W j := hmBound.of_le hj.le
  have hvB : Fits W b := hvI.of_le hb
  have hvQ : Fits W (i / B) := hvI.of_le (Nat.div_le_self _ _)
  have hvSide : Fits W (r % 2) := hf.constant.of_le (show r % 2 ≤ 42 from by omega)
  have hprod : l.m * l.m ≤ (l.m + blockRows l.t) * l.m :=
    Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have hvStart : Fits W start := hf.inputEnd.of_le (by unfold start; omega)
  have hvMul : Fits W (b * l.m) := hvStart.of_le (by unfold start; omega)
  have hvAdd : Fits W (b * l.m + j) := hvStart.of_le (by unfold start; omega)
  have hv16 : Fits W 16 := hf.constant.of_le (by decide)
  have hstart : b * l.m + j + l.source = start := by unfold start; omega
  let y := x.set row r |>.set side (r % 2) |>.set row i |>.set column j
    |>.set startRow (i / B) |>.set startRow b |>.set source (b * l.m) |>.set source (b * l.m + j)
    |>.set source start
    |>.set pIndex 0 |>.set pLimit B |>.set pSource start |>.set pStride l.m
    |>.set pRadix 16 |>.set pOne 1 |>.set pPower 1 |>.set pOutput 0
  have he : ExecWithin W prepare x y 17 := by
    unfold prepare
    ram_eval [y, r, i, j, B, b, start, hc, h.rows, h.block, h.src, h.pair, h.unit,
      hvR, hvI, hvJ, hvB, hvQ, hvSide, hvStart, hvMul, hvAdd, hv16, hstart]
  refine ⟨y, he, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply registers_congr h
    intro a ha hb
    have hn (d : Fin 33) (hd : 13 ≤ d.val) : a ≠ d := fun hh => by
      have := congrArg Fin.val hh
      omega
    simp only [y,
      Data.set_regs_of_ne (hn row (by decide)),
      Data.set_regs_of_ne (hn side (by decide)),
      Data.set_regs_of_ne (hn column (by decide)),
      Data.set_regs_of_ne (hn startRow (by decide)),
      Data.set_regs_of_ne (hn source (by decide)),
      Data.set_regs_of_ne (hn pIndex (by decide)),
      Data.set_regs_of_ne (hn pLimit (by decide)),
      Data.set_regs_of_ne (hn pSource (by decide)),
      Data.set_regs_of_ne (hn pStride (by decide)),
      Data.set_regs_of_ne (hn pRadix (by decide)),
      Data.set_regs_of_ne (hn pOne (by decide)),
      Data.set_regs_of_ne (hn pPower (by decide)),
      Data.set_regs_of_ne (hn pOutput (by decide))]
  · simp +decide [y, hc]
  · simp +decide [y, i, r]
  · simp +decide [y, r]
  · constructor <;> simp +decide [y, packBank, start, b, B, i, r, j, Data.comap]
  · simp +decide [y, packBank, Data.comap]
  · simp +decide [y, packBank, Data.comap]
  · simp +decide [y, packBank, Data.comap]

private theorem tableIndex_lt (l : Layout) (p : Bool) {v i j : ℕ}
    (hv : v < 16 ^ blockRows l.t) (hi : i < blockRows l.t) (hj : j < 2) :
    tableIndex (blockRows l.t) p v i l.stage.val j < tableEnd l.t := by
  have hp : p.toNat ≤ 1 := Bool.toNat_le _
  have hk : p.toNat * 16 ^ blockRows l.t + v < 2 * 16 ^ blockRows l.t := by
    have h := Nat.mul_le_mul_right (16 ^ blockRows l.t) hp
    simp only [Nat.one_mul] at h
    omega
  have hk' : (p.toNat * 16 ^ blockRows l.t + v) * blockRows l.t + i <
      2 * 16 ^ blockRows l.t * blockRows l.t := by
    have h := Nat.mul_le_mul_right (blockRows l.t) (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at h
    omega
  have h := Nat.mul_le_mul_right 42 (Nat.succ_le_of_lt hk')
  rw [Nat.succ_mul] at h
  have := l.stage.isLt
  unfold tableIndex tableEnd
  omega

private theorem parity_toNat (n : ℕ) : (parity n).toNat = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [parity, h]

set_option maxHeartbeats 1200000 in
private theorem finish_exec {W n i sideValue v : ℕ} (l : Layout) (x : Data 33)
    (h : Registers l x) (hf : Bounds W l) (hn : n < l.cells)
    (hc : x.regs cursor = n) (hi : x.regs row = i) (hir : i < l.cells)
    (hs : x.regs side = sideValue) (hs₂ : sideValue < 2)
    (hv : x.regs pOutput = v) (hvr : v < 16 ^ blockRows l.t)
    (hB : 0 < blockRows l.t) :
    let index := tableIndex (blockRows l.t) (parity (i / l.w)) v (i % blockRows l.t) l.stage.val sideValue
    ∃ y, ExecWithin W finish x y 16 ∧ Registers l y ∧ y.regs cursor = n + 1 ∧
      y.mem (l.target + n) = x.mem (l.table + index) ∧
      ∀ a, a ≠ l.target + n → y.mem a = x.mem a := by
  let B := blockRows l.t
  let p := parity (i / l.w)
  let q := p.toNat * 16 ^ B + v
  let off := i % B
  let base := q * B + off
  let digit := (l.stage.val * 2 + sideValue)
  let index := tableIndex B p v off l.stage.val sideValue
  let read := l.table + index
  let write := l.target + n
  let bit := x.mem read
  have hoff : off < B := Nat.mod_lt _ hB
  have hint : index < tableEnd l.t := tableIndex_lt l p hvr hoff hs₂
  have hif : Fits W index := hf.tableEnd.of_le (hint.le.trans (Nat.le_add_left _ _))
  have hbf : Fits W (base * 42) := hif.of_le (by unfold index tableIndex base q; omega)
  have hbase : Fits W base := hbf.of_le (Nat.le_mul_of_pos_right _ (by decide))
  have hm : Fits W (q * B) := hbase.of_le (by unfold base; omega)
  have hqf : Fits W q := hm.of_le (Nat.le_mul_of_pos_right _ hB)
  have hpm : Fits W (p.toNat * 16 ^ B) := hqf.of_le (by unfold q; omega)
  have hpf : Fits W p.toNat := hf.constant.of_le ((Bool.toNat_le p).trans (by decide))
  have hpow : Fits W (i / l.w) := by
    exact hf.outputEnd.of_le ((Nat.div_le_self ..).trans (hir.le.trans (Nat.le_add_left _ _)))
  have hof : Fits W off := hf.block.of_le hoff.le
  have hdf : Fits W digit := hf.constant.of_le (by have := l.stage.isLt; unfold digit; omega)
  have hdf' : Fits W (l.stage.val * 2) := hdf.of_le (by unfold digit; omega)
  have hread : Fits W read := hf.tableEnd.of_le (by unfold read; omega)
  have hwrite : Fits W write := hf.outputEnd.of_le (by unfold write; omega)
  have hnext : Fits W (n + 1) := hf.outputEnd.of_le (by omega)
  have heq : base * 42 + digit = index := by simp [base, q, digit, index, tableIndex, Nat.mul_comm l.stage.val 2]
  have hb : (i / l.w) % 2 = p.toNat := (parity_toNat _).symm
  let y := x.set key (i / l.w) |>.set key p.toNat |>.set key (p.toNat * 16 ^ B) |>.set key q
    |>.set key (q * B) |>.set offset off |>.set key base |>.set key (base * 42)
    |>.set offset (l.stage.val * 2) |>.set offset digit |>.set key index |>.set addr read
    |>.set result bit |>.set addr write |>.write write bit |>.set cursor (n + 1)
  have he : ExecWithin W finish x y 16 := by
    unfold finish
    ram_eval [y, hc, hi, hs, hv, h.width, h.radix, h.block, h.size, h.pass, h.pair, h.unit,
      h.tbl, h.dst, B, p, q, off, base, digit, index, read, write, bit, heq, hb,
      hpow, hpf, hpm, hqf, hm, hof, hbase, hbf, hdf, hdf', hif, hread, hwrite, hnext]
  refine ⟨y, he, ?_, by simp [y], Data.write_mem_self .., ?_⟩
  · apply registers_congr h
    intro a ha hb
    have hn (d : Fin 33) (hd : d.val = 0 ∨ 13 ≤ d.val) : a ≠ d := fun hh => by
      have := congrArg Fin.val hh
      omega
    simp only [y, Data.set_regs_of_ne (hn cursor (by decide)), Data.set_regs_of_ne (hn addr (by decide)),
      Data.set_regs_of_ne (hn result (by decide)), Data.set_regs_of_ne (hn offset (by decide)),
      Data.set_regs_of_ne (hn key (by decide)), Data.write_regs]
  · intro a ha
    exact Data.write_mem_of_ne ha _

def Table (t base : ℕ) (p : Portfolio t) (mem : ℕ → ℕ) : Prop :=
  ∀ i < tableEnd t, mem (base + i) = word p i

private def cell (l : Layout) (n : Fin l.cells) : Fin l.m × Fin l.m × Fin 2 :=
  have hm : 0 < l.m := by
    by_contra! h
    have hzero : l.m = 0 := by omega
    have he := n.isLt
    simp [Layout.cells, hzero] at he
  have hr : n.val / l.m < 2 * l.m := (Nat.div_lt_iff_lt_mul hm).mpr n.isLt
  (⟨n.val / l.m / 2, by omega⟩, ⟨n.val % l.m, Nat.mod_lt _ hm⟩,
    ⟨n.val / l.m % 2, Nat.mod_lt _ (by decide)⟩)

private def planeValue (l : Layout) (p : Portfolio l.t) (ht : 0 < l.t) (u : ℕ)
    (q : Input l.m) (n : Fin l.cells) : ℕ :=
  let (i, j, s) := cell l n
  ((symbols l.w l.stage.val (codes p ht u q) i j).val.testBit s.val).toNat

private theorem step_exec {W : ℕ} (l : Layout) (p : Portfolio l.t) (ht : 0 < l.t)
    (u : ℕ) (hw : l.w = width l.t u) (q : Input l.m) (x : Data 33) (n : Fin l.cells)
    (hx : Registers l x) (hf : Bounds W l) (hc : x.regs cursor = n.val)
    (hinput : Padded l.t l.source q x.mem) (htable : Table l.t l.table p x.mem) :
    ∃ y, ExecWithin W step x y (9 * blockRows l.t + 35) ∧ Registers l y ∧
      y.regs cursor = n.val + 1 ∧ y.mem (l.target + n.val) = planeValue l p ht u q n ∧
      ∀ a, a ≠ l.target + n.val → y.mem a = x.mem a := by
  let i := (cell l n).1
  let j := (cell l n).2.1
  let s := (cell l n).2.2
  let B := blockRows l.t
  have hB : 0 < B := by unfold B blockRows; positivity
  let start := l.source + (i.val / B * B) * l.m + j.val
  obtain ⟨a, ha, ham, har, hac, hai, has, hap, hag, hah, hav⟩ :=
    prepare_exec l x hx hc n.isLt hf
  have hpack : Fits W (start + B * l.m) := hf.inputEnd.of_le (by
    have hrow : i.val / B * B ≤ i.val := Nat.div_mul_le_self _ _
    have hm : (i.val / B * B + 1 + B) * l.m ≤ (l.m + B) * l.m :=
      Nat.mul_le_mul_right _ (by have := i.isLt; omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hm
    have := j.isLt
    unfold start B at *
    omega)
  obtain ⟨b, hb, ⟨hbout, _, hbm, _⟩, hframe⟩ :=
    ExecWithin.rename_post packBank_injective
      (PackRAM.exec (a.comap packBank) hap hag hah hav (by decide)
        hpack hf.block hf.key (fun z hz => by
          change a.mem (start + z * l.m) < 16
          rw [ham, padded_digit hinput i j z hz]
          exact RowFlagsRAM.encodeOrbit_lt _))
  have hkeep (r : Fin 33) (hr : r.val < 22) : b.regs r = a.regs r :=
    hframe _ (fun k hk => by have h := congrArg Fin.val hk; change 22 + k.val = r.val at h; omega)
  let req := blockInput (B := B) q (i.val / B) j
  have hbkey : b.regs pOutput = requestKey req := by
    change b.regs pOutput = PackRAM.pack (fun z => a.mem (start + z * l.m)) 16 B at hbout
    rw [ham] at hbout
    exact hbout.trans (padded_pack hinput i j)
  have hm : b.mem = x.mem := hbm.trans ham
  have hir : i.val < l.cells := by
    have hh : i.val ≤ n.val := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    exact hh.trans_lt n.isLt
  obtain ⟨y, hy, hyr, hyc, hybit, hyframe⟩ := finish_exec l b
    (registers_congr har (fun r _ hr => hkeep r (by omega))) hf n.isLt
    ((hkeep _ (by decide)).trans hac) ((hkeep _ (by decide)).trans hai) hir
    ((hkeep _ (by decide)).trans has) s.isLt hbkey (requestKey_lt req) hB
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by omega), hyr, hyc, ?_, ?_⟩
  · change y.mem (l.target + n.val) = ((symbols l.w l.stage.val (codes p ht u q) i j).val.testBit
      s.val).toNat
    change y.mem (l.target + n.val) = b.mem (l.table +
      tableIndex B (parity (i.val / l.w)) (requestKey req) (i.val % B) l.stage.val s.val) at hybit
    rw [hybit, hm, htable _ (tableIndex_lt l _ (requestKey_lt req) (Nat.mod_lt _ hB) s.isLt)]
    rw [word_at p (parity (i.val / l.w)) req ⟨i.val % B, Nat.mod_lt _ hB⟩ l.stage s]
    simp [symbols, codes, req, hw]
    rfl
  · intro a h
    exact (hyframe a h).trans (congrFun hm a)

theorem exec {W : ℕ} (l : Layout) (p : Portfolio l.t) (ht : 0 < l.t)
    (u : ℕ) (hw : l.w = width l.t u) (q : Input l.m) (x : Data 33)
    (hx : Registers l x) (hf : Bounds W l) (hc : x.regs cursor = 0)
    (hs : l.source + (l.m + blockRows l.t) * l.m ≤ l.target)
    (htab : l.table + tableEnd l.t ≤ l.target)
    (hinput : Padded l.t l.source q x.mem) (htable : Table l.t l.table p x.mem) :
    ∃ y, ExecWithin W code x y ((9 * blockRows l.t + 37) * l.cells + 2) ∧
      (∀ i j : Fin l.m, ∀ s : Fin 2,
        y.mem (l.target + (2 * i.val + s.val) * l.m + j.val) =
          ((symbols l.w l.stage.val (codes p ht u q) i j).val.testBit s.val).toNat) ∧
      ∀ a, a < l.target ∨ l.target + l.cells ≤ a → y.mem a = x.mem a := by
  let P (n : ℕ) (y : Data 33) : Prop :=
    Registers l y ∧
      (∀ i : Fin l.cells, i.val < n → y.mem (l.target + i.val) = planeValue l p ht u q i) ∧
      (∀ a, a < l.target ∨ l.target + n ≤ a → y.mem a = x.mem a)
  have hstep (z : Data 33) (hz : P (z.regs cursor) z) (hn : z.regs cursor < l.cells) :
      ∃ y, ExecWithin W step z y (9 * blockRows l.t + 35) ∧
        P (z.regs cursor + 1) y ∧ y.regs cursor = z.regs cursor + 1 := by
    have hzinput : Padded l.t l.source q z.mem := by
      intro i hi j
      have hrow := Nat.mul_le_mul_right l.m (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at hrow
      have ha : l.source + i * l.m + j.val < l.target := by have := j.isLt; omega
      rw [hz.2.2 _ (.inl ha)]
      exact hinput i hi j
    have hztable : Table l.t l.table p z.mem := by
      intro i hi
      rw [hz.2.2 _ (.inl (by omega))]
      exact htable i hi
    obtain ⟨y, hy, hyr, hyc, hyval, hyframe⟩ := step_exec l p ht u hw q z
      ⟨z.regs cursor, hn⟩ hz.1 hf rfl hzinput hztable
    change ∀ a, a ≠ l.target + z.regs cursor → y.mem a = z.mem a at hyframe
    refine ⟨y, hy, ⟨hyr, ?_, ?_⟩, hyc⟩
    · intro i hi
      by_cases h : i.val = z.regs cursor
      · have he : i = (⟨z.regs cursor, hn⟩ : Fin l.cells) := Fin.ext h
        subst i
        exact hyval
      · rw [hyframe _ (by omega)]
        exact hz.2.1 i (by omega)
    · intro a ha
      rw [hyframe _ (by omega), hz.2.2 _ (by omega)]
  have hi : P (x.regs cursor) x := ⟨hx, fun _ _ => by omega, fun _ _ => rfl⟩
  obtain ⟨y, hy, ⟨_, hyv, hym⟩, _⟩ := ExecWithin.loop_count (x := x) P
    (fun _ hz => hz.1.count) hstep (by omega) hi
  refine ⟨y, ?_, ?_, hym⟩
  · simpa only [code, hc, Nat.sub_zero, Nat.mul_comm] using hy
  · intro i j s
    let n := (2 * i.val + s.val) * l.m + j.val
    have hi : 2 * i.val + s.val < 2 * l.m := by have := i.isLt; have := s.isLt; omega
    have hn : n < l.cells := by
      have hmul := Nat.mul_le_mul_right l.m (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at hmul
      unfold n Layout.cells
      have := j.isLt
      omega
    have hm : 0 < l.m := Nat.zero_lt_of_lt j.isLt
    have hdiv : n / l.m = 2 * i.val + s.val := by
      unfold n
      rw [Nat.mul_comm _ l.m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : n % l.m = j.val := by
      unfold n
      rw [Nat.mul_comm _ l.m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have he : cell l ⟨n, hn⟩ = (i, j, s) := by
      apply Prod.ext (Fin.ext _) (Prod.ext (Fin.ext hmod) (Fin.ext _))
      · change n / l.m / 2 = i.val
        rw [hdiv]
        have := s.isLt
        omega
      · change n / l.m % 2 = s.val
        rw [hdiv]
        have := s.isLt
        omega
    have hout := hyv ⟨n, hn⟩ hn
    change y.mem (l.target + n) = _ at hout
    rw [planeValue, he] at hout
    simpa only [n, Nat.add_assoc] using hout

end Rubik.Flat.JointRouting.LookupRAM
