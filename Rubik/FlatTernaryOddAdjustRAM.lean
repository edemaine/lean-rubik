module

public import Rubik.FlatTernaryOddInput
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Read the odd cross words and perform the local interior adjustment
using a fixed 1024-entry table. -/

@[expose] public section

namespace Rubik.Flat.Odd.AdjustRAM

open Cslib.WordRAM Ternary

def pairWord (f : Bool → Bool) : ℕ := (f false).toNat + 2 * (f true).toNat

def wordKey (o r c pivot p : ℕ) : ℕ := 16 * (4 * (4 * (2 * p + pivot) + c) + r) + o

def entry (k : ℕ) : ℕ :=
  let r (s : Bool) := k.testBit (4 + s.toNat)
  let c (s : Bool) := k.testBit (6 + s.toNat)
  RowFlagsRAM.encodeOrbit (adjustOrbit (RowFlagsRAM.decodeOrbit k) r
    (fun s => if k.testBit 8 then !(c (!s)) else c s) (k.testBit 9))

attribute [local instance] Fintype.decidableForallFintype

private theorem entry_decode : ∀ (o : Orbit) (r0 r1 c0 c1 cen p : Bool),
    entry (wordKey (RowFlagsRAM.encodeOrbit o) (pairWord (fun s => if s then r1 else r0))
      (pairWord (fun s => if s then c1 else c0)) cen.toNat p.toNat) =
      RowFlagsRAM.encodeOrbit (adjustOrbit o (fun s => if s then r1 else r0)
        (fun s => if cen then !(if !s then c1 else c0) else if s then c1 else c0) p) := by decide

theorem entry_adjust {m : ℕ} (q : State m) (u : ℕ) (i j : Fin m) :
    entry (wordKey (RowFlagsRAM.encodeOrbit (inner q i j)) (pairWord (crossRowFlag q i))
      (pairWord (fun s => q none (some (j, s)))) (q none none).toNat
        (Conjugated.parity (i.val / wide u)).toNat) =
      RowFlagsRAM.encodeOrbit (ternaryInput q u i j) := by
  rw [ternaryInput_orbit]
  have hr : crossRowFlag q i = fun s => if s then crossRowFlag q i true else crossRowFlag q i false := by
    funext s; cases s <;> rfl
  have hc : (fun s => q none (some (j, s))) =
      fun s => if s then q none (some (j, true)) else q none (some (j, false)) := by
    funext s; cases s <;> rfl
  conv_lhs => rw [hr, hc, entry_decode]
  congr 2 <;> funext s <;> cases s <;> rfl

abbrev index : Fin 22 := 0
abbrev cells : Fin 22 := 1
abbrev columns : Fin 22 := 2
abbrev colors : Fin 22 := 3
abbrev rowFlags : Fin 22 := 4
abbrev colFlags : Fin 22 := 5
abbrev parities : Fin 22 := 6
abbrev pivot : Fin 22 := 7
abbrev table : Fin 22 := 8
abbrev dest : Fin 22 := 9
abbrev one : Fin 22 := 10
abbrev two : Fin 22 := 11
abbrev four : Fin 22 := 12
abbrev sixteen : Fin 22 := 13
abbrev ireg : Fin 22 := 14
abbrev jreg : Fin 22 := 15
abbrev orbitWord : Fin 22 := 16
abbrev rword : Fin 22 := 17
abbrev cword : Fin 22 := 18
abbrev pword : Fin 22 := 19
abbrev addr : Fin 22 := 20
abbrev key : Fin 22 := 21

def read : Code .standard 22 := ram[
  ireg ← index / columns;
  jreg ← index % columns;
  addr ← colors + index;
  orbitWord ← *addr;
  addr ← rowFlags + ireg;
  rword ← *addr;
  addr ← colFlags + jreg;
  cword ← *addr;
  addr ← parities + ireg;
  pword ← *addr ]

def write : Code .standard 22 := ram[
  key ← two * pword;
  key ← key + pivot;
  key ← four * key;
  key ← key + cword;
  key ← four * key;
  key ← key + rword;
  key ← sixteen * key;
  key ← key + orbitWord;
  addr ← table + key;
  key ← *addr;
  addr ← dest + index;
  *addr ← key;
  index ← index + one ]

def step : Code .standard 22 := .seq read write
def code : Code .standard 22 := .loop (.lt index cells) step

structure Layout where
  raw : ℕ
  rows : ℕ
  cols : ℕ
  parity : ℕ
  table : ℕ
  output : ℕ

structure Registers (l : Layout) (m cen : ℕ) (x : Data 22) : Prop where
  cells_eq : x.regs cells = m * m
  columns_eq : x.regs columns = m
  raw_eq : x.regs colors = l.raw
  rows_eq : x.regs rowFlags = l.rows
  cols_eq : x.regs colFlags = l.cols
  parity_eq : x.regs parities = l.parity
  pivot_eq : x.regs pivot = cen
  table_eq : x.regs table = l.table
  dest_eq : x.regs dest = l.output
  one_eq : x.regs one = 1
  two_eq : x.regs two = 2
  four_eq : x.regs four = 4
  sixteen_eq : x.regs sixteen = 16

structure Space (W m : ℕ) (l : Layout) : Prop where
  raw : l.raw + m * m ≤ l.output ∨ l.output + m * m ≤ l.raw
  rawFit : Fits W (l.raw + m * m)
  rows : l.rows + m ≤ l.output ∨ l.output + m * m ≤ l.rows
  rowsFit : Fits W (l.rows + m)
  cols : l.cols + m ≤ l.output ∨ l.output + m * m ≤ l.cols
  colsFit : Fits W (l.cols + m)
  parity : l.parity + m ≤ l.output ∨ l.output + m * m ≤ l.parity
  parityFit : Fits W (l.parity + m)
  table : l.table + 1024 ≤ l.output
  fit : Fits W (l.output + m * m)


structure SpaceWith (W m : ℕ) (l : Layout) : Prop where
  raw : l.raw + m * m ≤ l.output ∨ l.output + m * m ≤ l.raw
  rawFit : Fits W (l.raw + m * m)
  rows : l.rows + m ≤ l.output ∨ l.output + m * m ≤ l.rows
  rowsFit : Fits W (l.rows + m)
  cols : l.cols + m ≤ l.output ∨ l.output + m * m ≤ l.cols
  colsFit : Fits W (l.cols + m)
  parity : l.parity + m ≤ l.output ∨ l.output + m * m ≤ l.parity
  parityFit : Fits W (l.parity + m)
  table : l.table + 1024 ≤ l.output ∨ l.output + m * m ≤ l.table
  tableFit : Fits W (l.table + 1024)
  fit : Fits W (l.output + m * m)


def addressKey (l : Layout) (m cen k : ℕ) (mem : ℕ → ℕ) : ℕ :=
  wordKey (mem (l.raw + k)) (mem (l.rows + k / m)) (mem (l.cols + k % m))
    cen (mem (l.parity + k / m))

structure ValuesWith (decode : ℕ → ℕ) (l : Layout) (m cen : ℕ) (mem : ℕ → ℕ) : Prop where
  raw : ∀ k < m * m, mem (l.raw + k) < 16
  rows : ∀ i < m, mem (l.rows + i) < 4
  cols : ∀ j < m, mem (l.cols + j) < 4
  parity : ∀ i < m, mem (l.parity + i) < 2
  pivot : cen < 2
  table : ∀ k < 1024, mem (l.table + k) = decode k

structure Values (l : Layout) (m cen : ℕ) (mem : ℕ → ℕ) : Prop where
  raw : ∀ k < m * m, mem (l.raw + k) < 16
  rows : ∀ i < m, mem (l.rows + i) < 4
  cols : ∀ j < m, mem (l.cols + j) < 4
  parity : ∀ i < m, mem (l.parity + i) < 2
  pivot : cen < 2
  table : ∀ k < 1024, mem (l.table + k) = entry k

private theorem read_exec {W m cen k : ℕ} (l : Layout) (x : Data 22)
    (hr : Registers l m cen x) (hk : x.regs index = k)
    (_hm : 0 < m) (hi : k / m < m) (hj : k % m < m) (hkl : k < m * m)
    (hs : SpaceWith W m l) :
    ∃ y, ExecWithin W read x y 10 ∧ y.mem = x.mem ∧
      y.regs index = k ∧ Registers l m cen y ∧
      y.regs orbitWord = x.mem (l.raw + k) ∧ y.regs rword = x.mem (l.rows + k / m) ∧
      y.regs cword = x.mem (l.cols + k % m) ∧ y.regs pword = x.mem (l.parity + k / m) := by
  let i := k / m
  let j := k % m
  let a := ((x.set ireg i).set jreg j).set addr (l.raw + k)
  let b := ((a.set orbitWord (x.mem (l.raw + k))).set addr (l.rows + i)).set rword (x.mem (l.rows + i))
  let c := ((b.set addr (l.cols + j)).set cword (x.mem (l.cols + j))).set addr (l.parity + i)
  let y := c.set pword (x.mem (l.parity + i))
  have hraw := hs.rawFit.of_le (show l.raw + k ≤ l.raw + m * m by omega)
  have hrows := hs.rowsFit.of_le (show l.rows + i ≤ l.rows + m by change i < m at hi; omega)
  have hcols := hs.colsFit.of_le (show l.cols + j ≤ l.cols + m by change j < m at hj; omega)
  have hpar := hs.parityFit.of_le (show l.parity + i ≤ l.parity + m by change i < m at hi; omega)
  have hiFit := hrows.of_le (show i ≤ l.rows + i from Nat.le_add_left ..)
  have hjFit := hcols.of_le (show j ≤ l.cols + j from Nat.le_add_left ..)
  have hcode : ExecWithin W read x y 10 := by
    dsimp only [i, j] at hrows hcols hpar hiFit hjFit
    unfold read
    ram_eval [a, b, c, y, i, j, hk, hr.columns_eq, hr.raw_eq, hr.rows_eq, hr.cols_eq, hr.parity_eq,
      hraw, hrows, hcols, hpar, hiFit, hjFit]
  have hyReg (r : Fin 22) (hh : r.val < 14) : y.regs r = x.regs r := by
    have ne (k : Fin 22) (hk : 14 ≤ k.val) : r ≠ k := fun he => by
      have hv := congrArg Fin.val he
      omega
    simp [y, a, b, c, Data.set_regs_of_ne, ne _ (by decide : 14 ≤ ireg.val),
      ne _ (by decide : 14 ≤ jreg.val), ne _ (by decide : 14 ≤ addr.val),
      ne _ (by decide : 14 ≤ orbitWord.val), ne _ (by decide : 14 ≤ rword.val),
      ne _ (by decide : 14 ≤ cword.val), ne _ (by decide : 14 ≤ pword.val)]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩ := hr
  have hreg : Registers l m cen y := by constructor <;> rw [hyReg _ (by decide)] <;> assumption
  exact ⟨y, hcode, rfl, (hyReg _ (by decide)).trans hk, hreg,
    by simp +decide [y, a, b, c, i, j, Data.set_regs_of_ne],
    by simp +decide [y, a, b, c, i, j, Data.set_regs_of_ne],
    by simp +decide [y, a, b, c, i, j, Data.set_regs_of_ne], Data.set_regs_self ..⟩

private theorem write_exec {W m cen k o r c p : ℕ} (l : Layout) (x : Data 22)
    (hr : Registers l m cen x) (hk : x.regs index = k)
    (ho : x.regs orbitWord = o) (hrows : x.regs rword = r) (hcols : x.regs cword = c)
    (hpar : x.regs pword = p) (hraw : o < 16) (hrw : r < 4) (hcw : c < 4) (hpw : p < 2)
    (hcen : cen < 2) (hi : k < m * m) (hs : SpaceWith W m l) :
    ∃ y, ExecWithin W write x y 13 ∧ Registers l m cen y ∧ y.regs index = k + 1 ∧
      y.mem = Function.update x.mem (l.output + k) (x.mem (l.table + wordKey o r c cen p)) := by
  let s₀ := 2 * p
  let s₁ := s₀ + cen
  let s₂ := 4 * s₁
  let s₃ := s₂ + c
  let s₄ := 4 * s₃
  let s₅ := s₄ + r
  let s₆ := 16 * s₅
  let s₇ := s₆ + o
  let s₈ := l.table + s₇
  let s₉ := l.output + k
  let a := ((((x.set key s₀).set key s₁).set key s₂).set key s₃).set key s₄
  let b := (((a.set key s₅).set key s₆).set key s₇).set addr s₈
  let d := (b.set key (x.mem s₈)).set addr s₉
  let y := (d.write s₉ (x.mem s₈)).set index (k + 1)
  have hs₇ : s₇ < 1024 := by dsimp only [s₀,s₁,s₂,s₃,s₄,s₅,s₆,s₇]; omega
  have hlimit : Fits W 1024 := hs.tableFit.of_le (by omega)
  have h₀ : Fits W s₀ := hlimit.of_le (by dsimp only [s₀]; omega)
  have h₁ : Fits W s₁ := hlimit.of_le (by dsimp only [s₀,s₁]; omega)
  have h₂ : Fits W s₂ := hlimit.of_le (by dsimp only [s₀,s₁,s₂]; omega)
  have h₃ : Fits W s₃ := hlimit.of_le (by dsimp only [s₀,s₁,s₂,s₃]; omega)
  have h₄ : Fits W s₄ := hlimit.of_le (by dsimp only [s₀,s₁,s₂,s₃,s₄]; omega)
  have h₅ : Fits W s₅ := hlimit.of_le (by dsimp only [s₀,s₁,s₂,s₃,s₄,s₅]; omega)
  have h₆ : Fits W s₆ := hlimit.of_le (by dsimp only [s₀,s₁,s₂,s₃,s₄,s₅,s₆]; omega)
  have h₇ : Fits W s₇ := hlimit.of_le hs₇.le
  have h₈ : Fits W s₈ := hs.tableFit.of_le (by unfold s₈; omega)
  have h₉ : Fits W s₉ := hs.fit.of_le (by unfold s₉; omega)
  have hidx : Fits W (k + 1) := hs.fit.of_le (by omega)
  have hy : ExecWithin W write x y 13 := by
    dsimp only [s₀,s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈,s₉] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    unfold write
    ram_eval [a,b,d,y,s₀,s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈,s₉,hk,ho,hrows,hcols,hpar,
      hr.pivot_eq,hr.table_eq,hr.dest_eq,hr.one_eq,hr.two_eq,hr.four_eq,hr.sixteen_eq,
      h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hidx]
  have hyReg (i : Fin 22) (hh : 0 < i.val ∧ i.val < 14) : y.regs i = x.regs i := by
    have hne (k : Fin 22) (hk : k.val = 0 ∨ 14 ≤ k.val) : i ≠ k := fun he => by
      have hv := congrArg Fin.val he
      rcases hk with hk | hk <;> omega
    simp [y, d, b, a, Data.set_regs_of_ne,
      hne key (.inr (by decide)), hne addr (.inr (by decide)), hne index (.inl rfl)]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩ := hr
  exact ⟨y, hy, by constructor <;> rw [hyReg _ (by decide)] <;> assumption, Data.set_regs_self .., rfl⟩

theorem execWith {W m cen : ℕ} {decode : ℕ → ℕ} (l : Layout) (x : Data 22) (hr : Registers l m cen x)
    (hm : 0 < m) (hi : x.regs index = 0) (hs : SpaceWith W m l) (hv : ValuesWith decode l m cen x.mem) :
    ∃ y, ExecWithin W code x y (25 * m ^ 2 + 2) ∧
      (∀ k < m * m, y.mem (l.output + k) = decode (addressKey l m cen k x.mem)) ∧
      ∀ a, a < l.output ∨ l.output + m * m ≤ a → y.mem a = x.mem a := by
  let P (k : ℕ) (z : Data 22) :=
    Registers l m cen z ∧
    (∀ i < k, z.mem (l.output + i) = decode (addressKey l m cen i x.mem)) ∧
    ∀ a, a < l.output ∨ l.output + k ≤ a → z.mem a = x.mem a
  have hstep (z : Data 22) (hz : P (z.regs index) z) (hk : z.regs index < m * m) :
      ∃ y, ExecWithin W step z y 23 ∧ P (z.regs index + 1) y ∧ y.regs index = z.regs index + 1 := by
    let k := z.regs index
    let i := k / m
    let j := k % m
    have hi' : i < m := (Nat.div_lt_iff_lt_mul hm).mpr hk
    have hj : j < m := Nat.mod_lt _ hm
    have hok : k < m * m := hk
    obtain ⟨a, ha, haMem, haK, haReg, ho, hrows, hcols, hpar⟩ :=
      read_exec l z hz.1 rfl hm hi' hj hk hs
    have haRead (p : ℕ) (hp : p < l.output ∨ l.output + m * m ≤ p) : a.mem p = x.mem p :=
      (congrFun haMem p).trans (hz.2.2 p (hp.imp_right (fun h => by omega)))
    have he₀ : a.mem (l.raw + k) = x.mem (l.raw + k) := haRead _ (hs.raw.imp
      (fun h => (Nat.add_lt_add_left (show k < _ from hok) _).trans_le h)
      (fun h => h.trans (Nat.le_add_right ..)))
    have he₁ : a.mem (l.rows + i) = x.mem (l.rows + i) := haRead _ (hs.rows.imp
      (fun h => (Nat.add_lt_add_left (show i < _ from hi') _).trans_le h)
      (fun h => h.trans (Nat.le_add_right ..)))
    have he₂ : a.mem (l.cols + j) = x.mem (l.cols + j) := haRead _ (hs.cols.imp
      (fun h => (Nat.add_lt_add_left (show j < _ from hj) _).trans_le h)
      (fun h => h.trans (Nat.le_add_right ..)))
    have he₃ : a.mem (l.parity + i) = x.mem (l.parity + i) := haRead _ (hs.parity.imp
      (fun h => (Nat.add_lt_add_left (show i < _ from hi') _).trans_le h)
      (fun h => h.trans (Nat.le_add_right ..)))
    obtain ⟨y, hy, hyReg, hyIndex, hyMem⟩ := write_exec l a haReg haK
      (ho.trans ((congrFun haMem _).symm.trans he₀))
      (hrows.trans ((congrFun haMem _).symm.trans he₁))
      (hcols.trans ((congrFun haMem _).symm.trans he₂))
      (hpar.trans ((congrFun haMem _).symm.trans he₃))
      (hv.raw k hk) (hv.rows i hi') (hv.cols j hj) (hv.parity i hi') hv.pivot hk hs
    have hframe (p : ℕ) (hp : p ≠ l.output + k) : y.mem p = z.mem p := by
      rw [hyMem, Function.update_of_ne hp, haMem]
    have hkey : addressKey l m cen k x.mem < 1024 := by
      have ho := hv.raw k hk
      have hr := hv.rows i hi'
      have hc := hv.cols j hj
      have hp := hv.parity i hi'
      have hh := hv.pivot
      change wordKey (x.mem (l.raw + k)) (x.mem (l.rows + i)) (x.mem (l.cols + j)) cen
        (x.mem (l.parity + i)) < 1024
      unfold wordKey
      omega
    refine ⟨y, ha.seq hy, ⟨hyReg, ?_, ?_⟩, hyIndex⟩
    · intro t ht
      by_cases he : t = k
      · subst t
        rw [hyMem, Function.update_self]
        exact (haRead (l.table + addressKey l m cen k x.mem)
          (hs.table.imp (fun h => by omega) (fun h => h.trans (Nat.le_add_right ..)))).trans (hv.table _ hkey)
      · exact (hframe _ (by omega)).trans (hz.2.1 t (by omega))
    · intro p hp
      rcases hp with hp | hp
      · exact (hframe _ (by omega)).trans (hz.2.2 p (.inl hp))
      · exact (hframe _ (by omega)).trans (hz.2.2 p (.inr (by omega)))
  have hP : P (x.regs index) x := ⟨hr, by simp [hi], fun _ _ => rfl⟩
  obtain ⟨y, hy, hyP, _⟩ := ExecWithin.loop_count P (fun _ hz => hz.1.cells_eq) hstep
    (by rw [hi]; exact Nat.zero_le _) hP
  exact ⟨y, by simpa [code, hi, pow_two, Nat.mul_comm] using hy, hyP.2⟩


theorem exec {W m cen : ℕ} (l : Layout) (x : Data 22) (hr : Registers l m cen x)
    (hm : 0 < m) (hi : x.regs index = 0) (hs : Space W m l) (hv : Values l m cen x.mem) :
    ∃ y, ExecWithin W code x y (25 * m ^ 2 + 2) ∧
      (∀ k < m * m, y.mem (l.output + k) = entry (addressKey l m cen k x.mem)) ∧
      ∀ a, a < l.output ∨ l.output + m * m ≤ a → y.mem a = x.mem a :=
  execWith l x hr hm hi
    ⟨hs.raw, hs.rawFit, hs.rows, hs.rowsFit, hs.cols, hs.colsFit, hs.parity, hs.parityFit,
      .inl hs.table, hs.fit.of_le (hs.table.trans (Nat.le_add_right ..)), hs.fit⟩
    ⟨hv.raw, hv.rows, hv.cols, hv.parity, hv.pivot, hv.table⟩

structure Input {m : ℕ} (W u : ℕ) (l : Layout) (q : State m) (x : Data 22) : Prop where
  registers : Registers l m (q none none).toNat x
  zero : x.regs index = 0
  space : Space W m l
  raw : ∀ i j : Fin m, x.mem (l.raw + i.val * m + j.val) =
    RowFlagsRAM.encodeOrbit (inner q i j)
  rows : ∀ i : Fin m, x.mem (l.rows + i.val) = pairWord (crossRowFlag q i)
  columns : ∀ j : Fin m, x.mem (l.cols + j.val) = pairWord (fun s => q none (some (j, s)))
  parity : ∀ i : Fin m, x.mem (l.parity + i.val) = (Conjugated.parity (i.val / wide u)).toNat
  table : ∀ k < 1024, x.mem (l.table + k) = entry k

private theorem pairWord_lt (f : Bool → Bool) : pairWord f < 4 := by
  unfold pairWord
  cases f false <;> cases f true <;> decide

theorem exec_adjust {W m u : ℕ} (l : Layout) (q : State m) (x : Data 22)
    (h : Input W u l q x) (hm : 0 < m) :
    ∃ y, ExecWithin W code x y (25 * m ^ 2 + 2) ∧
      (∀ i j : Fin m, y.mem (l.output + i.val * m + j.val) =
        RowFlagsRAM.encodeOrbit (ternaryInput q u i j)) ∧
      ∀ a, a < l.output ∨ l.output + m * m ≤ a → y.mem a = x.mem a := by
  have hv : Values l m (q none none).toNat x.mem :=
    ⟨by
      intro k hk
      let i : Fin m := ⟨k / m, (Nat.div_lt_iff_lt_mul hm).mpr hk⟩
      let j : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
      have he : i.val * m + j.val = k := by
        have hs := Nat.div_add_mod k m
        rw [Nat.mul_comm m] at hs
        exact hs
      have hh := h.raw i j
      rw [Nat.add_assoc, he] at hh
      rw [hh]
      exact RowFlagsRAM.encodeOrbit_lt _,
      fun i hi => by rw [h.rows ⟨i, hi⟩]; exact pairWord_lt _,
      fun j hj => by rw [h.columns ⟨j, hj⟩]; exact pairWord_lt _,
      fun i hi => by rw [h.parity ⟨i, hi⟩]; cases Conjugated.parity (i / wide u) <;> decide,
      by cases q none none <;> decide, h.table⟩
  obtain ⟨y, hy, hyValue, hyMem⟩ := exec l x h.registers hm h.zero h.space hv
  refine ⟨y, hy, ?_, hyMem⟩
  intro i j
  let k := i.val * m + j.val
  have hk : k < m * m := by
    have hle := Nat.mul_le_mul_right m (show i.val + 1 ≤ m from i.isLt)
    rw [Nat.add_mul, Nat.one_mul] at hle
    have hj := j.isLt
    unfold k
    omega
  have hki : k / m = i.val := by
    unfold k
    rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hkj : k % m = j.val := by
    unfold k
    rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [Nat.add_assoc, hyValue k hk, addressKey, hki, hkj]
  rw [show x.mem (l.raw + k) = _ from (Nat.add_assoc ..) ▸ h.raw i j, h.rows i, h.columns j, h.parity i]
  exact entry_adjust q u i j

end Rubik.Flat.Odd.AdjustRAM
