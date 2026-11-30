module

public import Rubik.Slotnet61OddPaddingRAM
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Generate the source addresses used by odd-cube padding. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.OddPaddingDescriptors

open Cslib.WordRAM OddPaddingRAM

abbrev index : Fin 12 := 0
abbrev limit : Fin 12 := 1
abbrev dest : Fin 12 := 2
abbrev depths : Fin 12 := 3
abbrev width : Fin 12 := 4
abbrev defaults : Fin 12 := 5
abbrev one : Fin 12 := 6
abbrev stride : Fin 12 := 7
abbrev cell : Fin 12 := 8
abbrev row : Fin 12 := 9
abbrev col : Fin 12 := 10
abbrev value : Fin 12 := 11

def coordinates : Code .standard 12 := ram[
  cell ← index / stride;
  row ← cell / width;
  col ← cell % width;
  value ← index % stride ]

def ordinary : Code .standard 12 := ram[
  cell ← row * depths;
  cell ← cell + col;
  cell ← cell * stride;
  value ← cell + value ]

def defaultAddress : Code .standard 12 := ram[value ← defaults + value]

def selectAddress : Code .standard 12 :=
  .branch (.lt row depths) (.branch (.lt col depths) ordinary defaultAddress) defaultAddress

def save : Code .standard 12 := ram[
  *dest ← value;
  dest ← dest + one;
  index ← index + one ]

def step : Code .standard 12 :=
  .seq coordinates (.seq selectAddress save)

def code : Code .standard 12 := .loop (.lt index limit) step

structure Registers (x : Data 12) (m pad : ℕ) : Prop where
  len : x.regs limit = count m
  active : x.regs depths = m
  side : x.regs width = OddPaddingRAM.side m
  padBase : x.regs defaults = pad
  single : x.regs one = 1
  packetSize : x.regs stride = 24

private theorem readAddress_lt {m pad j : ℕ} (hraw : 24 * (m * m) ≤ pad) :
    readAddress m pad j < pad + 24 := by
  have hk := Nat.mod_lt j (by decide : 0 < 24)
  unfold readAddress
  dsimp only
  split
  · rename_i h
    have hp := (Nat.mul_le_mul_right m (Nat.succ_le_of_lt h.1))
    rw [Nat.succ_mul] at hp
    omega
  · omega

private theorem selectAddress_exec {w m pad j : ℕ} (x : Data 12)
    (hr : Registers x m pad) (ha : x.regs row = j / 24 / OddPaddingRAM.side m)
    (hb : x.regs col = j / 24 % OddPaddingRAM.side m) (hc : x.regs value = j % 24)
    (hraw : 24 * (m * m) ≤ pad) (hfit : Fits w (pad + 24)) :
    ∃ y, ExecWithin w selectAddress x y 8 ∧ y.regs value = readAddress m pad j ∧
      y.mem = x.mem ∧ ∀ k, k ≠ cell → k ≠ value → y.regs k = x.regs k := by
  let r := j / 24 / OddPaddingRAM.side m
  let c := j / 24 % OddPaddingRAM.side m
  let s := j % 24
  have hdefault : Fits w (pad + s) := hfit.of_le (by
    have hm := Nat.mod_lt j (by decide : 0 < 24)
    dsimp [s]
    omega)
  let z := x.set value (pad + s)
  have hz : ExecWithin w defaultAddress x z 1 := by
    unfold defaultAddress
    ram_eval [z, s, hr.padBase, hc, hdefault]
  by_cases hrow : r < m
  · have hguard : (Cond.lt row depths).Holds x := by simpa [Cond.Holds, ha, hr.active, r] using hrow
    by_cases hcol : c < m
    · have hguard' : (Cond.lt col depths).Holds x := by simpa [Cond.Holds, hb, hr.active, c] using hcol
      let q := 24 * (r * m + c) + s
      have hread : readAddress m pad j = q := by simp [readAddress, q, r, c, s, hrow, hcol]
      have hq := hfit.of_le ((hread ▸ readAddress_lt (j := j) hraw).le)
      have hmul : (r * m + c) * 24 + s = q := by dsimp [q]; ring
      have hq1 : Fits w (r * m) := hq.of_le (by dsimp [q]; omega)
      have hq2 : Fits w (r * m + c) := hq.of_le (by dsimp [q]; omega)
      have hq3 : Fits w ((r * m + c) * 24) := hq.of_le (by dsimp [q]; omega)
      let y := (x.set cell (r * m)).set cell (r * m + c) |>.set cell ((r * m + c) * 24) |>.set value q
      have hy : ExecWithin w ordinary x y 4 := by
        unfold ordinary
        ram_eval [y, r, c, s, ha, hb, hc, hr.active, hr.packetSize, hmul, hq, hq1, hq2, hq3]
      exact ⟨y, (ExecWithin.branch_pos hguard (ExecWithin.branch_pos hguard' hy)).mono (by decide),
        by simp [y, hread], rfl, fun k hk hv => by simp [y, Data.set_regs_of_ne, hk, hv]⟩
    · have hguard' : ¬(Cond.lt col depths).Holds x := by simpa [Cond.Holds, hb, hr.active, c] using hcol
      exact ⟨z, (ExecWithin.branch_pos hguard (ExecWithin.branch_neg hguard' hz)).mono (by decide),
        by simp [z, readAddress, c, s, hcol], rfl, fun k _ hv => Data.set_regs_of_ne hv _⟩
  · have hguard : ¬(Cond.lt row depths).Holds x := by simpa [Cond.Holds, ha, hr.active, r] using hrow
    exact ⟨z, (ExecWithin.branch_neg hguard hz).mono (by decide),
      by simp [z, readAddress, r, s, hrow], rfl, fun k _ hv => Data.set_regs_of_ne hv _⟩

private theorem exec_step {w m pad j out : ℕ} (x : Data 12)
    (hr : Registers x m pad) (hj : x.regs index = j) (hd : x.regs dest = out)
    (hraw : 24 * (m * m) ≤ pad) (hpad : Fits w (pad + 24))
    (hn : Fits w (j + 1)) (ho : Fits w (out + 1)) :
    ∃ y, ExecWithin w step x y 15 ∧ Registers y m pad ∧ y.regs index = j + 1 ∧
      y.regs dest = out + 1 ∧ y.mem = Function.update x.mem out (readAddress m pad j) := by
  let n := OddPaddingRAM.side m
  let a := j / 24
  let r := a / n
  let c := a % n
  let s := j % 24
  have ha : Fits w a := hn.of_le ((Nat.div_le_self ..).trans (Nat.le_succ _))
  have hrow : Fits w r := ha.of_le (Nat.div_le_self ..)
  have hcol : Fits w c := ha.of_le (Nat.mod_le ..)
  have hs : Fits w s := hn.of_le ((Nat.mod_le ..).trans (Nat.le_succ _))
  let t := (x.set cell a).set row r |>.set col c |>.set value s
  have hcoords : ExecWithin w coordinates x t 4 := by
    unfold coordinates
    ram_eval [t, n, a, r, c, s, hj, hr.packetSize, hr.side, ha, hrow, hcol, hs]
  have ht : Registers t m pad := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hr
    constructor <;> simp +decide [t, h₁, h₂, h₃, h₄, h₅, h₆]
  obtain ⟨u, hselect, huv, hum, hkeep⟩ := selectAddress_exec (j := j) t ht
    (by simp +decide [t, r, n, a]) (by simp +decide [t, c, n, a]) (by simp [t, s]) hraw hpad
  have hregister (k : Fin 12) (hk : k.val < 8) : u.regs k = x.regs k := by
    have hne (i : Fin 12) (hi : 8 ≤ i.val) : k ≠ i := fun h => by
      have hv := congrArg Fin.val h
      omega
    rw [hkeep k (hne cell (by decide)) (hne value (by decide))]
    simp only [t, Data.set_regs_of_ne (hne cell (by decide)),
      Data.set_regs_of_ne (hne row (by decide)), Data.set_regs_of_ne (hne col (by decide)),
      Data.set_regs_of_ne (hne value (by decide))]
  have hdest := (hregister dest (by decide)).trans hd
  have hindex := (hregister index (by decide)).trans hj
  have hone := (hregister one (by decide)).trans hr.single
  let y := (u.write out (readAddress m pad j)).set dest (out + 1) |>.set index (j + 1)
  have hsave : ExecWithin w save u y 3 := by
    unfold save
    ram_eval [y, hdest, huv, hindex, hone, hn, ho]
  have hframe (k : Fin 12) (hk : k.val < 8) (hi : k ≠ index) (hd : k ≠ dest) :
      y.regs k = x.regs k := by
    simpa only [y, Data.set_regs_of_ne hi, Data.set_regs_of_ne hd, Data.write_regs_apply] using hregister k hk
  have hy : Registers y m pad :=
    ⟨(hframe limit (by decide) (by decide) (by decide)).trans hr.len,
      (hframe depths (by decide) (by decide) (by decide)).trans hr.active,
      (hframe width (by decide) (by decide) (by decide)).trans hr.side,
      (hframe defaults (by decide) (by decide) (by decide)).trans hr.padBase,
      (hframe one (by decide) (by decide) (by decide)).trans hr.single,
      (hframe stride (by decide) (by decide) (by decide)).trans hr.packetSize⟩
  exact ⟨y, hcoords.seq (hselect.seq hsave), hy, by simp [y], by simp +decide [y],
    by change Function.update u.mem out (readAddress m pad j) = _; rw [hum]; rfl⟩

/-- Build the exact descriptor list consumed by the padding copy loop. -/
theorem exec {w m pad out : ℕ} (x : Data 12) (hr : Registers x m pad)
    (hi : x.regs index = 0) (hd : x.regs dest = out)
    (hraw : 24 * (m * m) ≤ pad) (hpad : Fits w (pad + 24))
    (hspace : Fits w (out + count m)) :
    ∃ y, ExecWithin w code x y (17 * count m + 2) ∧
      Block.HoldsList out (addresses m pad) y.mem ∧
      ∀ a, a < out ∨ out + count m ≤ a → y.mem a = x.mem a := by
  let P (j : ℕ) (y : Data 12) : Prop := Registers y m pad ∧ y.regs dest = out + j ∧
    (∀ i < j, y.mem (out + i) = readAddress m pad i) ∧
    ∀ a, a < out ∨ out + j ≤ a → y.mem a = x.mem a
  have hstep (y : Data 12) (hy : P (y.regs index) y) (hj : y.regs index < count m) :
      ∃ z, ExecWithin w step y z 15 ∧ P (y.regs index + 1) z ∧ z.regs index = y.regs index + 1 := by
    let j := y.regs index
    obtain ⟨hyReg, hyDest, hyRead, hyFrame⟩ := hy
    obtain ⟨z, hz, hzReg, hzIndex, hzDest, hzMem⟩ := exec_step y hyReg (j := j) rfl hyDest
      hraw hpad (hspace.of_le (by omega)) (hspace.of_le (by omega))
    refine ⟨z, hz, ⟨hzReg, by simpa [Nat.add_assoc] using hzDest, ?_, ?_⟩, hzIndex⟩
    · intro i hlt
      rw [hzMem]
      by_cases h : i = j
      · subst i
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega : out + i ≠ out + j)]
        exact hyRead i (by omega)
    · intro a ha
      rw [hzMem, Function.update_of_ne (by omega : a ≠ out + j)]
      exact hyFrame a (by omega)
  have hx : P (x.regs index) x := by
    rw [hi]
    exact ⟨hr, by simpa using hd, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
  obtain ⟨y, hy, ⟨_, _, hyRead, hyFrame⟩, _⟩ :=
    ExecWithin.loop_count P (fun _ h => h.1.len) hstep (by omega) hx
  refine ⟨y, by simpa [code, hi, Nat.mul_comm] using hy, ?_, hyFrame⟩
  intro i
  have hlt : i.val < count m := by simpa only [addresses_length] using i.isLt
  change y.mem (out + i.val) = (addresses m pad)[i.val]
  simpa only [addresses, List.getElem_map, List.getElem_range] using hyRead i.val hlt

end Rubik.Cube.Slotnet61.OddPaddingDescriptors
