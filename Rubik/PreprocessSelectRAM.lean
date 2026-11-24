module

public import Rubik.PreprocessLookupRAM
public import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Select a common outer-word candidate and recover its local corrections. -/

@[expose] public section

namespace Rubik.Cube.PreprocessSelectRAM

open Cslib.WordRAM

def bank (r : Fin 10) : Fin 18 := Fin.castLE (by decide) r

private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev candidate : Fin 18 := 10
abbrev candidates : Fin 18 := 11
abbrev depthCount : Fin 18 := 12
abbrev tableSize : Fin 18 := 13
abbrev keys : Fin 18 := 14
abbrev table : Fin 18 := 15
abbrev dest : Fin 18 := 16
abbrev winner : Fin 18 := 17

abbrev c := bank PreprocessLookupRAM.cursor
abbrev n := bank PreprocessLookupRAM.count
abbrev k := bank PreprocessLookupRAM.keys
abbrev t := bank PreprocessLookupRAM.table
abbrev d := bank PreprocessLookupRAM.dest
abbrev ok := bank PreprocessLookupRAM.live
abbrev one := bank PreprocessLookupRAM.one
abbrev zero := bank PreprocessLookupRAM.zero

def setup : Code .standard 18 := ram[
  c ← #0;
  n ← depthCount;
  k ← keys;
  t ← candidate * tableSize;
  t ← table + t;
  d ← dest;
  ok ← #1;
  one ← #1;
  zero ← #0 ]

def readCandidate : Code .standard 18 := .seq setup (PreprocessLookupRAM.code.rename bank)

def mark : Code .standard 18 :=
  .branch (.eq ok one) (.op (.copy winner candidate)) (.op (.copy winner winner))

def advance : Code .standard 18 := ram[candidate ← candidate + one]

def testCandidate : Code .standard 18 := .seq readCandidate (.seq mark advance)

def code : Code .standard 18 :=
  .seq (.loop (.lt candidate candidates) testCandidate)
    (.seq (.op (.copy candidate winner)) readCandidate)

structure Layout where
  count : ℕ
  depthCount : ℕ
  tableSize : ℕ
  keys : ℕ
  table : ℕ
  dest : ℕ

def Layout.localRow (l : Layout) (i : ℕ) : PreprocessLookupRAM.Layout :=
  ⟨l.depthCount, l.keys, l.table + i * l.tableSize, l.tableSize, l.dest⟩

structure Registers (l : Layout) (x : Data 18) : Prop where
  count : x.regs candidates = l.count
  depthCount : x.regs depthCount = l.depthCount
  tableSize : x.regs tableSize = l.tableSize
  keys : x.regs keys = l.keys
  table : x.regs table = l.table
  dest : x.regs dest = l.dest

def Good (l : Layout) (x : Data 18) (i : ℕ) : Prop :=
  ∀ j < l.depthCount, x.mem (l.table + i * l.tableSize + x.mem (l.keys + j)) ≠ 0

private theorem registers_frame {l : Layout} {x y : Data 18} (hx : Registers l x)
    (he : ∀ r : Fin 18, 11 ≤ r.val → r.val ≤ 16 → y.regs r = x.regs r) : Registers l y :=
  ⟨(he candidates (by decide) (by decide)).trans hx.count,
    (he depthCount (by decide) (by decide)).trans hx.depthCount,
    (he tableSize (by decide) (by decide)).trans hx.tableSize,
    (he keys (by decide) (by decide)).trans hx.keys,
    (he table (by decide) (by decide)).trans hx.table,
    (he dest (by decide) (by decide)).trans hx.dest⟩

private theorem setup_exec {W : ℕ} (l : Layout) (x : Data 18) (hx : Registers l x)
    (hpos : x.regs candidate < l.count) (hkeys : l.keys + l.depthCount ≤ l.dest)
    (hspace : l.table + l.count * l.tableSize ≤ l.dest) (hfit : Fits W (l.dest + l.depthCount))
    (hcounter : Fits W l.count) :
    ∃ u, ExecWithin W setup x u 9 ∧
      PreprocessLookupRAM.Registers (l.localRow (x.regs candidate)) (u.comap bank) ∧
      u.regs c = 0 ∧ u.regs ok = 1 ∧ u.mem = x.mem ∧
      ∀ r : Fin 18, 10 ≤ r.val → u.regs r = x.regs r := by
  let i := x.regs candidate
  let off := i * l.tableSize
  let base := l.table + off
  have hs : off ≤ l.count * l.tableSize := Nat.mul_le_mul_right _ hpos.le
  have hf : Fits W base := hfit.of_le (by dsimp [base]; omega)
  have ho : Fits W off := hfit.of_le (by dsimp [off] at *; omega)
  have hkc : Fits W l.keys := hfit.of_le (by omega)
  have hdc : Fits W l.depthCount := hfit.of_le (by omega)
  have hd : Fits W l.dest := hfit.of_le (by omega)
  have hzero : Fits W 0 := hfit.of_le (Nat.zero_le _)
  have hOne : Fits W 1 := hcounter.of_le (by omega)
  let u := x.set c 0 |>.set n l.depthCount |>.set k l.keys |>.set t off |>.set t base
    |>.set d l.dest |>.set ok 1 |>.set one 1 |>.set zero 0
  have hu : ExecWithin W setup x u 9 := by
    obtain ⟨hc, hn, hk, hkeys', ht, hd'⟩ := hx
    unfold setup
    ram_eval [u, i, off, base, hn, hk, hkeys', ht, hd', hf, ho, hkc, hdc, hd, hzero, hOne]
  refine ⟨u, hu, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl, rfl, ?_⟩
  intro r hr
  have hne (a : Fin 10) : r ≠ bank a := by
    intro he
    have hh := congrArg Fin.val he
    change r.val = a.val at hh
    omega
  simp only [u, Data.set_regs, Function.update_of_ne (hne _)]


private theorem readCandidate_exec {W : ℕ} (l : Layout) (x : Data 18) (hx : Registers l x)
    (hpos : x.regs candidate < l.count) (hkeys : l.keys + l.depthCount ≤ l.dest)
    (hspace : l.table + l.count * l.tableSize ≤ l.dest) (hfit : Fits W (l.dest + l.depthCount))
    (hcounter : Fits W l.count) (hvalid : ∀ i < l.depthCount, x.mem (l.keys + i) < l.tableSize) :
    ∃ y, ExecWithin W readCandidate x y (12 * l.depthCount + 11) ∧
      (y.regs ok = 1 ↔ Good l x (x.regs candidate)) ∧ y.regs one = 1 ∧
      (∀ j < l.depthCount, y.mem (l.dest + j) =
        x.mem (l.table + x.regs candidate * l.tableSize + x.mem (l.keys + j))) ∧
      (∀ a, a < l.dest ∨ l.dest + l.depthCount ≤ a → y.mem a = x.mem a) ∧
      ∀ r : Fin 18, 10 ≤ r.val → y.regs r = x.regs r := by
  let row := l.localRow (x.regs candidate)
  have hr : row.table + row.tableSize ≤ row.dest := by
    change l.table + x.regs candidate * l.tableSize + l.tableSize ≤ l.dest
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hpos) _).trans hspace
  obtain ⟨u, hu, hur, huc, huo, hum, huRegs⟩ := setup_exec l x hx hpos hkeys hspace hfit hcounter
  have hread : ∀ i < row.count, (u.comap bank).mem (row.keys + i) < row.tableSize := by
    change ∀ i < l.depthCount, u.mem (l.keys + i) < l.tableSize
    rw [hum]
    exact hvalid
  obtain ⟨y, hy, ⟨hreg, hp, hout, hframe⟩, hyRegs⟩ := ExecWithin.rename_post bank_injective
    (PreprocessLookupRAM.exec_with_registers row (u.comap bank) hur huc huo hkeys hr hfit hread)
  have hmem (j : ℕ) :
      PreprocessLookupRAM.packet row (u.comap bank) j =
      x.mem (l.table + x.regs candidate * l.tableSize + x.mem (l.keys + j)) := by
    change u.mem (l.table + x.regs candidate * l.tableSize + u.mem (l.keys + j)) = _
    rw [hum]
  refine ⟨y, (hu.seq hy).mono (by dsimp [row, Layout.localRow]; omega), ?_, hreg.one, ?_, ?_, ?_⟩
  · unfold Good
    change (y.regs ok = 1 ↔ ∀ j < l.depthCount,
      PreprocessLookupRAM.packet row (u.comap bank) j ≠ 0) at hp
    simpa only [hmem] using hp
  · intro j hj
    exact (hout j hj).trans (hmem j)
  · intro a ha
    exact (hframe a ha).trans (congrFun hum a)
  · intro r hr
    refine (hyRegs r ?_).trans (huRegs r hr)
    intro a he
    have hh := congrArg Fin.val he
    change a.val = r.val at hh
    omega

private theorem testCandidate_exec {W : ℕ} (l : Layout) (x : Data 18) (hx : Registers l x)
    (hpos : x.regs candidate < l.count) (hkeys : l.keys + l.depthCount ≤ l.dest)
    (hspace : l.table + l.count * l.tableSize ≤ l.dest) (hfit : Fits W (l.dest + l.depthCount))
    (hcounter : Fits W l.count) (hvalid : ∀ i < l.depthCount, x.mem (l.keys + i) < l.tableSize) :
    ∃ y, ExecWithin W testCandidate x y (12 * l.depthCount + 15) ∧
      y.regs candidate = x.regs candidate + 1 ∧ Registers l y ∧
      (Good l x (x.regs candidate) → y.regs winner = x.regs candidate) ∧
      (¬Good l x (x.regs candidate) → y.regs winner = x.regs winner) ∧
      ∀ a, a < l.dest ∨ l.dest + l.depthCount ≤ a → y.mem a = x.mem a := by
  obtain ⟨u, hu, huOk, huOne, _, huMem, huRegs⟩ :=
    readCandidate_exec l x hx hpos hkeys hspace hfit hcounter hvalid
  have huCand : u.regs candidate = x.regs candidate := huRegs candidate (by decide)
  have huWin : u.regs winner = x.regs winner := huRegs winner (by decide)
  let v := if u.regs ok = 1 then u.set winner (x.regs candidate) else u
  have hv : ExecWithin W mark u v 3 := by
    by_cases h : u.regs ok = 1
    · have hc : (Cond.eq ok one).Holds u := by change u.regs ok = u.regs one; rwa [huOne]
      have hep : ExecWithin W (.op (.copy winner candidate) : Code .standard 18) u (u.set winner (x.regs candidate)) 1 := by
        rw [← huCand]
        exact ExecWithin.copy
      simpa only [mark, v, ite_eq_left h] using ((ExecWithin.branch_pos hc hep).mono (by decide) :
        ExecWithin W mark u _ 3)
    · have hc : ¬(Cond.eq ok one).Holds u := by change u.regs ok ≠ u.regs one; rwa [huOne]
      have hf : u.set winner (u.regs winner) = u := by cases u; simp [Data.set]
      simpa only [mark, v, ite_eq_right h, hf] using
        (ExecWithin.branch_neg hc (ExecWithin.copy (B := .standard) (x := u) (d := winner) (s := winner)))
  have hvOne : v.regs one = 1 := by
    by_cases h : u.regs ok = 1 <;> simpa +decide [v, h] using huOne
  have hvCand : v.regs candidate = x.regs candidate := by
    by_cases h : u.regs ok = 1 <;> simpa +decide [v, h] using huCand
  let y := v.set candidate (x.regs candidate + 1)
  have hy : ExecWithin W advance v y 1 := by
    have hf : Fits W (x.regs candidate + 1) := hcounter.of_le hpos
    unfold advance
    ram_eval [y, hvCand, hvOne, hf]
  refine ⟨y, (hu.seq (hv.seq hy)).mono (by omega), by simp [y], ?_, ?_, ?_, ?_⟩
  · apply registers_frame hx
    intro r hlo hhi
    have hca : r ≠ candidate := by intro hh; simp +decide [hh] at hlo
    have hwi : r ≠ winner := by intro hh; simp +decide [hh] at hhi
    by_cases h : u.regs ok = 1 <;>
      simpa only [y, v, Data.set_regs, Function.update_of_ne hca, Function.update_of_ne hwi, h, ite_true, ite_false]
        using huRegs r (by omega)
  · intro h
    simp +decide [y, v, huOk.mpr h]
  · intro h
    have hn : u.regs ok ≠ 1 := fun he => h (huOk.mp he)
    simp +decide [y, v, hn, huWin]
  · intro a ha
    have he : y.mem = u.mem := by by_cases h : u.regs ok = 1 <;> simp [y, v, h]
    rw [he, huMem a ha]


set_option maxHeartbeats 1200000 in
/-- Select a candidate valid at every depth and write its packet identifiers.
Only one row-sized scratch buffer is reused across the candidate scan. -/
theorem exec {W : ℕ} (l : Layout) (x : Data 18) (hr : Registers l x)
    (hc : x.regs candidate = 0) (hw : x.regs winner = l.count)
    (hkeys : l.keys + l.depthCount ≤ l.dest) (hspace : l.table + l.count * l.tableSize ≤ l.dest)
    (hfit : Fits W (l.dest + l.depthCount)) (hcounter : Fits W l.count)
    (hvalid : ∀ i < l.depthCount, x.mem (l.keys + i) < l.tableSize)
    (hex : ∃ i < l.count, Good l x i) :
    ∃ y, ExecWithin W code x y (l.count * (12 * l.depthCount + 17) + 12 * l.depthCount + 14) ∧
      y.regs winner < l.count ∧ Good l x (y.regs winner) ∧
      (∀ j < l.depthCount, y.mem (l.dest + j) =
        x.mem (l.table + y.regs winner * l.tableSize + x.mem (l.keys + j))) ∧
      ∀ a, a < l.dest ∨ l.dest + l.depthCount ≤ a → y.mem a = x.mem a := by
  let I (i : ℕ) (z : Data 18) : Prop :=
    Registers l z ∧
      ((z.regs winner < i ∧ Good l x (z.regs winner)) ∨
        (z.regs winner = l.count ∧ ∀ p < i, ¬Good l x p)) ∧
      ∀ a, a < l.dest ∨ l.dest + l.depthCount ≤ a → z.mem a = x.mem a
  have hread (z : Data 18) (hz : ∀ a, a < l.dest ∨ l.dest + l.depthCount ≤ a → z.mem a = x.mem a)
      (p j : ℕ) (hp : p < l.count) (hj : j < l.depthCount) :
      z.mem (l.table + p * l.tableSize + z.mem (l.keys + j)) =
        x.mem (l.table + p * l.tableSize + x.mem (l.keys + j)) := by
    rw [hz (l.keys + j) (Or.inl (by omega))]
    have hk := hvalid j hj
    have ht : (p + 1) * l.tableSize ≤ l.count * l.tableSize := Nat.mul_le_mul_right _ hp
    rw [Nat.succ_mul] at ht
    exact hz (l.table + p * l.tableSize + x.mem (l.keys + j)) (Or.inl (by omega))
  have hbody (z : Data 18) (hz : I (z.regs candidate) z) (hp : z.regs candidate < l.count) :
      ∃ y, ExecWithin W testCandidate z y (12 * l.depthCount + 15) ∧
        I (z.regs candidate + 1) y ∧ y.regs candidate = z.regs candidate + 1 := by
    obtain ⟨hzr, hzw, hzm⟩ := hz
    have hv : ∀ j < l.depthCount, z.mem (l.keys + j) < l.tableSize := by
      intro j hj
      rw [hzm _ (Or.inl (by omega))]
      exact hvalid j hj
    obtain ⟨y, hy, hyc, hyr, hyYes, hyNo, hym⟩ :=
      testCandidate_exec l z hzr hp hkeys hspace hfit hcounter hv
    have hgood : Good l z (z.regs candidate) ↔ Good l x (z.regs candidate) := by
      unfold Good
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      rw [hread z hzm (z.regs candidate) j hp hj]
    refine ⟨y, hy, ⟨hyr, ?_, fun a ha => (hym a ha).trans (hzm a ha)⟩, hyc⟩
    by_cases hg : Good l x (z.regs candidate)
    · rw [hyYes (hgood.mpr hg)]
      exact Or.inl ⟨Nat.lt_succ_self _, hg⟩
    · rw [hyNo (fun he => hg (hgood.mp he))]
      rcases hzw with hw | hw
      · exact Or.inl ⟨hw.1.trans (Nat.lt_succ_self _), hw.2⟩
      · refine Or.inr ⟨hw.1, fun i hi => ?_⟩
        by_cases h : i = z.regs candidate
        · simpa [h] using hg
        · exact hw.2 i (by omega)
  have hinit : I (x.regs candidate) x := ⟨hr, Or.inr ⟨hw, by simp [hc]⟩, fun _ _ => rfl⟩
  obtain ⟨u, hu, ⟨huR, huWin, huMem⟩, huEnd⟩ :=
    ExecWithin.loop_count I (fun _ h => h.1.count) hbody (by omega) hinit
  have hp : u.regs winner < l.count ∧ Good l x (u.regs winner) := by
    rcases huWin with h | h
    · exact h
    · obtain ⟨p, hp, hg⟩ := hex
      exact False.elim (h.2 p hp hg)
  let v := u.set candidate (u.regs winner)
  have hv : ExecWithin W (.op (.copy candidate winner) : Code .standard 18) u v 1 := ExecWithin.copy
  have hvRegs : Registers l v := registers_frame huR (by
    intro r hlo _
    have hne : r ≠ candidate := by intro he; simp +decide [he] at hlo
    simp [v, hne])
  have hvCand : v.regs candidate = u.regs winner := by simp [v]
  have hvWin : v.regs winner = u.regs winner := by simp +decide [v]
  have hvMem : ∀ a, a < l.dest ∨ l.dest + l.depthCount ≤ a → v.mem a = x.mem a := huMem
  have hvValid (j : ℕ) (hj : j < l.depthCount) : v.mem (l.keys + j) < l.tableSize := by
    rw [hvMem _ (Or.inl (by omega))]
    exact hvalid j hj
  obtain ⟨y, hy, _, _, hyOut, hyMem, hyRegs⟩ :=
    readCandidate_exec l v hvRegs (hvCand ▸ hp.1) hkeys hspace hfit hcounter hvValid
  have hyWin : y.regs winner = u.regs winner := (hyRegs winner (by decide)).trans hvWin
  refine ⟨y, ?_, hyWin.symm ▸ hp.1, hyWin.symm ▸ hp.2, ?_,
    fun a ha => (hyMem a ha).trans (hvMem a ha)⟩
  · unfold code
    apply (hu.seq (hv.seq hy)).mono
    rw [hc, Nat.sub_zero, Nat.add_assoc (12 * l.depthCount) 15 2]
    omega
  · intro j hj
    rw [hyOut j hj, hvCand, hyWin]
    exact hread v hvMem _ j hp.1 hj

end Rubik.Cube.PreprocessSelectRAM
