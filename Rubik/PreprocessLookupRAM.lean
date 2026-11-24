module

public import Rubik.PreprocessSearch
public import CslibFrontier.Computability.WordRAM.CountingLoop
public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Test one common outer-word candidate against all the local
preprocessing keys, saving the selected packet identifier at each depth. -/

@[expose] public section

namespace Rubik.Cube.PreprocessLookupRAM

open Cslib.WordRAM

abbrev cursor : Fin 10 := 0
abbrev count : Fin 10 := 1
abbrev keys : Fin 10 := 2
abbrev table : Fin 10 := 3
abbrev dest : Fin 10 := 4
abbrev live : Fin 10 := 5
abbrev one : Fin 10 := 6
abbrev zero : Fin 10 := 7
abbrev addr : Fin 10 := 8
abbrev value : Fin 10 := 9

def readPacket : Code .standard 10 := ram[
  addr ← keys + cursor;
  addr ← *addr;
  addr ← table + addr;
  value ← *addr;
  addr ← dest + cursor;
  *addr ← value;
  cursor ← cursor + one ]

def step : Code .standard 10 := .seq readPacket
  (.branch (.eq value zero) (.op (.const live 0)) (.op (.copy live live)))

def code : Code .standard 10 := .loop (.lt cursor count) step

structure Layout where
  count : ℕ
  keys : ℕ
  table : ℕ
  tableSize : ℕ
  dest : ℕ

structure Registers (l : Layout) (x : Data 10) : Prop where
  count : x.regs count = l.count
  keys : x.regs keys = l.keys
  table : x.regs table = l.table
  dest : x.regs dest = l.dest
  one : x.regs one = 1
  zero : x.regs zero = 0

def packet (l : Layout) (x : Data 10) (i : ℕ) : ℕ :=
  x.mem (l.table + x.mem (l.keys + i))

/-- Test a candidate's reference table row. Zero denotes a missing packet.
All input memory is preserved, and one packet identifier is written per depth. -/
theorem exec_with_registers {W : ℕ} (l : Layout) (x : Data 10) (hr : Registers l x)
    (hc : x.regs cursor = 0) (hl : x.regs live = 1)
    (hkeys : l.keys + l.count ≤ l.dest) (htable : l.table + l.tableSize ≤ l.dest)
    (hfit : Fits W (l.dest + l.count))
    (hvalid : ∀ i < l.count, x.mem (l.keys + i) < l.tableSize) :
    ∃ y, ExecWithin W code x y (12 * l.count + 2) ∧ Registers l y ∧
      (y.regs live = 1 ↔ ∀ i < l.count, packet l x i ≠ 0) ∧
      (∀ i < l.count, y.mem (l.dest + i) = packet l x i) ∧
      ∀ a, a < l.dest ∨ l.dest + l.count ≤ a → y.mem a = x.mem a := by
  let I (j : ℕ) (y : Data 10) : Prop :=
    Registers l y ∧ (y.regs live = 1 ↔ ∀ i < j, packet l x i ≠ 0) ∧
      (∀ i < j, y.mem (l.dest + i) = packet l x i) ∧
      ∀ a, a < l.dest ∨ l.dest + l.count ≤ a → y.mem a = x.mem a
  have hbody (y : Data 10) (hy : I (y.regs cursor) y) (hj : y.regs cursor < l.count) :
      ∃ z, ExecWithin W step y z 10 ∧ I (y.regs cursor + 1) z ∧
        z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨hyr, hyLive, hyOut, hyMem⟩ := hy
    let j := y.regs cursor
    let ka := l.keys + j
    let k := x.mem ka
    let ta := l.table + k
    let v := x.mem ta
    let out := l.dest + j
    have hka : ka < l.dest := by dsimp [ka, j]; omega
    have hk : k < l.tableSize := hvalid j hj
    have hta : ta < l.dest := by dsimp [ta]; omega
    have hread : y.mem ka = k := hyMem _ (Or.inl hka)
    have hlookup : y.mem ta = v := hyMem _ (Or.inl hta)
    have hfka : Fits W ka := hfit.of_le (by omega)
    have hfta : Fits W ta := hfit.of_le (by omega)
    have hfout : Fits W out := hfit.of_le (by dsimp [out, j]; omega)
    have hfnext : Fits W (j + 1) := hfit.of_le (by dsimp [j]; omega)
    let u := (((((y.set addr ka).set addr k).set addr ta).set value v).set addr out
      |>.write out v).set cursor (j + 1)
    have hreadExec : ExecWithin W readPacket y u 7 := by
      obtain ⟨hyc, hyk, hyt, hyd, hyo, hyz⟩ := hyr
      unfold readPacket
      ram_eval [u, j, ka, k, ta, v, out, hyk, hyt, hyd, hyo, hread, hlookup, hfka, hfta, hfout, hfnext]
    have huVal : u.regs value = v := by simp +decide [u]
    have huZero : u.regs zero = 0 := by simpa +decide [u] using hyr.zero
    have huRegs : Registers l u := by
      obtain ⟨hyc, hyk, hyt, hyd, hyo, hyz⟩ := hyr
      exact ⟨by simpa +decide [u] using hyc, by simpa +decide [u] using hyk,
        by simpa +decide [u] using hyt, by simpa +decide [u] using hyd,
        by simpa +decide [u] using hyo, huZero⟩
    let z := if v = 0 then u.set live 0 else u
    have hzExec : ExecWithin (B := .standard) W (.branch (.eq value zero) (.op (.const live 0)) (.op (.copy live live))) u z 3 := by
      by_cases h : v = 0
      · have hh : (Cond.eq value zero).Holds u := by change u.regs value = u.regs zero; rw [huVal, huZero, h]
        simpa only [z, ite_eq_left h] using
          ((ExecWithin.branch_pos hh (ExecWithin.const (B := .standard) (hfit.of_le (Nat.zero_le _)))).mono (by decide))
      · have hh : ¬(Cond.eq value zero).Holds u := by
          change u.regs value ≠ u.regs zero
          rwa [huVal, huZero]
        have hf : u.set live (u.regs live) = u := by cases u; simp [Data.set]
        simpa only [z, ite_eq_right h, hf] using
          (ExecWithin.branch_neg hh (ExecWithin.copy (B := .standard) (x := u) (d := live) (s := live) (w := W)))
    have hzMem : z.mem = Function.update y.mem out v := by
      by_cases h : v = 0 <;> simp [z, h, u]
    have hzRegs : Registers l z := by
      by_cases h : v = 0
      · obtain ⟨huC, huK, huT, huD, huO, huZ⟩ := huRegs
        exact ⟨by simpa +decide [z, h] using huC, by simpa +decide [z, h] using huK,
          by simpa +decide [z, h] using huT, by simpa +decide [z, h] using huD,
          by simpa +decide [z, h] using huO, by simpa +decide [z, h] using huZ⟩
      · simpa [z, h] using huRegs
    refine ⟨z, hreadExec.seq hzExec, ⟨hzRegs, ?_, ?_, ?_⟩, ?_⟩
    · have hp : packet l x j = v := rfl
      by_cases h : v = 0
      · simp only [z, ite_eq_left h, Data.set_regs, Function.update_self, Nat.zero_ne_one, false_iff]
        intro ha
        exact (ha j (Nat.lt_succ_self _)) (hp.trans h)
      · have he : z.regs live = y.regs live := by simp +decide [z, h, u]
        rw [he, hyLive]
        constructor
        · intro hprev i hi
          by_cases hij : i = j
          · subst i
            exact hp.trans_ne h
          · exact hprev i (by dsimp [j] at *; omega)
        · intro hn i hi
          exact hn i (by dsimp [j] at *; omega)
    · intro i hi
      rw [hzMem]
      by_cases hij : i = j
      · subst i; exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by dsimp [out]; omega)]
        exact hyOut i (by dsimp [j] at *; omega)
    · intro a ha
      rw [hzMem, Function.update_of_ne (by dsimp [out, j]; omega)]
      exact hyMem a ha
    · by_cases h : v = 0 <;> simp +decide [z, h, u, j]
  have hi : I (x.regs cursor) x := ⟨hr, by simp [hc, hl], by simp [hc], fun _ _ => rfl⟩
  obtain ⟨y, hy, hInv, _⟩ := ExecWithin.loop_count I (fun _ h => h.1.count) hbody (by omega) hi
  have hbound : ExecWithin W code x y (12 * l.count + 2) := by
    simpa only [code, hc, Nat.sub_zero, Nat.mul_comm] using hy
  exact ⟨y, hbound, hInv⟩


theorem exec {W : ℕ} (l : Layout) (x : Data 10) (hr : Registers l x)
    (hc : x.regs cursor = 0) (hl : x.regs live = 1)
    (hkeys : l.keys + l.count ≤ l.dest) (htable : l.table + l.tableSize ≤ l.dest)
    (hfit : Fits W (l.dest + l.count))
    (hvalid : ∀ i < l.count, x.mem (l.keys + i) < l.tableSize) :
    ∃ y, ExecWithin W code x y (12 * l.count + 2) ∧
      (y.regs live = 1 ↔ ∀ i < l.count, packet l x i ≠ 0) ∧
      (∀ i < l.count, y.mem (l.dest + i) = packet l x i) ∧
      ∀ a, a < l.dest ∨ l.dest + l.count ≤ a → y.mem a = x.mem a := by
  obtain ⟨y, hy, _, hs⟩ := exec_with_registers l x hr hc hl hkeys htable hfit hvalid
  exact ⟨y, hy, hs⟩

/-- Index a witness in the fixed list of reference words. Identifier zero
is reserved for a local coloring with no admissible word. -/
def referencePacketID (candidates : List (List (Move 1))) (p : Equiv.Perm (Sticker 1)) (q : State 1) : ℕ :=
  ((candidates.findFinIdx? (referenceCheck p q)).map (fun i => i.val + 1)).getD 0

theorem referencePacketID_spec (candidates : List (List (Move 1))) (p : Equiv.Perm (Sticker 1)) (q : State 1) :
    referencePacketID candidates p q ≠ 0 ↔ ∃ block ∈ candidates, refPrepCheck p q block := by
  have h : referencePacketID candidates p q ≠ 0 ↔ (candidates.findFinIdx? (referenceCheck p q)).isSome := by
    unfold referencePacketID
    cases candidates.findFinIdx? (referenceCheck p q) <;> simp
  rw [h, List.isSome_findFinIdx?, List.any_eq_true]
  simp only [referenceCheck_iff]

/-- The native pass accepts precisely the candidates admitting a bounded
reference correction at every depth. -/
theorem exec_reference {W : ℕ} (l : Layout) (x : Data 10) (hr : Registers l x)
    (hc : x.regs cursor = 0) (hl : x.regs live = 1)
    (hkeys : l.keys + l.count ≤ l.dest) (htable : l.table + l.tableSize ≤ l.dest)
    (hfit : Fits W (l.dest + l.count)) (hvalid : ∀ i < l.count, x.mem (l.keys + i) < l.tableSize)
    (bound : ℕ) (p : Equiv.Perm (Sticker 1)) (colors : ℕ → State 1)
    (hlookup : ∀ i < l.count, packet l x i = referencePacketID (referenceWords bound) p (colors i)) :
    ∃ y, ExecWithin W code x y (12 * l.count + 2) ∧
      (y.regs live = 1 ↔ ∀ i < l.count, ∃ block : List (Move 1), block.length ≤ bound ∧
        refPrepCheck p (colors i) block) ∧
      (∀ i < l.count, y.mem (l.dest + i) = referencePacketID (referenceWords bound) p (colors i)) ∧
      ∀ a, a < l.dest ∨ l.dest + l.count ≤ a → y.mem a = x.mem a := by
  obtain ⟨y, hy, hv, hout, hframe⟩ := exec l x hr hc hl hkeys htable hfit hvalid
  refine ⟨y, hy, ?_, fun i hi => (hout i hi).trans (hlookup i hi), hframe⟩
  rw [hv]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [hlookup i hi, referencePacketID_spec]
  simp only [mem_referenceWords]

end Rubik.Cube.PreprocessLookupRAM
