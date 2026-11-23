module

public import Rubik.Physical61Routing
public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-! A constant-time word-RAM lookup of the certified choices for one orbit. -/

@[expose] public section

namespace Rubik.Cube

open Network Cslib.WordRAM

def orbitDigits (q : Fin 24 → Color) : List ℕ :=
  List.ofFn fun i => (q i).val

def orbitKey (q : Fin 24 → Color) : ℕ :=
  Nat.ofDigits 6 (orbitDigits q)

private theorem orbitDigits_lt (q : Fin 24 → Color) (d : ℕ) (hd : d ∈ orbitDigits q) : d < 6 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  exact (q i).isLt

theorem orbitKey_lt (q : Fin 24 → Color) : orbitKey q < 6 ^ 24 := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 6) (by decide) (orbitDigits_lt q)
  simpa only [orbitKey, orbitDigits, List.length_ofFn] using h

def orbitOfKey (key : ℕ) (i : Fin 24) : Color :=
  ⟨((Nat.digitsAppend 6 24 key)[i.val]?.getD 0) % 6, Nat.mod_lt _ (by decide)⟩

theorem orbitOfKey_key (q : Fin 24 → Color) : orbitOfKey (orbitKey q) = q := by
  have hd : Nat.digitsAppend 6 24 (orbitKey q) = orbitDigits q :=
    Nat.setInvOn_digitsAppend_ofDigits (b := 6) (by decide) 24 |>.1
      ⟨List.length_ofFn, orbitDigits_lt q⟩
  funext i
  apply Fin.ext
  simp only [orbitOfKey, hd, orbitDigits, List.getElem?_ofFn, i.isLt, dite_true,
    Option.getD_some, Fin.eta, Nat.mod_eq_of_lt (q i).isLt]

def orbitMaskWord (q : Fin 24 → Color) : ℕ :=
  (BitVec.ofBoolListLE (physical61Mask q)).toNat

theorem orbitMaskWord_testBit (q : Fin 24 → Color) (t : ℕ) :
    (orbitMaskWord q).testBit t = (physical61Mask q)[t]?.getD false := by
  change (BitVec.ofBoolListLE (physical61Mask q)).getLsbD t = _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]

/-- A fixed table independent of the cube side length. Its key is the 24 colors
written in base six, and its value is the binary stage mask. -/
def orbitRoutingTable (key : ℕ) : ℕ :=
  orbitMaskWord (orbitOfKey key)

def orbitLookup : Code .standard 4 := readAt 0 1 2 3

/-- Once the fixed table and the encoded orbit are present, two instructions
suffice to retrieve the certified stage mask. -/
theorem orbitLookup_exec {w : ℕ} (x : Data 4) (q : Fin 24 → Color)
    (hq : Reorders orbitTarget q) (hkey : x.regs 3 = orbitKey q)
    (hmem : ∀ i < 6 ^ 24, x.mem (x.regs 2 + i) = orbitRoutingTable i)
    (hfit : Fits w (x.regs 2 + 6 ^ 24)) :
    ∃ y : Data 4, Exec w orbitLookup x y 2 ∧ y.regs 1 = orbitMaskWord q ∧
      runMask (colorNetwork physical61Swaps) (physical61Mask q) q = orbitTarget := by
  have ha : Fits w (x.regs 2 + x.regs 3) := hfit.of_le
    (by rw [hkey]; exact Nat.add_le_add_left (orbitKey_lt q).le _)
  refine ⟨_, readAt_exec ha, ?_, (physical61Mask_correct q hq).2⟩
  simp only [Data.set_regs, Function.update_self, hkey, hmem _ (orbitKey_lt q),
    orbitRoutingTable, orbitOfKey_key]


namespace OrbitPass

abbrev cursor : Fin 7 := 0
abbrev limit : Fin 7 := 1
abbrev table : Fin 7 := 2
abbrev one : Fin 7 := 3
abbrev key : Fin 7 := 4
abbrev addr : Fin 7 := 5
abbrev mask : Fin 7 := 6

def step : Code .standard 7 := ram[
  key ← *cursor;
  ⟪readAt addr mask table key⟫;
  *cursor ← mask;
  cursor ← cursor + one ]

def code : Code .standard 7 := .loop (.lt cursor limit) step

/-- Scan the encoded orbits once and replace each key with its stage mask.
The fixed table is above the input region. Only the input region is written. -/
theorem exec {w count base : ℕ} (q : ℕ → Fin 24 → Color) (x : Data 7)
    (hc : x.regs cursor = 0) (hl : x.regs limit = count)
    (ht : x.regs table = base) (ho : x.regs one = 1) (hdisjoint : count ≤ base)
    (hkeys : ∀ i < count, x.mem i = orbitKey (q i))
    (htab : ∀ k < 6 ^ 24, x.mem (base + k) = orbitRoutingTable k)
    (hfit : Fits w (base + 6 ^ 24)) :
    ∃ y : Data 7, ExecWithin w code x y (7 * count + 2) ∧
      (∀ i < count, y.mem i = orbitMaskWord (q i)) ∧
      ∀ i ≥ count, y.mem i = x.mem i := by
  let P (j : ℕ) (y : Data 7) : Prop :=
    y.regs limit = count ∧ y.regs table = base ∧ y.regs one = 1 ∧
      (∀ i < j, y.mem i = orbitMaskWord (q i)) ∧ ∀ i ≥ j, y.mem i = x.mem i
  have hbody (y : Data 7) (hy : P (y.regs cursor) y) (hj : y.regs cursor < count) :
      ∃ z, ExecWithin w step y z 5 ∧ P (y.regs cursor + 1) z ∧
        z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨hyl, hyt, hyo, hpref, hframe⟩ := hy
    let j := y.regs cursor
    let k := orbitKey (q j)
    let v := orbitMaskWord (q j)
    have hk : y.mem j = k := (hframe j le_rfl).trans (hkeys j hj)
    have hv : y.mem (base + k) = v := by
      rw [hframe _ (by omega), htab _ (orbitKey_lt _)]
      exact congrArg orbitMaskWord (orbitOfKey_key (q j))
    have ha : Fits w (base + k) := hfit.of_le (Nat.add_le_add_left (orbitKey_lt _).le _)
    have hnext : Fits w (j + 1) := hfit.of_le (by omega)
    let z := (((y.set key k).set addr (base + k)).set mask v).write j v |>.set cursor (j + 1)
    have he : ExecWithin w step y z 5 := by
      unfold step readAt
      ram_eval [z, j, hk, hv, hyt, hyo, ha, hnext]
    have hz : z.mem = Function.update y.mem j v := rfl
    refine ⟨z, he, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa +decide [z] using hyl
    · simpa +decide [z] using hyt
    · simpa +decide [z] using hyo
    · intro i hi
      rw [hz]
      by_cases hij : i = j
      · subst i
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne hij]
        exact hpref i (by omega)
    · intro i hi
      rw [hz, Function.update_of_ne (by omega : i ≠ j)]
      exact hframe i (by omega)
    · simp +decide [z, j]
  have hstart : P (x.regs cursor) x := ⟨hl, ht, ho, by simp [hc], fun _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1) hbody (by omega) hstart
  exact ⟨y, by simpa [code, hc, Nat.mul_comm] using he, hy.2.2.2⟩

end OrbitPass

end Rubik.Cube
