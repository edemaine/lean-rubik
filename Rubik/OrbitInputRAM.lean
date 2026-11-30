module

public import Rubik.OrbitRAM
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Route an orbit directly from its twenty-four uncompressed sticker colors. -/

@[expose] public section

namespace Rubik.Cube.OrbitInputRAM

open Network Cslib.WordRAM

abbrev cursor : Fin 10 := 0
abbrev limit : Fin 10 := 1
abbrev lastAddr : Fin 10 := 2
abbrev one : Fin 10 := 3
abbrev six : Fin 10 := 4
abbrev key : Fin 10 := 5
abbrev digit : Fin 10 := 6
abbrev addr : Fin 10 := 7
abbrev table : Fin 10 := 8
abbrev mask : Fin 10 := 9

def step : Code .standard 10 := ram[
  addr ← lastAddr - cursor;
  digit ← *addr;
  key ← key * six;
  key ← key + digit;
  cursor ← cursor + one ]

def pack : Code .standard 10 := .loop (.lt cursor limit) step

def code : Code .standard 10 := .seq pack (readAt addr mask table key)

private def suffixKey (q : Fin 24 → Color) (j : ℕ) : ℕ :=
  Nat.ofDigits 6 ((orbitDigits q).drop (24 - j))

private theorem suffixKey_lt (q : Fin 24 → Color) (j : ℕ) : suffixKey q j < 6 ^ 24 := by
  have hd (v : ℕ) (hv : v ∈ (orbitDigits q).drop (24 - j)) : v < 6 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hv)
    exact (q i).isLt
  refine (Nat.ofDigits_lt_base_pow_length (by decide) hd).trans_le ?_
  apply Nat.pow_le_pow_right (by decide)
  simp [orbitDigits]

private theorem suffixKey_succ (q : Fin 24 → Color) (j : ℕ) (hj : j < 24) :
    suffixKey q (j + 1) = suffixKey q j * 6 + (q ⟨23 - j, by omega⟩).val := by
  have hi : 23 - j < (orbitDigits q).length := by simp [orbitDigits]; omega
  have hdrop : (orbitDigits q).drop (24 - (j + 1)) =
      (q ⟨23 - j, by omega⟩).val :: (orbitDigits q).drop (24 - j) := by
    rw [show 24 - (j + 1) = 23 - j by omega, List.drop_eq_getElem_cons hi,
      show 23 - j + 1 = 24 - j by omega]
    simp only [orbitDigits, List.getElem_ofFn]
  rw [suffixKey, hdrop, Nat.ofDigits_cons, suffixKey, Nat.add_comm, Nat.mul_comm]

/-- Pack one orbit into a base-six key while retaining the table register. -/
theorem exec_pack {W base : ℕ} (x : Data 10) (q : Fin 24 → Color)
    (hc : x.regs cursor = 0) (hl : x.regs limit = 24) (ha : x.regs lastAddr = base + 23)
    (h1 : x.regs one = 1) (h6 : x.regs six = 6) (hk : x.regs key = 0)
    (hcolors : ∀ i : Fin 24, x.mem (base + i.val) = (q i).val)
    (hfit : Fits W (6 ^ 24)) (haddr : Fits W (base + 23)) :
    ∃ y : Data 10, ExecWithin W pack x y 170 ∧ y.mem = x.mem ∧
      y.regs key = orbitKey q ∧ y.regs table = x.regs table := by
  let P (j : ℕ) (y : Data 10) : Prop :=
    y.regs limit = 24 ∧ y.regs lastAddr = base + 23 ∧ y.regs one = 1 ∧
    y.regs six = 6 ∧ y.regs table = x.regs table ∧ y.mem = x.mem ∧ y.regs key = suffixKey q j
  have hbody (y : Data 10) (hy : P (y.regs cursor) y) (hj : y.regs cursor < 24) :
      ∃ z, ExecWithin W step y z 5 ∧ P (y.regs cursor + 1) z ∧
        z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨hyl, hya, hy1, hy6, hyt, hym, hyk⟩ := hy
    let j := y.regs cursor
    let i : Fin 24 := ⟨23 - j, by omega⟩
    let a := base + i.val
    let d := (q i).val
    let product := suffixKey q j * 6
    let result := suffixKey q (j + 1)
    have ha' : y.regs lastAddr - y.regs cursor = a := by rw [hya]; dsimp [a, i, j]; omega
    have hd : y.mem a = d := by rw [hym, hcolors]
    have hr : result = product + d := suffixKey_succ q j hj
    have hr' : product + d = result := hr.symm
    have haFit : Fits W a := haddr.of_le (by dsimp [a, i]; omega)
    have hrFit : Fits W result := hfit.of_le (by have := suffixKey_lt q (j + 1); omega)
    have hpFit : Fits W product := hrFit.of_le (by omega)
    have hjFit : Fits W (j + 1) := hfit.of_le (by omega)
    let z := (((((y.set addr a).set digit d).set key product).set key result).set cursor (j + 1))
    have hz : ExecWithin W step y z 5 := by
      unfold step
      ram_eval [z, j, a, d, product, result, ha', hd, hr', hyk, hy1, hy6, haFit, hrFit, hpFit, hjFit]
    refine ⟨z, hz, ⟨?_, ?_, ?_, ?_, ?_, hym, ?_⟩, ?_⟩
    · simpa +decide [z] using hyl
    · simpa +decide [z] using hya
    · simpa +decide [z] using hy1
    · simpa +decide [z] using hy6
    · simpa +decide [z] using hyt
    · simp +decide [z, result, j]
    · simp +decide [z, j]
  have hx : P (x.regs cursor) x := by
    refine ⟨hl, ha, h1, h6, rfl, rfl, ?_⟩
    simp [hk, hc, suffixKey, List.drop_eq_nil_of_le (by simp [orbitDigits] : (orbitDigits q).length ≤ 24)]
  obtain ⟨z, hz, ⟨_, _, _, _, hzt, hzm, hzk⟩, _⟩ :=
    ExecWithin.loop_count P (fun _ h => h.1) hbody (by omega) hx
  have hpack : ExecWithin W pack x z 170 := by simpa [pack, hc] using hz
  have hzk' : z.regs key = orbitKey q := by simpa [suffixKey, orbitKey] using hzk
  exact ⟨z, hpack, hzm, hzk', hzt⟩

/-- Read the colors in reverse digit order, and look up the certified route.
The address arithmetic, all color loads, and the table lookup take 172 instructions. -/
theorem exec {W base tableBase : ℕ} (x : Data 10) (q : Fin 24 → Color)
    (hq : Reorders orbitTarget q)
    (hc : x.regs cursor = 0) (hl : x.regs limit = 24) (ha : x.regs lastAddr = base + 23)
    (h1 : x.regs one = 1) (h6 : x.regs six = 6) (hk : x.regs key = 0)
    (ht : x.regs table = tableBase)
    (hcolors : ∀ i : Fin 24, x.mem (base + i.val) = (q i).val)
    (htable : ∀ k < 6 ^ 24, x.mem (tableBase + k) = orbitRoutingTable k)
    (hfit : Fits W (tableBase + 6 ^ 24)) (haddr : Fits W (base + 23)) :
    ∃ y : Data 10, ExecWithin W code x y 172 ∧ y.mem = x.mem ∧
      y.regs mask = orbitMaskWord q ∧
      runMask (colorNetwork physical61Swaps) (physical61Mask q) q = orbitTarget := by
  obtain ⟨z, hpack, hzm, hzk', hzt⟩ := exec_pack x q hc hl ha h1 h6 hk hcolors
    (hfit.of_le (Nat.le_add_left ..)) haddr
  rw [ht] at hzt
  have hta : Fits W (z.regs table + z.regs key) := hfit.of_le (by
    rw [hzt, hzk']
    exact Nat.add_le_add_left (orbitKey_lt q).le _)
  have hlookup := readAt_exec (tmp := addr) (dst := mask) hta
  refine ⟨_, hpack.seq hlookup.within, hzm, ?_, (physical61Mask_correct q hq).2⟩
  simp only [Data.set_regs, Function.update_self, hzt, hzk', hzm, htable _ (orbitKey_lt _),
    orbitRoutingTable, orbitOfKey_key]

end Rubik.Cube.OrbitInputRAM
