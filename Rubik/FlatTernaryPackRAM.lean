module

public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Encode a fixed-block table request or a strip pattern in one word. -/

@[expose] public section

namespace Rubik.Flat.Ternary.PackRAM

open Cslib.WordRAM

/-- The first entry is the least significant digit. -/
def pack (digit : ℕ → ℕ) (radix : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack digit radix n + digit n * radix ^ n

theorem pack_lt {digit : ℕ → ℕ} {b n : ℕ}
    (hd : ∀ k < n, digit k < b) : pack digit b n < b ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pow_succ]
    have hp := ih (fun j hj => hd j (hj.trans (Nat.lt_succ_self _)))
    have h := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (hd n (Nat.lt_succ_self _)))
    rw [Nat.succ_mul, Nat.mul_comm b (b ^ n)] at h
    omega

theorem pack_mod {digit : ℕ → ℕ} {b k n : ℕ} (hk : k ≤ n)
    (hd : ∀ j < n, digit j < b) : pack digit b n % b ^ k = pack digit b k := by
  induction n with
  | zero => have : k = 0 := by omega
            simp [this, pack]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hh
    · exact Nat.mod_eq_of_lt (pack_lt hd)
    · have hdiv : b ^ k ∣ digit n * b ^ n := dvd_mul_of_dvd_right
        (pow_dvd_pow b (by omega)) _
      rw [pack, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, add_zero,
        Nat.mod_mod, ih (by omega) (fun j hj => hd j (by omega))]

theorem digit_at {digit : ℕ → ℕ} {b i n : ℕ} (hi : i < n) (hb : 0 < b)
    (hd : ∀ j < n, digit j < b) : (pack digit b n / b ^ i) % b = digit i := by
  have hp := pack_mod (k := i + 1) (by omega : i + 1 ≤ n) hd
  have hpow : 0 < b ^ i := pow_pos hb _
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, hp, pack, Nat.add_mul_div_right _ _ hpow,
    Nat.div_eq_of_lt (pack_lt (fun j hj => hd j (by omega))),
    zero_add]

abbrev index : Fin 11 := 0
abbrev limit : Fin 11 := 1
abbrev source : Fin 11 := 2
abbrev stride : Fin 11 := 3
abbrev radix : Fin 11 := 4
abbrev one : Fin 11 := 5
abbrev power : Fin 11 := 6
abbrev output : Fin 11 := 7
abbrev offset : Fin 11 := 8
abbrev addr : Fin 11 := 9
abbrev digit : Fin 11 := 10

def step : Code .standard 11 := ram[
  offset ← index * stride;
  addr ← source + offset;
  digit ← *addr;
  digit ← digit * power;
  output ← output + digit;
  power ← power * radix;
  index ← index + one ]

def code : Code .standard 11 := .loop (.lt index limit) step

structure Registers (x : Data 11) (n src gap b : ℕ) : Prop where
  size_eq : x.regs limit = n
  source_eq : x.regs source = src
  stride_eq : x.regs stride = gap
  radix_eq : x.regs radix = b
  one_eq : x.regs one = 1

theorem exec {W n src gap b : ℕ} (x : Data 11) (hr : Registers x n src gap b)
    (hi : x.regs index = 0) (hp : x.regs power = 1) (ho : x.regs output = 0)
    (hb : 0 < b) (haddr : Fits W (src + n * gap)) (hlen : Fits W n) (hword : Fits W (b ^ n))
    (hdigit : ∀ i < n, x.mem (src + i * gap) < b) :
    ∃ y, ExecWithin W code x y (9 * n + 2) ∧
      y.regs output = pack (fun i => x.mem (src + i * gap)) b n ∧
      y.regs power = b ^ n ∧ y.mem = x.mem ∧ Registers y n src gap b := by
  let digits (i : ℕ) := x.mem (src + i * gap)
  let P (i : ℕ) (z : Data 11) : Prop := Registers z n src gap b ∧ z.mem = x.mem ∧
    z.regs power = b ^ i ∧ z.regs output = pack digits b i
  have hstep (z : Data 11) (hz : P (z.regs index) z) (hj : z.regs index < n) :
      ∃ y, ExecWithin W step z y 7 ∧ P (z.regs index + 1) y ∧ y.regs index = z.regs index + 1 := by
    obtain ⟨hreg, hmem, hzpow, hzout⟩ := hz
    let j := z.regs index
    let off := j * gap
    let address := src + off
    let v := digits j
    let scaled := v * b ^ j
    let acc := pack digits b (j + 1)
    let p := b ^ (j + 1)
    let y := ((((((z.set offset off).set addr address).set digit v).set digit scaled).set output acc)
      |>.set power p).set index (j + 1)
    have hOff : off ≤ n * gap := Nat.mul_le_mul_right _ (Nat.le_of_lt hj)
    have hfo : Fits W off := haddr.of_le (by omega)
    have hfa : Fits W address := haddr.of_le (by unfold address; omega)
    have hv : z.mem address = v := by rw [hmem]
    have hacc : acc = pack digits b j + scaled := rfl
    have hp' : p = b ^ j * b := by rw [show p = b ^ (j + 1) from rfl, pow_succ]
    have hpow : p ≤ b ^ n := Nat.pow_le_pow_right hb (by omega)
    have hfp : Fits W p := hword.of_le hpow
    have hfacc : Fits W acc := hfp.of_le
      (Nat.le_of_lt (pack_lt (fun i hi' => hdigit i (by omega))))
    have hfscaled : Fits W scaled := hfacc.of_le (by omega)
    have hc : Fits W (j + 1) := hlen.of_le (by omega)
    have hfadd : Fits W (pack digits b j + digits j * b ^ j) := hfacc
    have hfpMul : Fits W (b ^ j * b) := hp' ▸ hfp
    have he : ExecWithin W step z y 7 := by
      unfold step
      ram_eval [y, off, address, v, scaled, acc, p, j, hreg.source_eq, hreg.stride_eq,
        hreg.radix_eq, hreg.one_eq, hv, hzpow, hzout, hacc, hp', hfo, hfa, hfp, hfacc, hfscaled, hfadd, hfpMul, hc]
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hreg
    have hy : Registers y n src gap b := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [y, h₀, h₁, h₂, h₃, h₄]
    exact ⟨y, he, ⟨hy, hmem, by simp +decide [y, p, j], by simp +decide [y, acc, j]⟩, by simp [y, j]⟩
  obtain ⟨y, he, ⟨hreg, hmem, hpow, hout⟩, _⟩ := ExecWithin.loop_count (x := x) P
    (fun _ hz => hz.1.size_eq) hstep (by omega) ⟨hr, rfl, by simp [hi, hp], by simp [hi, ho, pack]⟩
  exact ⟨y, by simpa only [code, hi, Nat.sub_zero, Nat.mul_comm] using he, hout, hpow, hmem, hreg⟩

end Rubik.Flat.Ternary.PackRAM
