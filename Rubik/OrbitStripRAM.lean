module

public import Rubik.OrbitInputRAM
public import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Route a contiguous strip of orbits without overwriting the sticker colors. -/

@[expose] public section

namespace Rubik.Cube.OrbitStripRAM

open Network Cslib.WordRAM

def bank (r : Fin 10) : Fin 17 := Fin.castLE (by decide) r

abbrev orbit : Fin 17 := 10
abbrev limit : Fin 17 := 11
abbrev source : Fin 17 := 12
abbrev dest : Fin 17 := 13
abbrev tableBase : Fin 17 := 14
abbrev one : Fin 17 := 15
abbrev blockSize : Fin 17 := 16

abbrev addr : Fin 17 := bank OrbitInputRAM.addr
abbrev last : Fin 17 := bank OrbitInputRAM.lastAddr
abbrev digitCursor : Fin 17 := bank OrbitInputRAM.cursor
abbrev digitLimit : Fin 17 := bank OrbitInputRAM.limit
abbrev digitOne : Fin 17 := bank OrbitInputRAM.one
abbrev digitSix : Fin 17 := bank OrbitInputRAM.six
abbrev key : Fin 17 := bank OrbitInputRAM.key
abbrev table : Fin 17 := bank OrbitInputRAM.table
abbrev mask : Fin 17 := bank OrbitInputRAM.mask

private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

private theorem bank_ne_of_ge (r : Fin 10) {j : Fin 17} (h : 10 ≤ j.val) : bank r ≠ j := by
  intro he
  have hv := congrArg Fin.val he
  change r.val = j.val at hv
  omega

def init : Code .standard 17 := ram[
  addr ← orbit * blockSize;
  last ← source + addr;
  addr ← #23;
  last ← last + addr;
  digitCursor ← #0;
  digitLimit ← #24;
  digitOne ← #1;
  digitSix ← #6;
  key ← #0;
  table ← tableBase ]

def save : Code .standard 17 := ram[
  addr ← dest + orbit;
  *addr ← mask;
  orbit ← orbit + one ]

def step : Code .standard 17 := .seq init (.seq (OrbitInputRAM.code.rename bank) save)

def code : Code .standard 17 := .loop (.lt orbit limit) step

/-- Read twenty-four consecutive colors per orbit and write one permnet61
mask. The strip is scanned once, and writes are confined to its mask buffer. -/
theorem exec {W count start out base : ℕ} (x : Data 17) (q : ℕ → Fin 24 → Color)
    (hc : x.regs orbit = 0) (hl : x.regs limit = count) (hs : x.regs source = start)
    (ho : x.regs dest = out) (ht : x.regs tableBase = base)
    (h1 : x.regs one = 1) (h24 : x.regs blockSize = 24)
    (hinput : start + 24 * count ≤ out) (htable : out + count ≤ base)
    (hfit : Fits W (base + 6 ^ 24))
    (hcolors : ∀ j < count, ∀ k : Fin 24, x.mem (start + 24 * j + k.val) = (q j k).val)
    (hkeys : ∀ k < 6 ^ 24, x.mem (base + k) = orbitRoutingTable k)
    (hq : ∀ j < count, Reorders orbitTarget (q j)) :
    ∃ y : Data 17, ExecWithin W code x y (187 * count + 2) ∧
      (∀ j < count, y.mem (out + j) = orbitMaskWord (q j)) ∧
      ∀ a, a < out ∨ out + count ≤ a → y.mem a = x.mem a := by
  let P (j : ℕ) (y : Data 17) : Prop :=
    y.regs limit = count ∧ y.regs source = start ∧ y.regs dest = out ∧ y.regs tableBase = base ∧
    y.regs one = 1 ∧ y.regs blockSize = 24 ∧
    (∀ k < j, y.mem (out + k) = orbitMaskWord (q k)) ∧
    ∀ a, a < out ∨ out + j ≤ a → y.mem a = x.mem a
  have hbody (y : Data 17) (hy : P (y.regs orbit) y) (hj : y.regs orbit < count) :
      ∃ z, ExecWithin W step y z 185 ∧ P (y.regs orbit + 1) z ∧
        z.regs orbit = y.regs orbit + 1 := by
    obtain ⟨hyl, hys, hyo, hyt, hy1, hy24, hyp, hyf⟩ := hy
    let j := y.regs orbit
    let offset := 24 * j
    let first := start + offset
    let finish := first + 23
    have hf : finish < out := by dsimp [finish, first, offset, j]; omega
    have hoFit : Fits W offset := hfit.of_le (by dsimp [offset, j]; omega)
    have hfirFit : Fits W first := hfit.of_le (by omega)
    have hfinFit : Fits W finish := hfit.of_le (by omega)
    have hbFit : Fits W base := hfit.of_le (Nat.le_add_right _ _)
    have hsmall (v : ℕ) (hv : v ≤ 24) : Fits W v := hfit.of_le (by omega)
    let v := (y.set addr offset).set last first |>.set addr 23 |>.set last finish
      |>.set digitCursor 0 |>.set digitLimit 24 |>.set digitOne 1 |>.set digitSix 6
      |>.set key 0 |>.set table base
    have hv : ExecWithin W init y v 10 := by
      have hm : y.regs orbit * y.regs blockSize = offset := by rw [hy24, Nat.mul_comm]
      unfold init
      ram_eval [v, j, offset, first, finish, hys, hyt, hm, hoFit, hfirFit, hfinFit, hbFit,
        hsmall 0 (by decide), hsmall 1 (by decide), hsmall 6 (by decide), hsmall 23 (by decide),
        hsmall 24 (by decide)]
    have hcolor (k : Fin 24) : (v.comap bank).mem (first + k.val) = (q j k).val := by
      change y.mem (first + k.val) = _
      rw [hyf _ (Or.inl (by have := k.isLt; omega))]
      exact hcolors j hj k
    have hkey (k : ℕ) (hk : k < 6 ^ 24) : (v.comap bank).mem (base + k) = orbitRoutingTable k := by
      change y.mem (base + k) = _
      rw [hyf _ (Or.inr (by omega))]
      exact hkeys k hk
    obtain ⟨u, hu, ⟨hum, huMask, _⟩, hframe⟩ := ExecWithin.rename_post bank_injective
      (OrbitInputRAM.exec (v.comap bank) (q j) (hq j hj)
        (by simp +decide [Data.comap, v, bank]) (by simp +decide [Data.comap, v, bank])
        (by simp +decide [Data.comap, v, bank, finish]) (by simp +decide [Data.comap, v, bank])
        (by simp +decide [Data.comap, v, bank]) (by simp +decide [Data.comap, v, bank])
        (by simp +decide [Data.comap, v, bank]) hcolor hkey hfit hfinFit)
    change u.mem = y.mem at hum
    have hregs (r : Fin 17) (hr : 10 ≤ r.val) : u.regs r = v.regs r :=
      hframe r (fun k => bank_ne_of_ge k hr)
    have hui : u.regs orbit = j := (hregs orbit (by decide)).trans (by simp +decide [v, bank, j])
    have huo : u.regs dest = out := (hregs dest (by decide)).trans (by simpa +decide [v, bank] using hyo)
    have hu1 : u.regs one = 1 := (hregs one (by decide)).trans (by simpa +decide [v, bank] using hy1)
    change u.regs mask = orbitMaskWord (q j) at huMask
    have haFit : Fits W (out + j) := hfit.of_le (by omega)
    have hjFit : Fits W (j + 1) := hfit.of_le (by omega)
    let z := (u.set addr (out + j)).write (out + j) (orbitMaskWord (q j)) |>.set orbit (j + 1)
    have he : ExecWithin W save u z 3 := by
      unfold save
      ram_eval [z, hui, huo, hu1, huMask, haFit, hjFit]
    have hstep : ExecWithin W step y z 185 := hv.seq (hu.seq he)
    have hz : z.mem = Function.update u.mem (out + j) (orbitMaskWord (q j)) := rfl
    refine ⟨z, hstep, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [show z.regs limit = u.regs limit by simp +decide [z, bank], hregs limit (by decide)]
      simpa +decide [v, bank] using hyl
    · rw [show z.regs source = u.regs source by simp +decide [z, bank], hregs source (by decide)]
      simpa +decide [v, bank] using hys
    · simpa +decide [z, bank] using huo
    · rw [show z.regs tableBase = u.regs tableBase by simp +decide [z, bank], hregs tableBase (by decide)]
      simpa +decide [v, bank] using hyt
    · simpa +decide [z, bank] using hu1
    · rw [show z.regs blockSize = u.regs blockSize by simp +decide [z, bank], hregs blockSize (by decide)]
      simpa +decide [v, bank] using hy24
    · intro k hk
      rw [hz, hum]
      by_cases hkj : k = j
      · subst k
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega : out + k ≠ out + j)]
        exact hyp k (by omega)
    · intro a ha
      rw [hz, Function.update_of_ne (by omega : a ≠ out + j), hum]
      exact hyf a (by omega)
    · simp +decide [z, j, bank]
  have hstart : P (x.regs orbit) x := ⟨hl, hs, ho, ht, h1, h24, by simp [hc], fun _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1) hbody (by omega) hstart
  exact ⟨y, by simpa [code, hc, Nat.mul_comm] using he, hy.2.2.2.2.2.2⟩

end Rubik.Cube.OrbitStripRAM
