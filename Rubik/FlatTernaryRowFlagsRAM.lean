module

public import Rubik.FlatTernaryRowSelection
public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Materialize a candidate's request-size flags from an encoded row using a
sixteen-entry table. The same lookup loop also serves the local orbit actions. -/

@[expose] public section

namespace Rubik.Flat.Ternary.RowFlagsRAM

open Cslib.WordRAM

def encodeOrbit (q : Orbit) : ℕ :=
  (color q false false).toNat + 2 * (color q false true).toNat +
    4 * (color q true false).toNat + 8 * (color q true true).toNat

def decodeOrbit (word : ℕ) : Orbit :=
  (word.testBit 0, word.testBit 1, word.testBit 2, word.testBit 3)

attribute [local instance] Fintype.decidableForallFintype

theorem encodeOrbit_lt : ∀ q, encodeOrbit q < 16 := by decide

@[simp] theorem decode_encode : ∀ q, decodeOrbit (encodeOrbit q) = q := by decide

/-- Table entries for the indicated strip parities, candidate and request size. -/
def flag (wideParity denseParity : Bool) (candidate : Fin 12) (kind : Fin 3) (word : ℕ) : ℕ :=
  (decide ((allowed wideParity denseParity (Sparse.sample candidate (decodeOrbit word))).card =
    sizeAt kind)).toNat

theorem flag_encode {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (i j : Fin m)
    (candidate : Fin 12) (kind : Fin 3) :
    flag (Conjugated.parity (i.val / wide u)) (Conjugated.parity (i.val / dense u))
        candidate kind (encodeOrbit (q i j)) =
      (RowSelection.test q u i candidate (j, kind)).toNat := by
  simp [flag, RowSelection.test]

abbrev index : Fin 9 := 0
abbrev limit : Fin 9 := 1
abbrev source : Fin 9 := 2
abbrev target : Fin 9 := 3
abbrev table : Fin 9 := 4
abbrev one : Fin 9 := 5
abbrev addr : Fin 9 := 6
abbrev value : Fin 9 := 7
abbrev key : Fin 9 := 8

def step : Code .standard 9 := ram[
  addr ← source + index;
  key ← *addr;
  addr ← table + key;
  value ← *addr;
  addr ← target + index;
  *addr ← value;
  index ← index + one ]

def code : Code .standard 9 := .loop (.lt index limit) step

structure Registers (x : Data 9) (n src dest tbl : ℕ) : Prop where
  limit_eq : x.regs limit = n
  source_eq : x.regs source = src
  target_eq : x.regs target = dest
  table_eq : x.regs table = tbl
  one_eq : x.regs one = 1

/-- Apply the table to every word of a contiguous row, charging its reads,
writes and loop tests. This also applies to other tables on orbit codes. -/
theorem exec {W n src dest tbl entries : ℕ} (x : Data 9)
    (hr : Registers x n src dest tbl) (hi : x.regs index = 0)
    (hs : src + n ≤ dest) (ht : tbl + entries ≤ dest) (hd : Fits W (dest + n))
    (hinput : ∀ i < n, x.mem (src + i) < entries) :
    ∃ y, ExecWithin W code x y (9 * n + 2) ∧ Registers y n src dest tbl ∧
      (∀ i < n, y.mem (dest + i) = x.mem (tbl + x.mem (src + i))) ∧
      ∀ p, ¬(dest ≤ p ∧ p < dest + n) → y.mem p = x.mem p := by
  let P (i : ℕ) (z : Data 9) : Prop :=
    Registers z n src dest tbl ∧
    (∀ j < i, z.mem (dest + j) = x.mem (tbl + x.mem (src + j))) ∧
    ∀ p, ¬(dest ≤ p ∧ p < dest + i) → z.mem p = x.mem p
  have hstep (z : Data 9) (hz : P (z.regs index) z) (h : z.regs index < n) :
      ∃ y, ExecWithin W step z y 7 ∧ P (z.regs index + 1) y ∧
        y.regs index = z.regs index + 1 := by
    obtain ⟨hzr, hzread, hzframe⟩ := hz
    let i := z.regs index
    let a := src + i
    let k := x.mem a
    let b := tbl + k
    let v := x.mem b
    let d := dest + i
    let y := ((((z.set addr a).set key k).set addr b).set value v).set addr d |>.write d v |>.set index (i + 1)
    have ha : a < dest := by unfold a; omega
    have hk : k < entries := hinput _ h
    have hb : b < dest := by unfold b; omega
    have hza : z.mem a = k := hzframe a (by omega)
    have hzb : z.mem b = v := hzframe b (by omega)
    have haf : Fits W a := hd.of_le (by omega)
    have hbf : Fits W b := hd.of_le (by omega)
    have hdf : Fits W d := hd.of_le (by unfold d; omega)
    have hif : Fits W (i + 1) := hd.of_le (by omega)
    have he : ExecWithin W step z y 7 := by
      unfold step
      ram_eval [y, a, b, d, i, hzr.source_eq, hzr.table_eq, hzr.target_eq, hzr.one_eq,
        hza, hzb, haf, hbf, hdf, hif]
    obtain ⟨hr₁, hr₂, hr₃, hr₄, hr₅⟩ := hzr
    have hyr : Registers y n src dest tbl := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide [y, hr₁, hr₂, hr₃, hr₄, hr₅]
    have hm : y.mem = Function.update z.mem (dest + i) (x.mem (tbl + x.mem (src + i))) := rfl
    obtain ⟨hyread, hyframe⟩ := prefix_write_step hzread hzframe hm
    exact ⟨y, he, ⟨hyr, hyread, hyframe⟩, by simp [y, i]⟩
  obtain ⟨y, he, hP, _⟩ := ExecWithin.loop_count (x := x) P (fun _ h => h.1.limit_eq)
    hstep (by omega) (by rw [hi]; exact ⟨hr, by simp, fun _ _ => rfl⟩)
  exact ⟨y, by simpa only [code, hi, Nat.sub_zero, Nat.mul_comm] using he, hP⟩

end Rubik.Flat.Ternary.RowFlagsRAM
