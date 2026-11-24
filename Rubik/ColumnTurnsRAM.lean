module

public import Rubik.StripEmission
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Expand a run's column records into the encoded turns for one slice operation. -/

@[expose] public section

namespace Rubik.Cube.ColumnTurnsRAM

open Cslib.WordRAM

def axisTag : Axis → ℕ | .x => 0 | .y => 1 | .z => 2
def angleTag : Angle → ℕ | .positive => 0 | .half => 1 | .negative => 2

def turnTag (a : Axis) (side : Bool) (θ : Angle) : ℕ :=
  6 * axisTag a + 3 * side.toNat + angleTag θ

theorem turnTag_lt (a : Axis) (side : Bool) (θ : Angle) : turnTag a side θ < 18 := by
  cases a <;> cases side <;> cases θ <;> decide

def encodeMove {m : ℕ} (t : Move m) : ℕ := 18 * t.2.1.1.val + turnTag t.1 t.2.1.2 t.2.2

def encodeColumn (cols tag key : ℕ) : ℕ := 18 * (key % cols + 1) + tag

def columnDepths {m : ℕ} (hm : 0 < m) (keys : List ℕ) : List (Fin (m + 1)) :=
  keys.map fun k => (⟨k % m, Nat.mod_lt _ hm⟩ : Fin m).succ

theorem encode_columnWord {m : ℕ} (hm : 0 < m) (a : Axis) (side : Bool)
    (θ : Angle) (keys : List ℕ) :
    (layerWord a side θ (columnDepths hm keys)).map encodeMove =
      keys.map (encodeColumn m (turnTag a side θ)) := by
  simp only [columnDepths, layerWord, List.map_map]
  rfl

abbrev cursor : Fin 10 := 0
abbrev length : Fin 10 := 1
abbrev input : Fin 10 := 2
abbrev output : Fin 10 := 3
abbrev divisor : Fin 10 := 4
abbrev tagReg : Fin 10 := 5
abbrev stride : Fin 10 := 6
abbrev one : Fin 10 := 7
abbrev addr : Fin 10 := 8
abbrev value : Fin 10 := 9

def step : Code .standard 10 := ram[
  addr ← input + cursor;
  value ← *addr;
  value ← value % divisor;
  value ← value + one;
  value ← value * stride;
  value ← value + tagReg;
  addr ← output + cursor;
  *addr ← value;
  cursor ← cursor + one ]

def code : Code .standard 10 := .loop (.lt cursor length) step

/-- Emit one encoded move per record into an output interval. The input
interval and every address outside the output interval are preserved. -/
theorem exec {W n src dst cols tag : ℕ} (x : Data 10)
    (hc : x.regs cursor = 0) (hl : x.regs length = n) (hi : x.regs input = src)
    (ho : x.regs output = dst) (hd : x.regs divisor = cols) (ht : x.regs tagReg = tag)
    (hs : x.regs stride = 18) (h1 : x.regs one = 1) (hcols : 0 < cols) (htag : tag < 18)
    (hdis : src + n ≤ dst) (hfit : Fits W (dst + n)) (hmove : Fits W (18 * (cols + 1))) :
    ∃ y : Data 10, ExecWithin W code x y (11 * n + 2) ∧
      (∀ i < n, y.mem (dst + i) = encodeColumn cols tag (x.mem (src + i))) ∧
      ∀ i, i < dst ∨ dst + n ≤ i → y.mem i = x.mem i := by
  let P (j : ℕ) (y : Data 10) : Prop :=
    y.regs length = n ∧ y.regs input = src ∧ y.regs output = dst ∧
    y.regs divisor = cols ∧ y.regs tagReg = tag ∧ y.regs stride = 18 ∧ y.regs one = 1 ∧
    (∀ i < j, y.mem (dst + i) = encodeColumn cols tag (x.mem (src + i))) ∧
    ∀ i, i < dst ∨ dst + j ≤ i → y.mem i = x.mem i
  have hbody (y : Data 10) (hy : P (y.regs cursor) y) (hj : y.regs cursor < n) :
      ∃ z, ExecWithin W step y z 9 ∧ P (y.regs cursor + 1) z ∧
        z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨hyl, hyi, hyo, hyd, hyt, hys, hy1, hyp, hyf⟩ := hy
    let j := y.regs cursor
    let k := x.mem (src + j)
    let col := k % cols
    let depth := col + 1
    let scaled := depth * 18
    let packed := encodeColumn cols tag k
    have hk : y.mem (src + j) = k := hyf _ (Or.inl (by omega))
    have hcol : col < cols := Nat.mod_lt _ hcols
    have hcFit : Fits W col := hmove.of_le (by omega)
    have hdFit : Fits W depth := hmove.of_le (by dsimp [depth]; omega)
    have hsFit : Fits W scaled := hmove.of_le (by dsimp [scaled, depth]; omega)
    have hpFit : Fits W packed := hmove.of_le (by unfold packed encodeColumn; omega)
    have hiFit : Fits W (src + j) := hfit.of_le (by omega)
    have hoFit : Fits W (dst + j) := hfit.of_le (by omega)
    have hnFit : Fits W (j + 1) := hfit.of_le (by omega)
    have he : scaled + tag = packed := by simp [scaled, depth, col, packed, encodeColumn, Nat.mul_comm]
    let z := (y.set addr (src + j)).set value k |>.set value col |>.set value depth
      |>.set value scaled |>.set value packed |>.set addr (dst + j) |>.write (dst + j) packed
      |>.set cursor (j + 1)
    have hz : ExecWithin W step y z 9 := by
      unfold step
      ram_eval [z, j, k, col, depth, scaled, packed, hk, he, hcols,
        hyl, hyi, hyo, hyd, hyt, hys, hy1, hcFit, hdFit, hsFit, hpFit, hiFit, hoFit, hnFit]
    have hzm : z.mem = Function.update y.mem (dst + j) packed := rfl
    refine ⟨z, hz, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa +decide [z] using hyl
    · simpa +decide [z] using hyi
    · simpa +decide [z] using hyo
    · simpa +decide [z] using hyd
    · simpa +decide [z] using hyt
    · simpa +decide [z] using hys
    · simpa +decide [z] using hy1
    · intro i hi
      rw [hzm]
      by_cases hij : i = j
      · subst i
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega : dst + i ≠ dst + j)]
        exact hyp i (by omega)
    · intro i hi
      rw [hzm, Function.update_of_ne (by omega : i ≠ dst + j)]
      exact hyf i (by omega)
    · simp +decide [z, j]
  have hstart : P (x.regs cursor) x :=
    ⟨hl, hi, ho, hd, ht, hs, h1, by simp [hc], fun _ _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1) hbody (by omega) hstart
  exact ⟨y, by simpa [code, hc, Nat.mul_comm] using he, hy.2.2.2.2.2.2.2⟩

end Rubik.Cube.ColumnTurnsRAM
