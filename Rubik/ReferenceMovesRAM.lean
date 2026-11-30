module

public import Rubik.ColumnTurnsRAM
public import Rubik.CenterLocality
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Append a reference word after replacing its two interior depths by
the target depths. The same emitter handles one-depth words. -/

@[expose] public section

namespace Rubik.Cube.ReferenceMovesRAM

open Cslib.WordRAM ColumnTurnsRAM

abbrev cursor : Fin 13 := 0
abbrev limit : Fin 13 := 1
abbrev source : Fin 13 := 2
abbrev dest : Fin 13 := 3
abbrev first : Fin 13 := 4
abbrev second : Fin 13 := 5
abbrev zero : Fin 13 := 6
abbrev one : Fin 13 := 7
abbrev stride : Fin 13 := 8
abbrev addr : Fin 13 := 9
abbrev value : Fin 13 := 10
abbrev depth : Fin 13 := 11
abbrev kind : Fin 13 := 12

def unpack : Code .standard 13 := ram[
  addr ← source + cursor;
  value ← *addr;
  depth ← value / stride;
  kind ← value % stride ]

def replaceDepth : Code .standard 13 := .branch (.eq depth zero) (.op (.copy depth zero))
  (.branch (.eq depth one) (.op (.copy depth first)) (.op (.copy depth second)))

def appendMove : Code .standard 13 := ram[
  value ← stride * depth;
  value ← value + kind;
  *dest ← value;
  dest ← dest + one;
  cursor ← cursor + one ]

def step : Code .standard 13 := .seq unpack (.seq replaceDepth appendMove)

def code : Code .standard 13 := .loop (.lt cursor limit) step

structure Registers {m : ℕ} (x : Data 13) (start n : ℕ) (d e : Fin (m + 1)) : Prop where
  input : x.regs source = start
  count : x.regs limit = n
  firstDepth : x.regs first = d.val
  secondDepth : x.regs second = e.val
  constZero : x.regs zero = 0
  constOne : x.regs one = 1
  constStride : x.regs stride = 18

def referenceTag (v : Move 2) : ℕ := turnTag v.1 v.2.1.2 v.2.2

private theorem reference_depth (v : Move 2) : encodeMove v / 18 = v.2.1.1.val := by
  unfold encodeMove
  rw [Nat.add_comm, Nat.mul_comm 18, Nat.add_mul_div_right _ _ (by decide : 0 < 18),
    Nat.div_eq_of_lt (turnTag_lt ..), Nat.zero_add]

private theorem reference_kind (v : Move 2) : encodeMove v % 18 = referenceTag v := by
  unfold encodeMove referenceTag
  rw [Nat.add_comm, Nat.mul_comm 18, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (turnTag_lt ..)]

private theorem substitute {m : ℕ} {w start n : ℕ} (d e : Fin (m + 1)) (v : Fin 3) (x : Data 13)
    (hr : Registers x start n d e) (hv : x.regs depth = v.val) :
    ExecWithin w replaceDepth x (x.set depth (instantiateDepth d e v).val) 5 := by
  have hs (p : Fin 13) : ExecWithin (B := .standard) w (.op (.copy depth p)) x (x.set depth (x.regs p)) 1 :=
    ExecWithin.copy
  have heq (p : Fin 13) (r : ℕ) (he : x.regs p = r) :
      (Cond.eq depth p).Holds x ↔ v.val = r := by simp only [Cond.Holds, hv, he]
  fin_cases v
  · have hp := (heq zero 0 hr.constZero).mpr rfl
    have hh := (hs zero)
    rw [hr.constZero] at hh
    exact (ExecWithin.branch_pos (cond := .eq depth zero) hp hh).mono (by decide)
  · have h0 := (heq zero 0 hr.constZero).not.mpr (by decide)
    have h1 := (heq one 1 hr.constOne).mpr rfl
    have hh := hs first
    rw [hr.firstDepth] at hh
    exact (ExecWithin.branch_neg (cond := .eq depth zero) h0
      (ExecWithin.branch_pos (cond := .eq depth one) h1 hh)).mono (by decide)
  · have h0 := (heq zero 0 hr.constZero).not.mpr (by decide)
    have h1 := (heq one 1 hr.constOne).not.mpr (by decide)
    have hh := hs second
    rw [hr.secondDepth] at hh
    exact (ExecWithin.branch_neg (cond := .eq depth zero) h0
      (ExecWithin.branch_neg (cond := .eq depth one) h1 hh)).mono (by decide)

private theorem step_exec {m w start n j out : ℕ} (d e : Fin (m + 1)) (v : Move 2) (x : Data 13)
    (hr : Registers x start n d e) (hc : x.regs cursor = j) (hd : x.regs dest = out)
    (hq : x.mem (start + j) = encodeMove v) (hin : Fits w (start + j))
    (hout : Fits w (out + 1)) (hcFit : Fits w (j + 1)) (hf : Fits w (18 * (m + 1))) :
    ∃ y, ExecWithin w step x y 14 ∧ Registers y start n d e ∧ y.regs cursor = j + 1 ∧
      y.regs dest = out + 1 ∧ y.mem = Function.update x.mem out (encodeMove (mapMove (instantiateDepth d e) v)) := by
  let p := v.2.1.1
  let t := referenceTag v
  let a := (x.set addr (start + j)).set value (encodeMove v) |>.set depth p.val |>.set kind t
  have hpFit : Fits w p.val := hf.of_le (by have := p.isLt; omega)
  have htFit : Fits w t := hf.of_le (by have := turnTag_lt v.1 v.2.1.2 v.2.2; dsimp [t, referenceTag]; omega)
  have ha : ExecWithin w unpack x a 4 := by
    unfold unpack
    ram_eval [a, t, p, hq, hr.input, hr.constStride, hc, hin, hpFit, htFit, reference_depth v, reference_kind v]
  have haRegs : Registers a start n d e := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hr
    constructor <;> simp +decide [a, h₀, h₁, h₂, h₃, h₄, h₅, h₆]
  let depth' := (instantiateDepth d e p).val
  let b := a.set depth depth'
  have hb : ExecWithin w replaceDepth a b 5 := substitute d e p a haRegs (by simp +decide [a])
  let encoded := encodeMove (mapMove (instantiateDepth d e) v)
  have he : 18 * depth' + t = encoded := rfl
  have hv : Fits w encoded := hf.of_le (by
    rw [← he]
    have hg := (instantiateDepth d e p).isLt
    change depth' < m + 1 at hg
    have ht' := turnTag_lt v.1 v.2.1.2 v.2.2
    change t < 18 at ht'
    omega)
  have hdFit : Fits w (18 * depth') := hv.of_le (by rw [← he]; exact Nat.le_add_right ..)
  have hr₁ : b.regs stride = 18 := by simpa +decide [b] using haRegs.constStride
  have hr₂ : b.regs one = 1 := by simpa +decide [b] using haRegs.constOne
  have hr₃ : b.regs depth = depth' := by simp [b]
  have hr₄ : b.regs kind = t := by simp +decide [a, b]
  have hr₅ : b.regs dest = out := by simpa +decide [a, b] using hd
  have hr₆ : b.regs cursor = j := by simpa +decide [a, b] using hc
  let y := (b.set value (18 * depth')).set value encoded |>.write out encoded
    |>.set dest (out + 1) |>.set cursor (j + 1)
  have hy : ExecWithin w appendMove b y 5 := by
    unfold appendMove
    ram_eval [y, hr₁, hr₂, hr₃, hr₄, hr₅, hr₆, he, hdFit, hv, hout, hcFit]
  refine ⟨y, ha.seq (hb.seq hy), ?_, by simp [y], by simp +decide [y], rfl⟩
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := haRegs
  constructor <;> simp +decide [y, b, h₀, h₁, h₂, h₃, h₄, h₅, h₆]

theorem exec {m w start out : ℕ} (d e : Fin (m + 1)) (word : List (Move 2)) (x : Data 13)
    (hr : Registers x start word.length d e) (hc : x.regs cursor = 0) (hd : x.regs dest = out)
    (hin : Block.HoldsList start (word.map encodeMove) x.mem)
    (hdis : start + word.length ≤ out) (hspace : Fits w (out + word.length)) (hf : Fits w (18 * (m + 1))) :
    let encoded := (word.map (mapMove (instantiateDepth d e))).map encodeMove
    ∃ y, ExecWithin w code x y (16 * word.length + 2) ∧
      Block.HoldsList out encoded y.mem ∧ y.regs dest = out + word.length ∧
      ∀ a, a < out ∨ out + word.length ≤ a → y.mem a = x.mem a := by
  let ns := (word.map (mapMove (instantiateDepth d e))).map encodeMove
  let n := word.length
  let P (j : ℕ) (y : Data 13) : Prop :=
    Registers y start n d e ∧ y.regs dest = out + j ∧ Block.HoldsList out (ns.take j) y.mem ∧
    ∀ a, a < out ∨ out + j ≤ a → y.mem a = x.mem a
  have hbody (y : Data 13) (hy : P (y.regs cursor) y) (hj : y.regs cursor < n) :
      ∃ z, ExecWithin w step y z 14 ∧ P (y.regs cursor + 1) z ∧ z.regs cursor = y.regs cursor + 1 := by
    obtain ⟨hyr, hyd, hwords, hyframe⟩ := hy
    let j := y.regs cursor
    let v := word[j]
    have hread : y.mem (start + j) = encodeMove v := by
      rw [hyframe (start + j) (Or.inl (by change j < word.length at hj; omega))]
      have hu := hin.get j (by rwa [List.length_map])
      rw [List.getElem_map] at hu
      exact hu
    have h₀ : Fits w (start + j) := hspace.of_le (by change j < word.length at hj; omega)
    have h₁ : Fits w (out + j + 1) := hspace.of_le (by change j < word.length at hj; omega)
    have h₂ : Fits w (j + 1) := hspace.of_le (by change j < word.length at hj; omega)
    obtain ⟨z, hz, hzr, hzc, hzd, hzm⟩ := step_exec d e v y hyr rfl hyd hread h₀ h₁ h₂ hf
    have hlen : ns.length = n := by simp only [ns, n, List.length_map]
    have hj' : j < ns.length := by rwa [hlen]
    have hns : ns.take (j + 1) = ns.take j ++ [encodeMove (mapMove (instantiateDepth d e) v)] := by
      rw [List.take_add, List.drop_eq_getElem_cons hj', List.take_succ_cons, List.take_zero]
      simp only [ns, List.getElem_map, v]
    have htake : (ns.take j).length = j := List.length_take_of_le hj'.le
    refine ⟨z, hz, ⟨hzr, by simpa only [Nat.add_assoc] using hzd, ?_, ?_⟩, hzc⟩
    · change Block.HoldsList out (ns.take (j + 1)) z.mem
      rw [hns, hzm]
      have hv := hwords.append_one (encodeMove (mapMove (instantiateDepth d e) v))
      change Block.HoldsList out (ns.take j ++ [encodeMove (mapMove (instantiateDepth d e) v)])
        (Function.update y.mem (out + (ns.take j).length) (encodeMove (mapMove (instantiateDepth d e) v))) at hv
      rwa [htake] at hv
    · intro a ha
      rw [hzm, Function.update_of_ne (show a ≠ out + j by omega)]
      exact hyframe a (by omega)
  have hx : P (x.regs cursor) x := ⟨hr, by simp [hc, hd], by simp [hc, Block.holdsList_nil], fun _ _ => rfl⟩
  obtain ⟨y, hy, ⟨_, hyo, hyw, hyf⟩, _⟩ := ExecWithin.loop_count P (fun _ h => h.1.count) hbody (by omega) hx
  refine ⟨y, by simpa [code, hc, Nat.mul_comm, n] using hy, ?_, hyo, hyf⟩
  have hlen : ns.length = n := by simp [ns, n]
  rw [← hlen, List.take_length] at hyw
  exact hyw

end Rubik.Cube.ReferenceMovesRAM
