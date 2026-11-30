module

public import Rubik.Slotnet61GridIncidenceFields
public import Rubik.Slotnet61IncidenceSetup
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Load the four fields needed for an incidence visit from one grid header. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridIncidenceScan

open Cslib.WordRAM GeometryEnumeration GridIncidenceFields

abbrev bank (i : Fin 16) : Fin 24 := Fin.castAdd 8 i
abbrev dest := bank IncidenceVisit.dest
abbrev active := bank IncidenceVisit.active
abbrev depth := bank IncidenceVisit.depth
abbrev width := bank IncidenceVisit.width
abbrev height := bank IncidenceVisit.height
abbrev stage := bank IncidenceVisit.stage
abbrev first := bank IncidenceVisit.first
abbrev strip := bank IncidenceVisit.strip
abbrev one := bank IncidenceVisit.one
abbrev index : Fin 24 := 16
abbrev stop : Fin 24 := 17
abbrev source : Fin 24 := 18
abbrev record : Fin 24 := 19
abbrev tmp : Fin 24 := 20
abbrev zero : Fin 24 := 21
abbrev thirtyone : Fin 24 := 22
abbrev spacing : Fin 24 := 23

def recordAddress : Code .standard 24 := ram[
  record ← index * spacing;
  record ← source + record;
  one ← #1 ]

def readWord (offset : ℕ) (target : Fin 24) : Code .standard 24 :=
  ram[tmp ← #offset; tmp ← record + tmp; target ← *tmp]

def read : Code .standard 24 := .seq recordAddress
  (.seq (readWord heightOffset height) (.seq (readWord stageOffset stage)
    (.seq (readWord firstOffset first) (readWord stripOffset strip))))

private theorem recordAddress_exec {w base j : ℕ} (x : Data 24)
    (hj : x.regs index = j) (hb : x.regs source = base) (hs : x.regs spacing = stride)
    (hf : Fits w (base + j * stride + stride)) :
    let p := base + j * stride
    let y := (x.set record p).set one 1
    ExecWithin w recordAddress x y 3 := by
  intro p y
  have h₁ : Fits w (j * stride) := hf.of_le (by omega)
  have h₂ : Fits w p := hf.of_le (Nat.le_add_right ..)
  have h₃ : Fits w 1 := hf.of_le (by rw [stride_eq]; omega)
  unfold recordAddress
  ram_eval [p, y, hj, hb, hs, h₁, h₂, h₃, Data.set_set]

private theorem readWord_exec {w base offset : ℕ} (x : Data 24) (target : Fin 24)
    (hp : x.regs record = base) (hf : Fits w (base + offset)) :
    ExecWithin w (readWord offset target) x
      ((x.set tmp (base + offset)).set target (x.mem (base + offset))) 3 := by
  have h₁ : Fits w offset := hf.of_le (Nat.le_add_left ..)
  unfold readWord
  ram_eval [hp, hf, h₁, Data.set_set]

set_option maxHeartbeats 800000 in
theorem read_exec {w base j : ℕ} (x : Data 24)
    (hj : x.regs index = j) (hb : x.regs source = base) (hs : x.regs spacing = stride)
    (hf : Fits w (base + j * stride + stride)) :
    let p := base + j * stride
    ∃ y, ExecWithin w read x y 15 ∧ y.mem = x.mem ∧
      y.regs one = 1 ∧ y.regs height = x.mem (p + heightOffset) ∧
      y.regs stage = x.mem (p + stageOffset) ∧ y.regs first = x.mem (p + firstOffset) ∧
      y.regs strip = x.mem (p + stripOffset) ∧
      ∀ i, i ≠ record → i ≠ tmp → i ≠ one → i ≠ height → i ≠ stage → i ≠ first → i ≠ strip →
        y.regs i = x.regs i := by
  intro p
  let a := (x.set record p).set one 1
  let b := (a.set tmp (p + heightOffset)).set height (x.mem (p + heightOffset))
  let c := (b.set tmp (p + stageOffset)).set stage (x.mem (p + stageOffset))
  let d := (c.set tmp (p + firstOffset)).set first (x.mem (p + firstOffset))
  let y := (d.set tmp (p + stripOffset)).set strip (x.mem (p + stripOffset))
  have hr (o : ℕ) (h : o < stride) : Fits w (p + o) := hf.of_le (Nat.add_le_add_left h.le _)
  have ha : ExecWithin w recordAddress x a 3 := recordAddress_exec x hj hb hs hf
  have hab : ExecWithin w (readWord heightOffset height) a b 3 :=
    readWord_exec a height (by simp +decide [a, Data.set_regs]) (hr _ (by decide))
  have hbc : ExecWithin w (readWord stageOffset stage) b c 3 :=
    readWord_exec b stage (by simp +decide [b, a, Data.set_regs]) (hr _ (by decide))
  have hcd : ExecWithin w (readWord firstOffset first) c d 3 :=
    readWord_exec c first (by simp +decide [c, b, a, Data.set_regs]) (hr _ (by decide))
  have hdy : ExecWithin w (readWord stripOffset strip) d y 3 :=
    readWord_exec d strip (by simp +decide [d, c, b, a, Data.set_regs]) (hr _ (by decide))
  refine ⟨y, ha.seq (hab.seq (hbc.seq (hcd.seq hdy))), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | solve | simp +decide [y, d, c, b, a, Data.set_regs]
    | intro i h₀ h₁ h₂ h₃ h₄ h₅ h₆
      simp only [y, d, c, b, a, Data.set_regs_of_ne h₀, Data.set_regs_of_ne h₁,
        Data.set_regs_of_ne h₂, Data.set_regs_of_ne h₃, Data.set_regs_of_ne h₄,
        Data.set_regs_of_ne h₅, Data.set_regs_of_ne h₆]

end Rubik.Cube.Slotnet61.GridIncidenceScan
