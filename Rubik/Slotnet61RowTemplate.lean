module

public import Rubik.Slotnet61RunGroups
import Mathlib.Tactic

/-! Emit a stage's baseline and inverse baseline using the same native
template routine as the column runs. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RunEmission

open Cslib.WordRAM StripEmission

def rowLayout (h first mask m input : ℕ) : RunTurnsRAM.Layout := ⟨h, first, mask, m, input, 0⟩

theorem rowTemplate_words {m h : ℕ} (rows : Fin h ↪ Fin m) (first mask input : ℕ)
    (hrows : ∀ j, (rows j).val = first + j.val) (hbits : ∀ j < h, mask.testBit j = true)
    (word : List (Move 2)) :
    RunTurnsRAM.templateWords (rowLayout h first mask m input) [] word =
      (batchWord (allRows rows) [] word).map ColumnTurnsRAM.encodeMove := by
  have hall : maskRows rows mask = Finset.univ.map rows := by
    ext j
    simp only [mem_maskRows, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, _⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi, hbits i.val i.isLt⟩⟩
  induction word with
  | nil => rfl
  | cons t w ih =>
    rcases t with ⟨a, ⟨d, side⟩, θ⟩
    simp only [RunTurnsRAM.templateWords, batchWord, List.flatMap_cons, List.map_append] at ih ⊢
    rw [← ih]
    apply congrArg (· ++ _)
    fin_cases d
    · simp [RunTurnsRAM.turnWords, expandReferenceTurn, depthsFor, layerWord, ColumnTurnsRAM.encodeMove]
    · simpa [RunTurnsRAM.turnWords, rowLayout, expandReferenceTurn, depthsFor, hall, allRows] using
        (encode_rowWord rows first mask hrows a side θ).symm
    · simp [RunTurnsRAM.turnWords, expandReferenceTurn, depthsFor, layerWord]

theorem exec_rowTemplate {m h W out first mask input : ℕ} (rows : Fin h ↪ Fin m) (x : Data 18)
    (word : List (Move 2)) (hrows : ∀ j, (rows j).val = first + j.val)
    (hbits : ∀ j < h, mask.testBit j = true)
    (hr : RunTurnsRAM.Registers (rowLayout h first mask m input) x) (hd : x.regs RunTurnsRAM.dest = out)
    (hdis : input ≤ out) (hspace : Fits W (out + word.length * (h + 1)))
    (hf : RunTurnsRAM.FitsLayout W (rowLayout h first mask m input)) :
    ∃ y, ExecWithin W (RunTurnsRAM.templateCode word) x y (word.length * (13 * h + 12) + 1) ∧
      RunTurnsRAM.Result (rowLayout h first mask m input) x y out
        ((batchWord (allRows rows) [] word).map ColumnTurnsRAM.encodeMove) := by
  obtain ⟨y, hy, hp⟩ := RunTurnsRAM.template_exec (rowLayout h first mask m input) x [] word hr hd rfl
    (Block.holdsList_nil _ _) (by simpa [rowLayout] using hdis)
    (by simpa [RunTurnsRAM.rooms, rowLayout] using hspace) hf
  rw [rowTemplate_words rows first mask input hrows hbits word] at hp
  exact ⟨y, by simpa [RunTurnsRAM.turnCost, rowLayout] using hy, hp⟩

end Rubik.Cube.Slotnet61.RunEmission
