module

public import Rubik.Slotnet61BatchedRuns
public import Rubik.StripTurnsRAM
public import Rubik.RunGeometry
import Mathlib.Tactic

/-! The standard sorted-strip emitter expands one reference template for
each run. For the one-turn network, that template is switch, turn, undo. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RunEmission

open Cslib.WordRAM StripEmission OneTurnStage.Projection

def runTemplate (t : OneTurnStage) : List (Move 2) :=
  t.switch ++ [t.column] ++ undo inverse t.switch

private theorem switch_no_columns {m : ℕ} (rows cols : List (Fin (m + 1)))
    (w : List (Move 2)) (h : ∀ u ∈ w, u.2.1.1 ≠ 2) :
    batchWord rows cols w = batchWord rows [] w := by
  unfold batchWord
  apply List.flatMap_congr
  rintro ⟨a, ⟨d, side⟩, θ⟩ hm
  have hd : d ≠ 2 := h _ hm
  fin_cases d <;> simp [expandReferenceTurn, depthsFor] at hd ⊢

theorem runTemplate_eval {m : ℕ} (t : OneTurnStage) (ht : ReferenceShape t)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup) :
    eval permutation (batchWord rows cols (runTemplate t)) =
      eval permutation (batchedRunWord t rows cols) := by
  have hswitch := switch_no_columns rows cols t.switch ht.switchRows
  have hcol : batchWord rows cols [t.column] = cols.map t.columnAt := by
    rcases h : t.column with ⟨a, ⟨d, side⟩, θ⟩
    have hd : d = 2 := by simpa [h] using ht.columnDepth
    subst d
    simp [batchWord, expandReferenceTurn, depthsFor, OneTurnStage.columnAt, layerWord, h]
  have hcat (a b : List (Move 2)) : batchWord rows cols (a ++ b) =
      batchWord rows cols a ++ batchWord rows cols b := by
    simp only [batchWord, List.flatMap_append]
  simp only [runTemplate, hcat, eval_append, eval_batchWord_undo rows cols hr hc, hswitch,
    hcol, batchedRunWord, eval_undo permutation inverse (fun m => inverse_perm m)]


private theorem runTemplate_length {m : ℕ} (t : OneTurnStage)
    (ht : OneTurnStage.Projection.ReferenceShape t)
    (rows cols : List (Fin (m + 1))) :
    (batchWord rows cols (runTemplate t)).length =
      cols.length + 2 * (batchWord rows [] t.switch).length := by
  have hcol : batchWord rows cols [t.column] = cols.map t.columnAt := by
    rcases he : t.column with ⟨a, ⟨d, side⟩, θ⟩
    have hd : d = 2 := by simpa [he] using ht.columnDepth
    subst d
    simp [batchWord, expandReferenceTurn, depthsFor, OneTurnStage.columnAt, layerWord, he]
  have hundo : (batchWord rows cols (undo inverse t.switch)).length =
      (batchWord rows cols t.switch).length := by
    simp only [batchWord_length, undo, List.countP_map, List.countP_reverse]
    have hi (u : Move 2) : (inverse u).2.1.1 = u.2.1.1 := by
      rcases u with ⟨a, d, θ⟩
      cases θ <;> rfl
    simp only [Function.comp_def, hi]
  have happ (a b : List (Move 2)) : batchWord rows cols (a ++ b) =
      batchWord rows cols a ++ batchWord rows cols b := List.flatMap_append
  rw [runTemplate, happ, happ, List.length_append, List.length_append, hcol, hundo,
    switch_no_columns rows cols t.switch ht.switchRows, List.length_map]
  omega

theorem runTemplate_length_le {m K : ℕ} (t : OneTurnStage)
    (ht : OneTurnStage.Projection.ReferenceShape t)
    (rows cols : List (Fin (m + 1))) (hK : t.switch.length ≤ K) :
    (batchWord rows cols (runTemplate t)).length ≤
      cols.length + 2 * K * (rows.length + 1) := by
  rw [runTemplate_length t ht, batchWord_length]
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
  have hcount (p : Move 2 → Bool) : t.switch.countP p ≤ K := List.countP_le_length.trans hK
  calc
    _ ≤ cols.length + 2 * (K + K * rows.length) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add (hcount _)
        (Nat.mul_le_mul_right _ (hcount _)))) _
    _ = _ := by ring

def runMoves {m h : ℕ} (rows : Fin h ↪ Fin m) (t : OneTurnStage) (keys : List ℕ) :
    List (Move m) :=
  (runs m keys).flatMap fun r =>
    batchWord (depthList (maskRows rows (r.first / m))) (depthList (r.columns m)) (runTemplate t)

theorem outputWords_eq {m h : ℕ} (l : StripTurnsRAM.Layout) (rows : Fin h ↪ Fin m)
    (hm : 0 < m) (hcols : l.cols = m) (hheight : l.height = h)
    (hrows : ∀ i, (rows i).val = l.firstRow + i.val)
    (t : OneTurnStage) (keys : List ℕ) (hs : keys.Pairwise (· < ·)) :
    StripTurnsRAM.outputWords l (runTemplate t) (runs m keys) =
      (runMoves rows t keys).map ColumnTurnsRAM.encodeMove := by
  rw [runMoves, List.map_flatMap]
  unfold StripTurnsRAM.outputWords
  apply List.flatMap_congr
  intro r hr
  have he : StripTurnsRAM.runLayout l 0 r = RunTurnsRAM.forRun m h l.firstRow 0 r := by
    simp [StripTurnsRAM.runLayout, RunTurnsRAM.forRun, hcols, hheight]
  rw [he]
  exact RunTurnsRAM.templateWords_eq_batch rows l.firstRow 0 hrows hm hs hr _

/-- Emit the one-turn run templates from sorted packed masks and column
indices. The established strip routine scans each run once. -/
theorem exec {m h W out : ℕ} (l : StripTurnsRAM.Layout) (rows : Fin h ↪ Fin m) (x : Data 34)
    (t : OneTurnStage) (keys : List ℕ) (hm : 0 < m) (hcols : l.cols = m) (hheight : l.height = h)
    (hrows : ∀ i, (rows i).val = l.firstRow + i.val)
    (hr : StripTurnsRAM.Registers l x) (hc : x.regs StripTurnsRAM.cursor = 0)
    (hd : x.regs StripTurnsRAM.dest = out) (hlen : keys.length = l.limit)
    (hkeys : Block.HoldsList l.source keys x.mem) (hs : keys.Pairwise (· < ·))
    (hsizes : ∀ k ∈ keys, k / m < l.sentinel) (hb : StripTurnsRAM.FitsLayout W l)
    (hdis : l.source + l.limit ≤ out)
    (hfit : Fits W (out + StripTurnsRAM.room l (runTemplate t) (runs m keys))) :
    ∃ y, ExecWithin W (StripTurnsRAM.code (runTemplate t)) x y
      (StripTurnsRAM.budget l (runTemplate t) (runs m keys)) ∧
      Block.HoldsList out ((runMoves rows t keys).map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs StripTurnsRAM.dest = out + (runMoves rows t keys).length ∧
      ∀ a, a < out ∨ out + (runMoves rows t keys).length ≤ a → y.mem a = x.mem a := by
  obtain ⟨y, he, _, _, hy, hw, hf⟩ := StripTurnsRAM.exec l (runTemplate t) x keys hr hc hd
    hlen hkeys (hs.imp le_of_lt) (by simpa only [hcols] using hsizes) hb hdis
    (by simpa only [hcols] using hfit)
  simp only [hcols, outputWords_eq l rows hm hcols hheight hrows t keys hs, List.length_map] at he hy hw hf
  exact ⟨y, he, hw, hy, hf⟩

end Rubik.Cube.Slotnet61.RunEmission
