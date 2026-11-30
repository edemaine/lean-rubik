module

public import Rubik.Slotnet61GroupedOutput
public import Rubik.DepthProjectionComplete
import Mathlib.Tactic

/-! Batch the row switches in a run into one reference template. This
allows the existing RAM run emitter to expand the switches in template order. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open OneTurnStage.Projection OneTurnStrip

variable {m : ℕ}

private theorem restrict_left {d e : Fin (m + 1)} (rows : List (Fin (m + 1))) (he : e ∉ rows) :
    restrictDepths d e rows = if d ∈ rows then [1] else [] := by
  by_cases hd : d ∈ rows <;> simp [restrictDepths, instantiateDepth, hd, he]

private theorem project_row_switches {d e : Fin (m + 1)} (hd : d ≠ 0) (he : e ≠ 0) (hne : d ≠ e)
    (rows : List (Fin (m + 1))) (hr : rows.Nodup) (hr0 : 0 ∉ rows) (hno : e ∉ rows)
    (w : List (Move 2)) (hidle : eval permutation (batchWord (m := 2) [] [] w) = 1) :
    eval (projectTurn (instantiateDepth d e)) (rows.flatMap fun r => batchWord [r] [] w) =
      eval (projectTurn (instantiateDepth d e)) (batchWord rows [] w) := by
  let f := instantiateDepth d e
  have hnil : restrictDepths d e [] = [] := by simp [restrictDepths]
  rw [project_batchWord hd he hne rows [] hr (by simp) hr0 (by simp), hnil, restrict_left _ hno]
  induction rows with
  | nil =>
    simp only [List.flatMap_nil, eval_nil, List.not_mem_nil, ite_false, hidle]
  | cons r rs ih =>
    obtain ⟨hrmem, hnodup⟩ := List.nodup_cons.mp hr
    have hr0' : (0 : Fin (m + 1)) ∉ [r] := fun h => hr0 (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))
    have he' : e ∉ [r] := fun h => hno (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))
    have htail := ih hnodup (fun h => hr0 (List.mem_cons_of_mem _ h)) (fun h => hno (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons, eval_append, htail,
      project_batchWord hd he hne [r] [] (by simp) (by simp) hr0' (by simp), hnil, restrict_left _ he']
    by_cases h : d = r
    · subst r
      simp [hrmem, hidle]
    · simp [h, hidle]

def batchedRunWord (t : OneTurnStage) (rows cols : List (Fin (m + 1))) : List (Move m) :=
  let setup := batchWord rows [] t.switch
  setup ++ cols.map t.columnAt ++ undo inverse setup

theorem batchedRunWord_eval (hm : 2 ≤ m) (t : OneTurnStage) (rows cols : List (Fin (m + 1)))
    (hr : rows.Nodup) (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (hidle : eval permutation (batchWord (m := 2) [] [] t.switch) = 1) :
    let setup := rows.flatMap fun r => batchWord [r] [] t.switch
    eval permutation (batchedRunWord t rows cols) =
      eval permutation (setup ++ cols.map t.columnAt ++ undo inverse setup) := by
  dsimp only
  apply eval_eq_of_depth_projections hm rows
  intro d e hd he hne hdir
  let f := instantiateDepth d e
  simp only [batchedRunWord, eval_append, eval_undo (projectTurn (instantiateDepth d e)) inverse
    (projectTurn_inverse (instantiateDepth d e))]
  by_cases h : e ∈ rows
  · have hd' := hdir h
    have hturn (c : Fin (m + 1)) (hc : c ∈ cols) : projectTurn f (t.columnAt c) = 1 :=
      project_column_other (d := d) (e := e) (c := c) (fun h => hc0 (h ▸ hc))
        (fun h => hdis hd' (h ▸ hc)) (fun h => hdis ‹e ∈ rows› (h ▸ hc)) t
    have hcols (cs : List (Fin (m + 1))) (hturn : ∀ c ∈ cs, projectTurn f (t.columnAt c) = 1) :
        eval (projectTurn f) (cs.map t.columnAt) = 1 := by
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.map_cons, eval_cons, hturn c List.mem_cons_self,
          ih (fun c hc => hturn c (List.mem_cons_of_mem _ hc)), mul_one]
    rw [hcols cols hturn]
    simp
  · rw [project_row_switches hd he hne rows hr hr0 h t.switch hidle]

/-- Use one batched reference template per occupied setting. -/
def batchedGroupedWord (t : OneTurnStage) (rows : List (Fin (m + 1))) (groups : Groups m) :
    List (Move m) :=
  let baseline := batchWord rows [] t.baseline
  baseline ++ (groups.flatMap fun g => batchedRunWord t (rows.filter fun r => decide (r ∈ g.1)) g.2)
    ++ undo inverse baseline

theorem batchedGroupedWord_eval (hm : 2 ≤ m) (t : OneTurnStage) (rows cols : List (Fin (m + 1)))
    (groups : Groups m) (hr : rows.Nodup) (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols)
    (hdis : List.Disjoint rows cols) (hcols : (groups.flatMap Prod.snd).Perm cols)
    (hidle : eval permutation (batchWord (m := 2) [] [] t.switch) = 1) :
    eval permutation (batchedGroupedWord t rows groups) =
      eval permutation (groupedStripWord t rows groups) := by
  simp only [batchedGroupedWord, groupedStripWord, groupedColumnWord, eval_append]
  congr 2
  apply OneTurnSchedule.eval_flatMap_congr
  intro g hg
  have hmem (c : Fin (m + 1)) (hc : c ∈ g.2) : c ∈ cols :=
    hcols.mem_iff.mp (List.mem_flatMap.mpr ⟨g, hg, hc⟩)
  have hsel := batchedRunWord_eval hm t (rows.filter fun r => decide (r ∈ g.1)) g.2
    (hr.filter _) (fun h => hr0 (List.mem_of_mem_filter h)) (fun h => hc0 (hmem 0 h))
    (fun r hr c => hdis (List.mem_of_mem_filter hr) (hmem r c)) hidle
  have hsetup :
      (rows.filter fun r => decide (r ∈ g.1)).flatMap (fun r => batchWord [r] [] t.switch) =
        patternSetup rows (fun r => batchWord [r] [] t.switch) g.1 := by
    clear hsel hr hr0 hdis
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      by_cases h : r ∈ g.1 <;> simp [patternSetup, h, ih]
  rw [hsetup] at hsel
  exact hsel

end Rubik.Cube.Slotnet61
