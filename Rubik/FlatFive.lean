module

public import Rubik.FlatBound
public import Rubik.UniversalAsymptotics
import Mathlib.Tactic

/-! The five state-specific stages of the flat-cube strip method (§3.3). -/

@[expose] public section

namespace Rubik.Flat

open Filter RectangleStage Finset
open scoped BigOperators

def caseState : Fin 5 → Orbit
  | 0 => (false, false, true, true)
  | 1 => (false, true, false, true)
  | 2 => (true, false, true, false)
  | 3 => (true, true, false, false)
  | _ => (true, true, true, true)

def caseAction : Fin 5 → Orbit → Orbit
  | 0, q => col false (row true (col false (row true q)))
  | 1, q => row false (col true (row false (col true q)))
  | 2, q => row false (col false (row false (col false q)))
  | 3, q => col false (row false (col false (row false q)))
  | _, q => row false (row true (col false (row true (row false (col false q)))))

noncomputable def caseWord {I J : Type*} (s : Fin 5) (rows : Finset I) (cols : Finset J) :
    List (Move I J) :=
  let h₀ := rowWord false rows
  let h₁ := rowWord true rows
  let v₀ := colWord false cols
  let v₁ := colWord true cols
  match s with
  | 0 => h₁ ++ v₀ ++ h₁ ++ v₀
  | 1 => v₁ ++ h₀ ++ v₁ ++ h₀
  | 2 => v₀ ++ h₀ ++ v₀ ++ h₀
  | 3 => h₀ ++ v₀ ++ h₀ ++ v₀
  | _ => v₀ ++ h₀ ++ h₁ ++ v₀ ++ h₁ ++ h₀

def caseRowCost (s : Fin 5) : ℕ := if s = 4 then 4 else 2

private theorem caseWord_length {I J : Type*} (s : Fin 5) (rows : Finset I) (cols : Finset J) :
    (caseWord s rows cols).length = caseRowCost s * rows.card + 2 * cols.card := by
  fin_cases s <;> simp [caseWord, caseRowCost, rowWord, colWord] <;> omega

theorem execute_caseWord {I J : Type*} [DecidableEq I] [DecidableEq J]
    (s : Fin 5) (rows : Finset I) (cols : Finset J) (q : Board I J) (i : I) (j : J) :
    execute (caseWord s rows cols) q i j =
      if i ∈ rows ∧ j ∈ cols then caseAction s (q i j) else q i j := by
  fin_cases s <;> by_cases hi : i ∈ rows <;> by_cases hj : j ∈ cols <;>
    simp [caseWord, caseAction, hi, hj]

noncomputable def caseStage (m : ℕ) (s : Fin 5) :
    RectangleStage (grid (I := Fin m) (J := Fin m)) where
  action := caseAction s
  word := caseWord s
  fixed := 0
  rowCost := caseRowCost s
  columnCost := 2
  effect := execute_caseWord s
  length_le rows cols := by simp [caseWord_length]

noncomputable def caseStages (m : ℕ) : List (RectangleStage (grid (I := Fin m) (J := Fin m))) :=
  [caseStage m 0, caseStage m 1, caseStage m 2, caseStage m 3, caseStage m 4]

def caseMask (q : Orbit) (t : ℕ) : Bool :=
  if h : t < 5 then q == caseState ⟨t, h⟩ else false

private def selectCase (q : Orbit) (s : Fin 5) (current : Orbit) : Orbit :=
  if q == caseState s then caseAction s current else current

private def runCases (q current : Orbit) : Orbit :=
  selectCase q 4 (selectCase q 3 (selectCase q 2 (selectCase q 1 (selectCase q 0 current))))

attribute [local instance] Fintype.decidableForallFintype

private theorem fiveCases_solve : ∀ q : Orbit, valid q = true →
    runCases q q = solved := by
  decide

private theorem select_cases (m : ℕ) (q : Orbit) (h : valid q = true) :
    executeSelected (caseStages m) (caseMask q) q = solved :=
  fiveCases_solve q h

private theorem caseState_injective : Function.Injective caseState := by
  change ∀ a b : Fin 5, caseState a = caseState b → a = b
  decide

def columnsInCase {m : ℕ} (q : Board (Fin m) (Fin m)) (i : Fin m) (s : Fin 5) : Finset (Fin m) :=
  univ.filter fun j => q i j = caseState s

noncomputable def caseRowWord {m : ℕ} (q : Board (Fin m) (Fin m)) (i : Fin m) :
    List (Move (Fin m) (Fin m)) :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).flatMap fun s => caseWord s {i} (columnsInCase q i s)

private theorem execute_caseRowWord {m : ℕ} (q current : Board (Fin m) (Fin m)) (i r j : Fin m) :
    execute (caseRowWord q r) current i j =
      if i = r then runCases (q i j) (current i j) else current i j := by
  by_cases h : i = r
  · subst r
    simp [caseRowWord, execute_caseWord, columnsInCase, runCases, selectCase]
  · simp [caseRowWord, execute_caseWord, h]

private theorem caseRowWord_length {m : ℕ} (q : Board (Fin m) (Fin m)) (i : Fin m) :
    (caseRowWord q i).length ≤ 12 + 2 * m := by
  let cols := columnsInCase q i
  have hdis : (Set.univ : Set (Fin 5)).PairwiseDisjoint cols := by
    intro s _ t _ hst
    change Disjoint (cols s) (cols t)
    rw [Finset.disjoint_left]
    intro j hjs hjt
    have he : caseState s = caseState t :=
      ((mem_filter.mp hjs).2).symm.trans (mem_filter.mp hjt).2
    exact hst (caseState_injective he)
  have hsum : ∑ s : Fin 5, (cols s).card ≤ m := by
    have he := Finset.card_biUnion (s := (univ : Finset (Fin 5)))
      (t := cols) (by simpa using hdis)
    rw [← he]
    simpa using (univ.biUnion cols).card_le_univ
  change ∑ s : Fin 5, (columnsInCase q i s).card ≤ m at hsum
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
  change (cols 0).card + ((cols 1).card + ((cols 2).card + ((cols 3).card + (cols 4).card))) ≤ m at hsum
  simp [caseRowWord, caseWord_length, caseRowCost]
  dsimp [cols] at hsum
  omega

private theorem execute_cases_flatMap {m : ℕ} {K : Type*} [DecidableEq K]
    (indices : List K) (words : K → List (Move (Fin m) (Fin m))) (hn : indices.Nodup)
    (i j : Fin m) (key : K) (f : Orbit → Orbit) (q : Board (Fin m) (Fin m))
    (hword : ∀ k ∈ indices, ∀ q', execute (words k) q' i j = if key = k then f (q' i j) else q' i j) :
    execute (indices.flatMap words) q i j = if key ∈ indices then f (q i j) else q i j := by
  induction indices generalizing q with
  | nil => simp [execute]
  | cons k ks ih =>
    rw [List.flatMap_cons, execute_append,
      ih (List.nodup_cons.mp hn).2 _ (fun a ha => hword a (List.mem_cons_of_mem _ ha)),
      hword k (by simp)]
    by_cases hk : key = k
    · subst k
      simp [(List.nodup_cons.mp hn).1]
    · simp [hk]

/-- In the row-by-row construction, each column pays for at most one case
per row. The row turns cost at most twelve per row. -/
theorem flat_rows_upper {m : ℕ} (scramble : List (Move (Fin m) (Fin m))) :
    ∃ word : List (Move (Fin m) (Fin m)),
      execute word (execute scramble (fun _ _ => solved)) = (fun _ _ => solved) ∧
      word.length ≤ m * (2 * m + 12) := by
  let q := execute scramble (fun _ _ => solved)
  let word := (List.finRange m).flatMap (caseRowWord q)
  refine ⟨word, ?_, ?_⟩
  · funext i j
    have he := execute_cases_flatMap (List.finRange m) (caseRowWord q) (List.nodup_finRange m)
      i j i (runCases (q i j)) q (fun r _ q' => execute_caseRowWord q q' i r j)
    rw [ite_eq_left (List.mem_finRange i)] at he
    exact he.trans (fiveCases_solve (q i j) (execute_valid scramble _ (fun _ _ => rfl) i j))
  · rw [show word = (List.finRange m).flatMap (caseRowWord q) from rfl, List.length_flatMap]
    have h := List.sum_le_length_nsmul
      ((List.finRange m).map fun i => (caseRowWord q i).length) (2 * m + 12) (by
        intro n hn
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
        simpa [Nat.add_comm] using caseRowWord_length q i)
    simpa [nsmul_eq_mul] using h

private theorem solve_one_case : ∀ q : Orbit, valid q = true →
    q = solved ∨ ∃ s : Fin 5, q = caseState s ∧ caseAction s q = solved := by
  decide

/-- Using only singleton rectangles, each orbit requires at most one
state-specific word, of length at most six. -/
theorem flat_single_orbits_upper {m : ℕ} (scramble : List (Move (Fin m) (Fin m))) :
    ∃ word : List (Move (Fin m) (Fin m)),
      execute word (execute scramble (fun _ _ => solved)) = (fun _ _ => solved) ∧
      word.length ≤ 6 * m ^ 2 := by
  classical
  let q := execute scramble (fun _ _ => solved)
  have hvalid := execute_valid scramble (fun _ _ => solved) (fun _ _ => rfl)
  have hlocal (p : Fin m × Fin m) :
      ∃ (word : List (Move (Fin m) (Fin m))) (f : Orbit → Orbit),
        word.length ≤ 6 ∧ f (q p.1 p.2) = solved ∧
        ∀ (state : Board (Fin m) (Fin m)) i j,
          execute word state i j = if (i, j) = p then f (state i j) else state i j := by
    rcases solve_one_case (q p.1 p.2) (hvalid p.1 p.2) with hs | ⟨s, _, hs⟩
    · exact ⟨[], id, by simp, hs, fun state i j => by simp [execute]⟩
    · refine ⟨caseWord s {p.1} {p.2}, caseAction s, ?_, hs, ?_⟩
      · rw [caseWord_length]
        fin_cases s <;> simp [caseRowCost]
      · intro state i j
        simpa [Prod.ext_iff] using execute_caseWord s {p.1} {p.2} state i j
  choose words actions hlen hcorrect hgeo using hlocal
  let indices := (univ : Finset (Fin m × Fin m)).toList
  refine ⟨indices.flatMap words, ?_, ?_⟩
  · funext i j
    have he := execute_cases_flatMap indices words (univ : Finset (Fin m × Fin m)).nodup_toList
      i j (i, j) (actions (i, j)) q (fun p _ state => by
        rw [hgeo p state i j]
        by_cases hp : (i, j) = p <;> simp [hp])
    rw [ite_eq_left (by simp [indices])] at he
    exact he.trans (hcorrect (i, j))
  · rw [List.length_flatMap]
    have h := List.sum_le_length_nsmul (indices.map fun p => (words p).length) 6 (by
      intro n hn
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hn
      exact hlen p)
    simpa [indices, nsmul_eq_mul, Fintype.card_prod, pow_two, Nat.mul_comm] using h

/-- The five-state strip schedule gives the earlier leading coefficient
`2.5` for even flat boards. -/
theorem flat_five_asymptotic_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move (Fin m) (Fin m)),
      ∃ word : List (Move (Fin m) (Fin m)),
        execute word (execute scramble (fun _ _ => solved)) = (fun _ _ => solved) ∧
        (word.length : ℝ) ≤ (5 / 2 + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  filter_upwards [stageBudget_eventually 5 0 4 2 ε hε] with m hb
  intro scramble
  let q := execute scramble (fun _ _ => solved)
  let w := stripWidth (m : ℝ)
  have hvalid := execute_valid scramble (fun _ _ => solved) (fun _ _ => rfl)
  have hselect (i j : Fin m) : ∃ mask, executeSelected (caseStages m) mask (grid.cell q i j) = solved :=
    ⟨caseMask (q i j), select_cases m (q i j) (hvalid i j)⟩
  have hcost (s : RectangleStage (grid (I := Fin m) (J := Fin m))) (hs : s ∈ caseStages m) :
      s.fixed ≤ 0 ∧ s.rowCost ≤ 4 ∧ s.columnCost ≤ 2 := by
    have hstage (k : Fin 5) : (caseStage m k).fixed ≤ 0 ∧ (caseStage m k).rowCost ≤ 4 ∧
        (caseStage m k).columnCost ≤ 2 := by
      change 0 ≤ 0 ∧ caseRowCost k ≤ 4 ∧ 2 ≤ 2
      fin_cases k <;> decide
    simp only [caseStages, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact hstage _
  obtain ⟨word, hsolve, hlen⟩ := solve_of_universal (caseStages m) w hb.1 q
    (fun _ _ => solved) hselect 0 4 2 hcost
  have hsolve' : execute word q = (fun _ _ => solved) := funext fun i => funext fun j => hsolve i j
  refine ⟨word, hsolve', ?_⟩
  simp only [caseStages, List.length_cons, List.length_nil, zero_add] at hlen
  have hlen' : (word.length : ℝ) ≤
      5 * (((m / w : ℕ) : ℝ) + 1) * (2 * (m : ℝ) + 4 * (w : ℝ) * (2 : ℝ) ^ w) := by
    rw [mul_assoc]
    exact_mod_cast hlen
  have hb' : 5 * (((m / w : ℕ) : ℝ) + 1) * (2 * (m : ℝ) + 4 * (w : ℝ) * (2 : ℝ) ^ w) ≤
      (5 / 2 + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
    have h := hb.2
    norm_num at h
    simpa [w, mul_assoc] using h
  exact hlen'.trans hb'

end Rubik.Flat
