module

public import Rubik.FlatJointAsymptotics
public import Rubik.FlatFourChoiceStageSound
import all Rubik.FlatFourChoiceStageSound
import all Rubik.FlatTernaryGroupedMoves
import Mathlib.Tactic

/-! The canonical move word emitted from the packed strip records and the
inter-pass row selectors. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.Emit

open Finset
open Conjugated (parity)
open Rubik.Flat.FourChoice
open FourChoice.GroupedRAM
open Cube.StripEmission (runs)

def afterFlag (w k i : ℕ) (side : Bool) : Bool :=
  (stepAt (parity (i / w)) k).after.val.testBit side.toNat

def afterRows (m w k : ℕ) (side : Bool) : List (Fin m) :=
  (List.finRange m).filter fun i => afterFlag w k i.val side

def afterWord (m w k : ℕ) (side : Bool) : Sparse.Word m :=
  (afterRows m w k side).map fun i => .row i side

theorem afterWord_length (m w k : ℕ) (b : Bool) : (afterWord m w k b).length ≤ m := by
  simpa [afterWord, afterRows] using List.length_filter_le (fun i : Fin m => afterFlag w k i.val b) (List.finRange m)

theorem execute_afterWord {m : ℕ} (w k : ℕ) (b : Bool) (q : Board (Fin m) (Fin m)) :
    execute (afterWord m w k b) q =
      execute (rowWord b (univ.filter fun i : Fin m => afterFlag w k i.val b)) q := by
  let rows := (univ : Finset (Fin m)).filter fun i => afterFlag w k i.val b
  have h₁ : (afterRows m w k b).Nodup := (List.nodup_finRange _).filter _
  have h : (afterRows m w k b).Perm rows.toList :=
    (List.perm_ext_iff_of_nodup h₁ rows.nodup_toList).mpr (by intro i; simp [afterRows, rows])
  have hp := (Rubik.Flat.Ternary.GroupedRAM.execute_rowMoves_perm
    (h.map (fun i => (i, b))) q)
  simpa [afterWord, rowWord, rowMoves, List.map_map, Function.comp_def] using hp

noncomputable def phase {m : ℕ} (hm : 0 < m) {w : ℕ} (hw : 0 < w) (k : ℕ)
    (code : Fin m → Fin m → Fin 2097152) : Sparse.Word m :=
  StageRAM.stageMoves hm hw (symbols w k code) false ++
    afterWord m w k false ++ afterWord m w k true

theorem execute_phase {m : ℕ} (hm : 0 < m) {w : ℕ} (hw : 0 < w) (k : ℕ)
    (code : Fin m → Fin m → Fin 2097152) (q : Board (Fin m) (Fin m)) :
    execute (phase hm hw k code) q = execute (phaseWord w k code) q := by
  simp only [phase, phaseWord, execute_append, execute_afterWord, StageRAM.execute_stageMoves]
  rfl

noncomputable def route {m : ℕ} (hm : 0 < m) {w : ℕ} (hw : 0 < w)
    (code : Fin m → Fin m → Fin 2097152) : Sparse.Word m :=
  (List.range 21).flatMap fun k => phase hm hw k code

theorem execute_route {m : ℕ} (hm : 0 < m) {w : ℕ} (hw : 0 < w)
    (code : Fin m → Fin m → Fin 2097152) (q : Board (Fin m) (Fin m)) :
    execute (route hm hw code) q = execute (routeWord w code) q := by
  unfold route routeWord
  generalize List.range 21 = ks
  induction ks generalizing q with
  | nil => rfl
  | cons k ks ih => simp only [List.flatMap_cons, execute_append, execute_phase, ih]

theorem stage_length {m w L : ℕ} (hm : 0 < m) (hw : 0 < w) (hit : Fin m → Fin m → Fin 4)
    (h : ∀ t, ((univ : Finset (Fin m)).image
      (FourChoice.columnPattern hit (RectangleStage.stripRows m w t))).card ≤ L) :
    (StageRAM.stageMoves hm hw hit false).length ≤ (m / w + 2) * (m + 4 * w * L) := by
  have hstrip (t : ℕ) : (StageRAM.stripMoves hm hw hit false t).length ≤ m + 4 * w * L := by
    let l := StageRAM.layout m w t 0 0 0
    let keys := StageRAM.stripKeys (t := t) hw hit
    have hp := StageRAM.keys_perm (t := t) hw hit
    have hs := StageRAM.keys_sorted (t := t) hw hit
    have he := encode_passMoves (StageRAM.rowOrder (t := t) hw) hm false l keys
      (StageRAM.firstRow m w t) rfl rfl rfl (StageRAM.rowOrder_row hw)
    have hkeys : keys.length = m := hp.length_eq.trans (by simp [stripRecords])
    have hr := (virtual_runs_le (StageRAM.rowOrder (t := t) hw) hit keys hp hs).trans (h t)
    have hu := output_length_le l false keys
    rw [← he, List.length_map, hkeys] at hu
    have hrows : l.rows ≤ 2 * w := by
      change StageRAM.height m w t * 2 ≤ 2 * w
      have := StageRAM.height_le m w t
      omega
    apply hu.trans
    change m + 2 * l.rows * (runs m keys).length ≤ _
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hrows) hr
    apply Nat.add_le_add_left
    convert hmul using 1
    ring
  unfold StageRAM.stageMoves
  rw [List.length_flatMap]
  have hsum := List.sum_le_length_nsmul
      ((List.range (Sparse.oddStripCount m w)).map fun t =>
        (StageRAM.stripMoves hm hw hit false t).length) (m + 4 * w * L) (by
        intro a ha
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
        exact hstrip t)
  simp only [List.length_map, List.length_range, nsmul_eq_mul] at hsum
  exact hsum.trans (Nat.mul_le_mul_right _ (Sparse.oddStripCount_bounds m w).2)

theorem route_length {m t u : ℕ} (p : Portfolio t) (ht : 0 < t) (hu : 0 < u)
    (hm : 0 < m) (q : Input m) :
    (route hm (w := width t u) (by unfold width blockRows; positivity) (codes p ht u q)).length ≤
      moveBudget m t u := by
  have hw : 0 < width t u := by unfold width blockRows; positivity
  have hphase (k : ℕ) (hk : k < 21) :
      (phase hm hw k (codes p ht u q)).length ≤
        (m / width t u + 2) * (m + 4 * width t u * patternCap t u) + 2 * m := by
    have h := stage_length hm hw (symbols (width t u) k (codes p ht u q))
      (patterns_le p ht hu q ⟨k, hk⟩)
    have h₀ := afterWord_length m (width t u) k false
    have h₁ := afterWord_length m (width t u) k true
    simp only [phase, List.length_append]
    omega
  unfold route moveBudget
  rw [List.length_flatMap]
  have hsum := List.sum_le_length_nsmul ((List.range 21).map fun k =>
    (phase hm hw k (codes p ht u q)).length) _ (by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact hphase k (List.mem_range.mp hk))
  simp only [List.length_map, List.length_range, nsmul_eq_mul, Nat.cast_id] at hsum
  exact hsum

end Rubik.Flat.JointRouting.Emit
