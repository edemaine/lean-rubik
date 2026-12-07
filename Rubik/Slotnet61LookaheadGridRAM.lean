module

public import Rubik.Slotnet61LookaheadSubstripRAM
public import Rubik.Slotnet61GridAction
public import Rubik.Slotnet61LookaheadGridSelection
import all Rubik.Slotnet61GroupedOutput
import all Rubik.Slotnet61LookaheadPhysical
import all Rubik.Slotnet61LookaheadBudget
import all Rubik.Slotnet61Budget
import Mathlib.Tactic

/-! The sorted native grid has the action of the refined strip schedule. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.GridRAM

open Cslib.WordRAM Slotnet59 GridStep GridJobs GridEmitter StripEmission RunEmission OneTurnStrip

set_option linter.concreteInstances false

variable [BlockBudget]

def parameters (u : ℕ) : GridStep.Parameters where
  stage := refinedStageAt
  width i := blockWidth i u
  baseline i frame :=
    (SlotnetColumnFrame.framedStage_baseline_length (refinedStageAt i) frame).trans
      (Nat.add_le_add_right (refinedStage_limits i).1 _)
  runTemplate i _ := by
    have h := (refinedStage_limits i).2
    simp only [RunEmission.runTemplate, SlotnetColumnFrame.framedStage, List.length_append,
      undo_length, List.length_singleton]
    omega

noncomputable def groupsFor (l : Layout) (hd : l.active ≤ l.side) (mem : ℕ → ℕ) (i : Fin 61) (k : ℕ)
    (rows : List (Fin (l.side + 1))) : Groups l.side := by
  classical
  exact if h : ∃ b ∈ stripBlocks hd l.superWidth (blockWidth i l.unit) k, b.rows = rows then
    groups (rowInterval h.choose.fit) (keysFor l mem i k h.choose)
  else []

theorem groupsFor_eq (l : Layout) (hd : l.active ≤ l.side) (hu : 0 < l.unit)
    (mem : ℕ → ℕ) (i : Fin 61) (k : ℕ) (b : SubstripInterval l.side)
    (hb : b ∈ stripBlocks hd l.superWidth (blockWidth i l.unit) k) :
    groupsFor l hd mem i k b.rows = groups (rowInterval b.fit) (keysFor l mem i k b) := by
  let target := ∃ c ∈ stripBlocks hd l.superWidth (blockWidth i l.unit) k, c.rows = b.rows
  have h : target := ⟨b, hb, rfl⟩
  change (if h : target then groups (rowInterval h.choose.fit) (keysFor l mem i k h.choose) else []) = _
  rw [dite_eq_left h]
  have he := stripBlocks_rows_injective hd (width_positive i hu) h.choose_spec.1 hb h.choose_spec.2
  exact congrArg (fun c : SubstripInterval l.side => groups (rowInterval c.fit) (keysFor l mem i k c)) he

theorem stage_action (l : Layout) (hd : l.active ≤ l.side) (hm : 2 ≤ l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth) (i : Fin 61) (k : ℕ)
    (choiceAt : OneTurnStage → Fin (l.side + 1) → Fin (l.side + 1) → Bool)
    (mem : ℕ → ℕ)
    (hroute : ∀ r c : Fin l.side, r ≠ c → ∀ j : Fin 61,
      (mem (l.masks + (r.val * l.side + c.val))).testBit j.val =
        choiceAt (refinedStageAt j) c.succ r.succ) :
    let D := activeDepths l.side l.active
    let S := stripRowsWithin D l.superWidth k
    eval permutation ((stageJobsFor hd (parameters l.unit).width l.superWidth k i).flatMap (jobWord (parameters l.unit) l mem)) =
      eval permutation (emitStage i l.unit (depthList S) (depthList (D \ S))
        (choiceAt (refinedStageAt i))) := by
  let D := activeDepths l.side l.active
  let S := stripRowsWithin D l.superWidth k
  let choice := choiceAt (refinedStageAt i)
  let bs := stripBlocks hd l.superWidth (blockWidth i l.unit) k
  let G := groupsFor l hd mem i k
  let rs := depthList S
  let cs := depthList (D \ S)
  let cols := BlockRecords.outside l.side l.active l.superWidth k
  have hc : cols.map Fin.succ = cs := (outside_depths l.side l.active l.superWidth k).symm
  have hbrows : bs.map SubstripInterval.rows = RowChunks.chunks (blockWidth i l.unit) rs :=
    stripBlocks_rows hd hW _ _
  have hstrip (b : SubstripInterval l.side) (hb : b ∈ bs) (j : Fin b.height) :
      ((rowInterval b.fit j).val / l.superWidth) = k := by
    have hj : (rowInterval b.fit j).succ ∈ b.rows := by
      unfold SubstripInterval.rows intervalRows
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    exact (stripBlocks_member hd hW _ _ b hb _ hj).2
  have hpads : padWordFor (parameters l.unit) l i k = cs.map (refinedStageAt i).columnAt := by
    rw [← hc, padWordFor, List.map_map]
    rfl
  have hgroups (b : SubstripInterval l.side) (hb : b ∈ bs) :
      ColumnGroups (OneTurnStage.columnSetting b.rows choice) cs (G b.rows) ∧
        ∀ g ∈ G b.rows, g.2 ≠ [] := by
    have hG : G b.rows = groups (rowInterval b.fit) (keysFor l mem i k b) := groupsFor_eq l hd hu mem i k b hb
    rw [hG, ← hc]
    have he : allRows (rowInterval b.fit) = b.rows := (intervalRows_eq b.fit).symm
    rw [← he]
    obtain ⟨hperm, hsort⟩ := keysFor_spec l mem i k b
    have hrecords := BlockRecords.fromMasks (rowInterval b.fit) choice i mem
      (fun j => rfl) (hstrip b hb) (fun r c hne => hroute r c hne i) (keysFor l mem i k b) hperm
    exact groups_spec (by omega) (rowInterval b.fit) cols choice _ hrecords hsort
  have hone (b : SubstripInterval l.side) (hb : b ∈ bs) (j : ℕ) :
      eval permutation (blockWordFor (parameters l.unit) l i k j b mem) =
      eval permutation (groupedStripWord (SlotnetColumnFrame.framedStage (refinedStageAt i) j) b.rows (G b.rows)) := by
    have he : G b.rows = groups (rowInterval b.fit) (keysFor l mem i k b) :=
      groupsFor_eq l hd hu mem i k b hb
    have hall : allRows (rowInterval b.fit) = b.rows := (intervalRows_eq b.fit).symm
    obtain ⟨hperm, hsort⟩ := keysFor_spec l mem i k b
    rw [he, ← hall]
    let rows := rowInterval b.fit
    let stage := SlotnetColumnFrame.framedStage (refinedStageAt i) j
    have hshape := SlotnetColumnFrame.framedStage_shape (refinedStageAt i) j
      (OneTurnStage.Projection.checked_depths _ (refinedSchedule.checked _ (refinedStageAt_mem i)))
    have hcols : List.Disjoint (allRows rows) (cols.map Fin.succ) := by
      rw [hall, hc]
      intro r hr hrcol
      refine (OneTurnSchedule.disjoint_depths S (D \ S) Finset.disjoint_sdiff) (?_ : r ∈ rs) hrcol
      have hb' : b.rows ∈ RowChunks.chunks (blockWidth i l.unit) rs := by
        rw [← hbrows]
        exact List.mem_map_of_mem hb
      exact (RowChunks.mem_chunks _ _ _ hb').1.subset hr
    have hrecords := BlockRecords.fromMasks rows choice i mem (fun _ => rfl) (hstrip b hb)
      (fun r c hne => hroute r c hne i) _ hperm
    change eval permutation (blockMoves rows stage (keysFor l mem i k b)) = _
    rw [blockMoves_eval]
    exact stripMoves_eval hm rows cols stage hshape hcols
      (refinedSchedule.idle _ (refinedStageAt_mem i)).2 choice _ hrecords hsort
  have hfinished (xs : List (SubstripInterval l.side)) (hx : ∀ x ∈ xs, x ∈ bs) (j : ℕ) :
      eval permutation ((xs.zipIdx j).flatMap fun (b, n) => blockWordFor (parameters l.unit) l i k n b mem) =
      eval permutation (groupedFramedBlocks (refinedStageAt i) G j (xs.map SubstripInterval.rows)) := by
    induction xs generalizing j with
    | nil => rfl
    | cons b xs ih =>
      simp only [List.zipIdx_cons, List.flatMap_cons, List.map_cons, groupedFramedBlocks, eval_append]
      rw [hone _ (hx b List.mem_cons_self), ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))]
  have hpad (n : ℕ) : (List.replicate n (⟨k, i, .pad⟩ : Job l.side)).flatMap (jobWord (parameters l.unit) l mem) =
      (List.replicate n (cs.map (refinedStageAt i).columnAt)).flatten := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, List.flatMap_cons, List.flatten_cons, jobWord, hpads, ih]
  have he := hfinished bs (fun _ h => h) 0
  have hN : bs.length = (RowChunks.chunks (blockWidth i l.unit) rs).length := by
    simpa only [List.length_map] using congrArg List.length hbrows
  change eval permutation (((bs.zipIdx.map fun (b, n) => (⟨k, i, .block b n⟩ : Job l.side)) ++
    List.replicate (OneTurnStage.padding bs.length) (⟨k, i, .pad⟩ : Job l.side)).flatMap
      (jobWord (parameters l.unit) l mem)) = _
  simp only [List.flatMap_append, List.flatMap_map, eval_append]
  change eval permutation ((List.replicate (OneTurnStage.padding bs.length) (⟨k, i, .pad⟩ : Job l.side)).flatMap
      (jobWord (parameters l.unit) l mem)) * eval permutation
        (bs.zipIdx.flatMap fun (b, n) => blockWordFor (parameters l.unit) l i k n b mem) = _
  rw [he, hpad, hbrows, hN]
  have hG (a : List (Fin (l.side + 1))) (ha : a ∈ RowChunks.chunks (blockWidth i l.unit) rs) :
      ColumnGroups (OneTurnStage.columnSetting a choice) cs (G a) ∧ ∀ g ∈ G a, g.2 ≠ [] := by
    rw [← hbrows] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hgroups b hb
  let blocks := RowChunks.chunks (blockWidth i l.unit) rs
  let t := refinedStageAt i
  let patterns := fun b => (G b).map Prod.fst
  have hGact := (groupedFramedBlocks_spec t cs choice G 0 blocks (depthList_nodup _) hG 0).1
  have hact := OneTurnStage.substripWord_action hm t
    (refinedSchedule.checked _ (refinedStageAt_mem i)) (refined_column_form _ (refinedStageAt_mem i))
    (refinedSchedule.idle _ (refinedStageAt_mem i)) rs cs (depthList_nodup _) (depthList_nodup _)
    (depthList_nonzero _) (depthList_nonzero _) (OneTurnSchedule.disjoint_depths _ _ Finset.disjoint_sdiff)
    choice patterns blocks (RowChunks.chunks_flatten _ (width_positive i hu) rs)
    (fun b hb => (RowChunks.mem_chunks _ _ _ hb).1.nodup (depthList_nodup _))
    (by
      intro b hb c hcol
      have hGb := (hG b hb).1
      obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.mp (hGb.covers.mem_iff.mpr hcol)
      exact (hGb.same g hg c hcg).symm ▸ List.mem_map_of_mem hg)
  rw [emitStage_action hm i hu rs cs (depthList_nodup _) (depthList_nodup _)
    (depthList_nonzero _) (depthList_nonzero _) (OneTurnSchedule.disjoint_depths _ _ Finset.disjoint_sdiff)]
  rw [← hact, OneTurnStage.substripWord, eval_append]
  rw [hGact]

open Finset

def stageMoveBound {m : ℕ} (i : Fin 61) (u : ℕ) (rows cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) : ℕ :=
  let bs := RowChunks.chunks (blockWidth i u) rows
  (bs.length + OneTurnStage.padding bs.length) * cols.length + 404 * (rows.length + bs.length) +
    208 * (rows.length * 2 ^ (BlockBudget.bits * u) + overweightCost i u cols choice bs)

theorem stage_fixed_length_of {m : ℕ} (i : Fin 61) {u : ℕ} (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (hc : cols.length ≤ m)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (len extra : ℕ)
    (hbound : len ≤ stageMoveBound i u rows cols choice + extra *
      (RowChunks.chunks (blockWidth i u) rows).length) :
    (len : ℝ) ≤
      rows.length * ((m : ℝ) / blockWidth i u + 808 + 208 * (2 : ℝ) ^ (BlockBudget.bits * u) + extra) +
      (4 * m + 404 + extra) + 208 * overweightCost i u cols choice (RowChunks.chunks (blockWidth i u) rows) := by
  let bs := RowChunks.chunks (blockWidth i u) rows
  have he : bs.length = rows.length / blockWidth i u + 1 := RowChunks.chunks_length _ _
  have hp : 0 < (blockWidth i u : ℝ) := by exact_mod_cast width_positive i hu
  have hd : ((rows.length / blockWidth i u : ℕ) : ℝ) ≤ (rows.length : ℝ) / blockWidth i u :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast Nat.div_mul_le_self rows.length (blockWidth i u))
  have hpad : (OneTurnStage.padding bs.length : ℝ) ≤ 3 := by
    exact_mod_cast (show OneTurnStage.padding bs.length ≤ 3 from
      Nat.le_of_lt_succ (OneTurnStage.padding_lt _))
  have hcount : (bs.length : ℝ) + OneTurnStage.padding bs.length ≤
      (rows.length : ℝ) / blockWidth i u + 4 := by
    nth_rw 1 [he]
    push_cast
    linarith
  have hblocks : (bs.length : ℝ) ≤ rows.length + 1 := by
    rw [he]
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_self rows.length (blockWidth i u)) 1
  have hcols : (cols.length : ℝ) ≤ m := by exact_mod_cast hc
  calc
    _ ≤ ((bs.length : ℝ) + OneTurnStage.padding bs.length) * cols.length +
        404 * (rows.length + (bs.length : ℝ)) +
        208 * (rows.length * (2 : ℝ) ^ (BlockBudget.bits * u) + overweightCost i u cols choice bs) + extra * bs.length := by
      simpa only [stageMoveBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
        (Nat.cast_le.mpr hbound : (_ : ℝ) ≤ _)
    _ ≤ ((rows.length : ℝ) / blockWidth i u + 4) * m +
        404 * (rows.length + (rows.length + 1)) +
        208 * (rows.length * (2 : ℝ) ^ (BlockBudget.bits * u) + overweightCost i u cols choice bs) + extra * (rows.length + 1) := by gcongr
    _ = _ := by ring

/-- A stage implementation with a fixed additional cost per block keeps the
same leading grid coefficient. -/
theorem grid_length_of_stage_lengths {m u W : ℕ} (hu : 0 < u) (hW : 0 < W)
    (D : Finset (Fin m)) (p : Fin m → EvenWires)
    (choiceAt : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (size : ℕ → Fin 61 → ℕ) (extra : ℕ)
    (hsize : ∀ k < m / W + 1, ∀ i : Fin 61,
      let S := stripRowsWithin D W k
      let rs := depthList S
      let cs := depthList (D \ S)
      let f := choiceAt (refinedStageAt i)
      size k i ≤ stageMoveBound i u rs cs f + extra * (RowChunks.chunks (blockWidth i u) rs).length)
    (hOver : (gridOverweight u W D (choiceAt) : ℝ) ≤
      61 * m ^ 2 * (72057594037927935 / 72057594037927936 : ℝ) ^ u) :
    ((sampleRows p).length : ℝ) +
      ((((List.range (m / W + 1)).map fun k => ((List.finRange 61).map (size k)).sum).sum : ℕ) : ℝ) ≤
        gridBudget m u W + 122 * extra * (m + 1) := by
  let ks := List.range (m / W + 1)
  let rs (k : ℕ) := depthList (stripRowsWithin D W k)
  let cs (k : ℕ) := depthList (D \ stripRowsWithin D W k)
  let f := choiceAt
  let c : ℝ := ((widthScore : ℝ)) * ((m : ℝ) / (BlockBudget.bits * u)) + 61 * (808 + 208 * (2 : ℝ) ^ (BlockBudget.bits * u))
  let d : ℝ := 61 * (4 * m + 404)
  let delta : ℝ := 61 * extra
  have hk (k : ℕ) (hm : k ∈ ks) : ((((List.finRange 61).map (size k)).sum : ℕ) : ℝ) ≤
      (rs k).length * (c + delta) + (d + delta) + 208 * stripOverweight u (rs k) (cs k) f := by
    have hc : (cs k).length ≤ m := by
      simp only [cs, depthList, List.length_map, length_sort]
      exact (card_le_univ _).trans_eq (Fintype.card_fin m)
    simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    calc
      _ ≤ ∑ i : Fin 61, ((rs k).length * ((m : ℝ) / blockWidth i u + 808 + 208 * (2 : ℝ) ^ (BlockBudget.bits * u) + extra) +
          (4 * m + 404 + extra) + 208 * overweightCost i u (cs k) (f (refinedStageAt i))
            (RowChunks.chunks (blockWidth i u) (rs k))) :=
        sum_le_sum (fun i _ => stage_fixed_length_of i hu (rs k) (cs k) hc _ _ extra (hsize k (List.mem_range.mp hm) i))
      _ = _ := by
        simp only [← add_assoc, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat, stripOverweight, Nat.cast_sum]
        rw [Lookahead.column_rate_sum _ hu]
        unfold c d delta
        ring
  have hrow : (ks.map fun k => (rs k).length).sum = D.card := by
    simpa only [partitionStrips, List.map_map, Function.comp_def, ks, rs] using partition_row_count (W := W) D
  have hcol : (ks.length : ℝ) ≤ (m : ℝ) / W + 1 := by
    simp only [ks, List.length_range, Nat.cast_add, Nat.cast_one, add_le_add_iff_right]
    exact (le_div_iff₀ (by exact_mod_cast hW : 0 < (W : ℝ))).mpr (by exact_mod_cast Nat.div_mul_le_self m W)
  have hks : (ks.length : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (show ks.length ≤ m + 1 by rw [List.length_range]; exact Nat.add_le_add_right (Nat.div_le_self ..) 1)
  have hD : (D.card : ℝ) ≤ m := by exact_mod_cast (card_le_univ D |>.trans_eq (Fintype.card_fin m))
  have hdelta : 0 ≤ delta := by unfold delta; positivity
  have hc : 0 ≤ c := by have := widthScore_nonneg; unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hs := Slotnet61.sum_map_le_of_mem ks (fun k => ((((List.finRange 61).map (size k)).sum : ℕ) : ℝ))
    (fun k => (rs k).length * (c + delta) + (d + delta) + 208 * stripOverweight u (rs k) (cs k) f) hk
  have hs' : (ks.map fun k => (rs k).length * (c + delta) + (d + delta) + 208 * stripOverweight u (rs k) (cs k) f).sum =
      D.card * c + ks.length * d + 208 * gridOverweight u W D f + (D.card + ks.length) * delta := by
    rw [List.sum_map_add, Slotnet61.list_sum_affine, hrow, List.sum_map_mul_left, gridOverweight, Nat.cast_list_sum]
    simp only [partitionStrips, ks, rs, cs, List.map_map, Function.comp_def]
    ring
  rw [hs'] at hs
  have hsample : ((sampleRows p).length : ℝ) ≤ m * sampleWordBound := by exact_mod_cast sampleRows_length_le p
  have hmain : (ks.map fun k => ((((List.finRange 61).map (size k)).sum : ℕ) : ℝ)).sum ≤
      m * c + ((m : ℝ) / W + 1) * d + 208 * (61 * m ^ 2 * (72057594037927935 / 72057594037927936 : ℝ) ^ u) + ((m : ℝ) + (m + 1)) * delta :=
    hs.trans (by gcongr)
  rw [Nat.cast_list_sum, List.map_map]
  refine (add_le_add hsample hmain).trans ?_
  have hslack : ((m : ℝ) + (m + 1)) * delta ≤ 2 * (m + 1) * delta :=
    mul_le_mul_of_nonneg_right (by linarith) hdelta
  calc
    _ ≤ m * sampleWordBound +
        (m * c + ((m : ℝ) / W + 1) * d + 208 * (61 * m ^ 2 * (72057594037927935 / 72057594037927936 : ℝ) ^ u) +
          2 * (m + 1) * delta) := by gcongr
    _ = _ := by unfold gridBudget c d delta; ring

theorem stage_length (l : Layout) (hd : l.active ≤ l.side) (hm : 0 < l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth) (i : Fin 61) (k : ℕ)
    (choiceAt : OneTurnStage → Fin (l.side + 1) → Fin (l.side + 1) → Bool)
    (mem : ℕ → ℕ)
    (hroute : ∀ r c : Fin l.side, r ≠ c → ∀ j : Fin 61,
      (mem (l.masks + (r.val * l.side + c.val))).testBit j.val =
        choiceAt (refinedStageAt j) c.succ r.succ) :
    let D := activeDepths l.side l.active
    let S := stripRowsWithin D l.superWidth k
    let rs := depthList S
    let cs := depthList (D \ S)
    let choice := choiceAt (refinedStageAt i)
    ((stageJobsFor hd (parameters l.unit).width l.superWidth k i).flatMap (jobWord (parameters l.unit) l mem)).length ≤
      stageMoveBound i l.unit rs cs choice + 104 * (RowChunks.chunks (blockWidth i l.unit) rs).length := by
  let D := activeDepths l.side l.active
  let S := stripRowsWithin D l.superWidth k
  let rs := depthList S
  let cs := depthList (D \ S)
  let cols := BlockRecords.outside l.side l.active l.superWidth k
  let bs := stripBlocks hd l.superWidth (blockWidth i l.unit) k
  let choice := choiceAt (refinedStageAt i)
  let Z := 2 ^ (BlockBudget.bits * l.unit)
  let H (b : SubstripInterval l.side) := (heavies i l.unit b.rows cs choice).length
  have hcols : cols.map Fin.succ = cs := (outside_depths l.side l.active l.superWidth k).symm
  have hrows : bs.map SubstripInterval.rows = RowChunks.chunks (blockWidth i l.unit) rs :=
    stripBlocks_rows hd hW _ _
  have hc : cols.length = cs.length := by rw [← hcols, List.length_map]
  have hblock (b : SubstripInterval l.side) (hb : b ∈ bs) (j : ℕ) :
      (blockWordFor (parameters l.unit) l i k j b mem).length ≤
        cs.length + 404 * (b.height + 1) + 208 * (b.height * Z + b.height * H b) + 104 := by
    let rows := rowInterval b.fit
    let t := SlotnetColumnFrame.framedStage (refinedStageAt i) j
    let keys := keysFor l mem i k b
    have hs : ∀ r : Fin b.height, (rows r).val / l.superWidth = k := by
      intro r
      have he : (rows r).succ ∈ b.rows := List.mem_ofFn.mpr ⟨r, rfl⟩
      exact (stripBlocks_member hd hW _ _ b hb _ he).2
    obtain ⟨hp, hsorted⟩ := keysFor_spec l mem i k b
    have he := BlockRecords.fromMasks rows choice i mem (fun _ => rfl)
      hs (fun r c hne => hroute r c hne i) keys hp
    have hwidth : b.height ≤ blockWidth i l.unit := by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      exact min_le_left ..
    have hh := SubstripRAM.block_length hm rows cols i j hwidth choice keys he hsorted
    have hall : allRows rows = b.rows := (intervalRows_eq b.fit).symm
    change (blockMoves rows t keys).length ≤ _
    rw [hall, hcols, hc] at hh
    simpa only [Z, H] using hh
  have hsum (xs : List (SubstripInterval l.side)) (hb : ∀ b ∈ xs, b ∈ bs) (j : ℕ) :
      ((xs.zipIdx j).flatMap fun (b, n) => blockWordFor (parameters l.unit) l i k n b mem).length ≤
        xs.length * cs.length + 404 * ((xs.map SubstripInterval.height).sum + xs.length) +
        208 * ((xs.map SubstripInterval.height).sum * Z + (xs.map fun b => b.height * H b).sum) + 104 * xs.length := by
    induction xs generalizing j with
    | nil => simp
    | cons b xs ih =>
      simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      exact (Nat.add_le_add (hblock b (hb b List.mem_cons_self) j)
        (ih (fun b h => hb b (List.mem_cons_of_mem _ h)) (j + 1))).trans_eq (by ring)
  have hpad (n : ℕ) : ((List.replicate n (⟨k, i, .pad⟩ : Job l.side)).flatMap (jobWord (parameters l.unit) l mem)).length = n * cs.length := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ, List.flatMap_cons, List.length_append, jobWord, padWordFor, List.length_map, ih]
      change cols.length + n * cs.length = _
      rw [hc]
      ring
  have hh : (bs.map SubstripInterval.height).sum = rs.length := by
    rw [stripBlocks_height_sum hd hW (width_positive i hu)]
    change _ = (depthList (stripRowsWithin (activeDepths l.side l.active) l.superWidth k)).length
    rw [strip_interval hd hW, intervalRows_length]
  have hH : (bs.map fun b => b.height * H b).sum = overweightCost i l.unit cs choice
      (RowChunks.chunks (blockWidth i l.unit) rs) := by
    rw [← hrows]
    simp only [overweightCost, List.map_map, Function.comp_def, SubstripInterval.rows, intervalRows_length, H]
  have hlen : bs.length = (RowChunks.chunks (blockWidth i l.unit) rs).length := by
    simpa only [List.length_map] using congrArg List.length hrows
  have h := hsum bs (fun _ hb => hb) 0
  rw [hh, hH] at h
  change (((bs.zipIdx.map fun (b, n) => (⟨k, i, .block b n⟩ : Job l.side)) ++
    List.replicate (OneTurnStage.padding bs.length) (⟨k, i, .pad⟩ : Job l.side)).flatMap
      (jobWord (parameters l.unit) l mem)).length ≤ _
  rw [List.flatMap_append, List.length_append, hpad]
  simp only [List.flatMap_map, jobWord]
  change _ ≤ stageMoveBound i l.unit rs cs choice + 104 * (RowChunks.chunks (blockWidth i l.unit) rs).length
  exact (Nat.add_le_add_right h (OneTurnStage.padding bs.length * cs.length)).trans_eq (by
    unfold stageMoveBound
    simp only [hlen]
    dsimp only [Z]
    ring)

theorem grid_length (l : Layout) (hd : l.active ≤ l.side) (hm : 0 < l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth) (scramble : List (Move l.side))
    (alphabet : Fin IntegerScores.letters → EvenWires) (sample : Fin l.side → Fin IntegerScores.letters)
    (mem : ℕ → ℕ)
    (policy : RoutingPolicy)
    (hroute : ∀ r c : Fin l.side, r ≠ c → ∀ i : Fin 61,
      (mem (l.masks + (r.val * l.side + c.val))).testBit i.val =
        (choicesFor policy (scramble ++ sampleRows (alphabet ∘ sample))) (refinedStageAt i) c.succ r.succ)
    (hOver : (gridOverweight l.unit l.superWidth (activeDepths l.side l.active)
      ((choicesFor policy (scramble ++ sampleRows (alphabet ∘ sample)))) : ℝ) ≤
      61 * l.side ^ 2 * (72057594037927935 / 72057594037927936 : ℝ) ^ l.unit) :
    ((sampleRows (alphabet ∘ sample)).length : ℝ) +
      (((jobsFor hd (parameters l.unit).width l.superWidth).flatMap (jobWord (parameters l.unit) l mem)).length : ℝ) ≤
        gridBudget l.side l.unit l.superWidth + 12688 * (l.side + 1) := by
  let size (k : ℕ) (i : Fin 61) := ((stageJobsFor hd (parameters l.unit).width l.superWidth k i).flatMap (jobWord (parameters l.unit) l mem)).length
  have hl := grid_length_of_stage_lengths hu hW (activeDepths l.side l.active) (alphabet ∘ sample) (choicesFor policy (scramble ++ sampleRows (alphabet ∘ sample))) size 104
    (fun k _ i => stage_length l hd hm hu hW i k (choicesFor policy (scramble ++ sampleRows (alphabet ∘ sample))) mem hroute) hOver
  simpa only [jobsFor, List.flatMap_assoc, List.length_flatMap, List.map_map, Function.comp_def, size, Nat.cast_ofNat,
    show (122 : ℝ) * 104 = 12688 by norm_num] using hl

theorem grid_action (l : Layout) (hd : l.active ≤ l.side) (hm : 2 ≤ l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth)
    (choice : OneTurnStage → Fin (l.side + 1) → Fin (l.side + 1) → Bool) (mem : ℕ → ℕ)
    (hroute : ∀ r c : Fin l.side, r ≠ c → ∀ i : Fin 61,
      (mem (l.masks + (r.val * l.side + c.val))).testBit i.val =
        choice (refinedStageAt i) c.succ r.succ) :
    eval permutation ((jobsFor hd (parameters l.unit).width l.superWidth).flatMap
      (jobWord (parameters l.unit) l mem)) =
      eval permutation (emitGrid l.unit l.superWidth (activeDepths l.side l.active) choice) := by
  unfold jobsFor emitGrid partitionStrips
  rw [List.flatMap_assoc, List.flatMap_map]
  apply OneTurnSchedule.eval_flatMap_congr
  intro k _
  let D := activeDepths l.side l.active
  let S := stripRowsWithin D l.superWidth k
  change _ = eval permutation (emitStrip l.unit (depthList S) (depthList (D \ S)) choice)
  unfold emitStrip
  rw [List.flatMap_assoc, refinedStages, List.ofFn_eq_map, List.flatMap_map]
  apply OneTurnSchedule.eval_flatMap_congr
  intro i _
  simpa only [Function.comp_def, refinedStageNumber_refinedStageAt] using
    stage_action l hd hm hu hW i k choice mem hroute

def code : Code .standard 100 := GridHeaders.codeFor (parameters 0)

theorem code_eq (u : ℕ) : code = GridHeaders.codeFor (parameters u) := rfl

def time (l : Layout) (hd : l.active ≤ l.side) : ℕ :=
  GridEmitter.remainingTimeFor (parameters l.unit).width 0
    (jobsFor hd (parameters l.unit).width l.superWidth) + 2

theorem time_le (l : Layout) (hd : l.active ≤ l.side) (hu : 0 < l.unit) (hW : 0 < l.superWidth) :
    time l hd ≤ gridSortTimeFor (parameters l.unit).width l.superWidth (activeDepths l.side l.active) +
      1525000 * (l.side + 1) ^ 2 + 2 := by
  unfold time GridEmitter.remainingTimeFor
  rw [List.drop_zero]
  exact Nat.add_le_add_right (time_sum_leFor hd _ (fun i => width_positive i hu) hW) _

/-- Run the lookahead emission code on a route grid and its job headers. -/
theorem exec {w base desc : ℕ} (l : Layout) (hd : l.active ≤ l.side) (hm : 2 ≤ l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth) (x : Data 100)
    (choice : OneTurnStage → Fin (l.side + 1) → Fin (l.side + 1) → Bool) :
    let cfg := parameters l.unit
    let js := jobsFor hd cfg.width l.superWidth
    SpaceFor cfg w l base desc js.length (time l hd - 2) →
    x.regs cursor = desc → x.regs limit = desc + js.length * GridHeaders.registers.length →
    x.regs GridStep.one = 1 → x.regs output = base →
    (∀ k : Fin js.length, Block.HoldsList (desc + k.val * GridHeaders.registers.length)
      ((GridHeaders.fieldsFor cfg l (js.get k)).map Prod.snd) x.mem) →
    (∀ a, l.masks ≤ a → a < l.masks + l.side * l.side → Fits w (x.mem a)) →
    (∀ r c : Fin l.side, r ≠ c → ∀ i : Fin 61,
      (x.mem (l.masks + (r.val * l.side + c.val))).testBit i.val =
        choice (refinedStageAt i) c.succ r.succ) →
    ∃ y word, ExecWithin w code x y (time l hd) ∧
      Block.HoldsList base (word.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs output = base + word.length ∧ word = js.flatMap (jobWord cfg l x.mem) ∧
      eval permutation word =
        eval permutation (emitGrid l.unit l.superWidth (activeDepths l.side l.active) choice) ∧
      ∀ a < l.temp, y.mem a = x.mem a := by
  intro cfg js hspace hc hn h₁ hout headers hroutes hchoice
  have hs : SpaceFor cfg w l base desc js.length (GridEmitter.remainingTimeFor cfg.width 0 js) := by
    simpa only [time, cfg, js, Nat.add_sub_cancel] using hspace
  obtain ⟨y, hy, hw, hout', _, hf⟩ := GridEmitter.execFor cfg l js x (by omega) hd hs
    (fun _ hj b frame ht => block_height_leFor hd cfg.width l.superWidth hj ht)
    hc hn h₁ hout headers hroutes
  exact ⟨y, _, hy, hw, hout', rfl, grid_action l hd hm hu hW choice x.mem hchoice, hf⟩

end Rubik.Cube.Slotnet61.Lookahead.GridRAM
