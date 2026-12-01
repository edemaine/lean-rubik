module

public import Rubik.Slotnet61GridEmitter
public import Rubik.Slotnet61GroupedOutput
import Mathlib.Tactic

/-! Identify the native emission schedule with the cube action of the
strip plan used in the move bound. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridEmitter

open Slotnet59 GridStep GridJobs StripEmission RunEmission OneTurnStrip

def keysFor (l : Layout) (mem : ℕ → ℕ) (i : Fin 61) (k : ℕ) (b : SubstripInterval l.side) : List ℕ :=
  SubstripRAM.sortedKeys (m := l.side) (h := b.height) l.active l.superWidth k (l.masks + b.first * l.side) i.val mem

theorem keysFor_spec (l : Layout) (mem : ℕ → ℕ) (i : Fin 61) (k : ℕ) (b : SubstripInterval l.side) :
    let f := StripRecordsRAM.hit (rows := b.height) (cols := l.side) mem (l.masks + b.first * l.side) i.val
    (keysFor l mem i k b).Perm ((BlockRecords.outside l.side l.active l.superWidth k).map (stripRecord f)) ∧
      (keysFor l mem i k b).Pairwise (· < ·) := by
  let f := StripRecordsRAM.hit (rows := b.height) (cols := l.side) mem (l.masks + b.first * l.side) i.val
  let xs := (BlockRecords.outside l.side l.active l.superWidth k).map (stripRecord f)
  have hp : (keysFor l mem i k b).Perm xs := List.mergeSort_perm _ _
  have hinj : Function.Injective (stripRecord f) := by
    intro a b hij
    apply Fin.ext
    rw [← stripRecord_column f a, ← stripRecord_column f b, hij]
  have hnd : (keysFor l mem i k b).Nodup := hp.nodup_iff.mpr
    (((List.nodup_finRange _).filter _).map hinj)
  have hsorted : (keysFor l mem i k b).Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ xs
  refine ⟨hp, ?_⟩
  generalize keysFor l mem i k b = ys at hnd hsorted ⊢
  induction ys with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    obtain ⟨hn, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hs, hsorted'⟩ := List.pairwise_cons.mp hsorted
    exact List.pairwise_cons.mpr ⟨fun c hc => lt_of_le_of_ne (hs c hc) (fun he => hn (he.symm ▸ hc)), ih hnd' hsorted'⟩

noncomputable def groupsFor (l : Layout) (hd : l.active ≤ l.side) (mem : ℕ → ℕ) (i : Fin 61) (k : ℕ)
    (rows : List (Fin (l.side + 1))) : Groups l.side := by
  classical
  exact if h : ∃ b ∈ stripBlocks hd l.superWidth (substripWidth i l.unit) k, b.rows = rows then
    groups (rowInterval h.choose.fit) (keysFor l mem i k h.choose)
  else []

theorem groupsFor_eq (l : Layout) (hd : l.active ≤ l.side) (hu : 0 < l.unit)
    (mem : ℕ → ℕ) (i : Fin 61) (k : ℕ) (b : SubstripInterval l.side)
    (hb : b ∈ stripBlocks hd l.superWidth (substripWidth i l.unit) k) :
    groupsFor l hd mem i k b.rows = groups (rowInterval b.fit) (keysFor l mem i k b) := by
  let target := ∃ c ∈ stripBlocks hd l.superWidth (substripWidth i l.unit) k, c.rows = b.rows
  have h : target := ⟨b, hb, rfl⟩
  change (if h : target then groups (rowInterval h.choose.fit) (keysFor l mem i k h.choose) else []) = _
  rw [dite_eq_left h]
  have he := stripBlocks_rows_injective hd (substripWidth_pos i hu) h.choose_spec.1 hb h.choose_spec.2
  exact congrArg (fun c : SubstripInterval l.side => groups (rowInterval c.fit) (keysFor l mem i k c)) he

theorem stage_action (l : Layout) (hd : l.active ≤ l.side) (hm : 2 ≤ l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth) (i : Fin 61) (k : ℕ)
    (scramble : List (Move l.side))
    (alphabet : Fin IntegerScores.letters → EvenWires) (sample : Fin l.side → Fin IntegerScores.letters)
    (mem : ℕ → ℕ)
    (hroute : ∀ r c : Fin l.side, r ≠ c → ∀ j : Fin 61,
      (mem (l.masks + (r.val * l.side + c.val))).testBit j.val =
        choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt j) c.succ r.succ) :
    let D := activeDepths l.side l.active
    let S := stripRowsWithin D l.superWidth k
    eval permutation ((stageJobs hd l.unit l.superWidth k i).flatMap (wordFor l mem)) =
      eval permutation (compileStage i l.unit (depthList S) (depthList (D \ S))
        (choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt i))) := by
  let D := activeDepths l.side l.active
  let S := stripRowsWithin D l.superWidth k
  let choice := choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt i)
  let bs := stripBlocks hd l.superWidth (substripWidth i l.unit) k
  let G := groupsFor l hd mem i k
  let rs := depthList S
  let cs := depthList (D \ S)
  let cols := BlockRecords.outside l.side l.active l.superWidth k
  have hc : cols.map Fin.succ = cs := (outside_depths l.side l.active l.superWidth k).symm
  have hbrows : bs.map SubstripInterval.rows = RowChunks.chunks (substripWidth i l.unit) rs :=
    stripBlocks_rows hd hW _ _
  have hstrip (b : SubstripInterval l.side) (hb : b ∈ bs) (j : Fin b.height) :
      ((rowInterval b.fit j).val / l.superWidth) = k := by
    have hj : (rowInterval b.fit j).succ ∈ b.rows := by
      unfold SubstripInterval.rows intervalRows
      exact List.mem_ofFn.mpr ⟨j, rfl⟩
    exact (stripBlocks_member hd hW _ _ b hb _ hj).2
  have hpads : padWord l i k = cs.map (stageAt i).columnAt := by
    rw [← hc, padWord, List.map_map]
    rfl
  have hgroups (b : SubstripInterval l.side) (hb : b ∈ bs) :
      ColumnGroups (OneTurnStage.columnSetting b.rows choice) cs (G b.rows) ∧
        ∀ g ∈ G b.rows, g.2 ≠ [] := by
    have hG : G b.rows = groups (rowInterval b.fit) (keysFor l mem i k b) := groupsFor_eq l hd hu mem i k b hb
    rw [hG, ← hc]
    have he : allRows (rowInterval b.fit) = b.rows := (intervalRows_eq b.fit).symm
    rw [← he]
    obtain ⟨hperm, hsort⟩ := keysFor_spec l mem i k b
    have hrecords := BlockRecords.fromRouteMasks (rowInterval b.fit) scramble alphabet sample i mem
      (fun j => rfl) (hstrip b hb) (fun r c hne => hroute r c hne i) (keysFor l mem i k b) hperm
    exact groups_spec (by omega) (rowInterval b.fit) cols choice _ hrecords hsort
  have hone (b : SubstripInterval l.side) (hb : b ∈ bs) (j : ℕ) :
      eval permutation (blockWord l i k j b mem) =
      eval permutation (groupedStripWord (SlotnetColumnFrame.framedStage (stageAt i) j) b.rows (G b.rows)) := by
    have he : G b.rows = groups (rowInterval b.fit) (keysFor l mem i k b) :=
      groupsFor_eq l hd hu mem i k b hb
    have hall : allRows (rowInterval b.fit) = b.rows := (intervalRows_eq b.fit).symm
    obtain ⟨hperm, hsort⟩ := keysFor_spec l mem i k b
    rw [he, ← hall]
    exact SubstripRAM.block_action hm (rowInterval b.fit) scramble alphabet sample i j mem
      (fun _ => rfl) (hstrip b hb) (fun r c hne => hroute r c hne i) _ hperm hsort
  have hfinished (xs : List (SubstripInterval l.side)) (hx : ∀ x ∈ xs, x ∈ bs) (j : ℕ) :
      eval permutation ((xs.zipIdx j).flatMap fun (b, n) => blockWord l i k n b mem) =
      eval permutation (groupedFramedBlocks (stageAt i) G j (xs.map SubstripInterval.rows)) := by
    induction xs generalizing j with
    | nil => rfl
    | cons b xs ih =>
      simp only [List.zipIdx_cons, List.flatMap_cons, List.map_cons, groupedFramedBlocks, eval_append]
      rw [hone _ (hx b List.mem_cons_self), ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))]
  have hpad (n : ℕ) : (List.replicate n (⟨k, i, .pad⟩ : Job l.side)).flatMap (wordFor l mem) =
      (List.replicate n (cs.map (stageAt i).columnAt)).flatten := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, List.flatMap_cons, List.flatten_cons, wordFor, hpads, ih]
  have he := hfinished bs (fun _ h => h) 0
  have hN : bs.length = (RowChunks.chunks (substripWidth i l.unit) rs).length := by
    simpa only [List.length_map] using congrArg List.length hbrows
  unfold stageJobs
  simp only [List.flatMap_append, List.flatMap_map, Function.comp_def, wordFor, eval_append]
  rw [he, hpad, hbrows, hN]
  have hG (a : List (Fin (l.side + 1))) (ha : a ∈ RowChunks.chunks (substripWidth i l.unit) rs) :
      ColumnGroups (OneTurnStage.columnSetting a choice) cs (G a) ∧ ∀ g ∈ G a, g.2 ≠ [] := by
    rw [← hbrows] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hgroups b hb
  have hspec := (groupedStage_spec hm i hu rs cs (depthList_nodup _) (depthList_nodup _)
    (depthList_nonzero _) (depthList_nonzero _) (OneTurnSchedule.disjoint_depths _ _ Finset.disjoint_sdiff)
    choice G hG).1
  simpa only [groupedStage, eval_append, rs, cs, S, D, choice, Function.comp_def] using hspec

theorem stage_list : (List.finRange 61).map stageAt = physicalStages := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, physicalStages_length]
  · intro j h₁ h₂
    simp only [List.getElem_map, List.getElem_finRange, stageAt]
    rfl

theorem grid_action (l : Layout) (hd : l.active ≤ l.side) (hm : 2 ≤ l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth) (scramble : List (Move l.side))
    (alphabet : Fin IntegerScores.letters → EvenWires) (sample : Fin l.side → Fin IntegerScores.letters)
    (mem : ℕ → ℕ)
    (hroute : ∀ r c : Fin l.side, r ≠ c → ∀ i : Fin 61,
      (mem (l.masks + (r.val * l.side + c.val))).testBit i.val =
        choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt i) c.succ r.succ) :
    eval permutation ((jobs hd l.unit l.superWidth).flatMap (wordFor l mem)) =
      eval permutation (compileGrid l.unit l.superWidth (activeDepths l.side l.active)
        (choicesFor (scramble ++ sampleRows (alphabet ∘ sample)))) := by
  unfold jobs compileGrid partitionStrips
  rw [List.flatMap_assoc, List.flatMap_map]
  apply OneTurnSchedule.eval_flatMap_congr
  intro k _
  let D := activeDepths l.side l.active
  let S := stripRowsWithin D l.superWidth k
  change _ = eval permutation (compileStrip l.unit (depthList S) (depthList (D \ S))
    (choicesFor (scramble ++ sampleRows (alphabet ∘ sample))))
  unfold compileStrip
  rw [List.flatMap_assoc, ← stage_list, List.flatMap_map]
  apply OneTurnSchedule.eval_flatMap_congr
  intro i _
  simpa only [Function.comp_def, stageNumber_stageAt] using
    stage_action l hd hm hu hW i k scramble alphabet sample mem hroute

theorem stage_length (l : Layout) (hd : l.active ≤ l.side) (hm : 0 < l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth) (i : Fin 61) (k : ℕ)
    (scramble : List (Move l.side))
    (alphabet : Fin IntegerScores.letters → EvenWires) (sample : Fin l.side → Fin IntegerScores.letters)
    (mem : ℕ → ℕ)
    (hroute : ∀ r c : Fin l.side, r ≠ c → ∀ j : Fin 61,
      (mem (l.masks + (r.val * l.side + c.val))).testBit j.val =
        choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt j) c.succ r.succ) :
    let D := activeDepths l.side l.active
    let S := stripRowsWithin D l.superWidth k
    let rs := depthList S
    let cs := depthList (D \ S)
    let choice := choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt i)
    ((stageJobs hd l.unit l.superWidth k i).flatMap (wordFor l mem)).length ≤
      stageMoveBound i l.unit rs cs choice + 104 * (RowChunks.chunks (substripWidth i l.unit) rs).length := by
  let D := activeDepths l.side l.active
  let S := stripRowsWithin D l.superWidth k
  let rs := depthList S
  let cs := depthList (D \ S)
  let cols := BlockRecords.outside l.side l.active l.superWidth k
  let bs := stripBlocks hd l.superWidth (substripWidth i l.unit) k
  let choice := choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt i)
  let limit := substripLimit i l.unit
  let Z := 2 ^ (176 * l.unit)
  let H (b : SubstripInterval l.side) := (OneTurnStage.heavyColumns b.rows cs limit choice).length
  have hcols : cols.map Fin.succ = cs := (outside_depths l.side l.active l.superWidth k).symm
  have hrows : bs.map SubstripInterval.rows = RowChunks.chunks (substripWidth i l.unit) rs :=
    stripBlocks_rows hd hW _ _
  have hc : cols.length = cs.length := by rw [← hcols, List.length_map]
  have hblock (b : SubstripInterval l.side) (hb : b ∈ bs) (j : ℕ) :
      (blockWord l i k j b mem).length ≤
        cs.length + 404 * (b.height + 1) + 208 * (b.height * Z + b.height * H b) + 104 := by
    let rows := rowInterval b.fit
    let t := SlotnetColumnFrame.framedStage (stageAt i) j
    let keys := keysFor l mem i k b
    have hs : ∀ r : Fin b.height, (rows r).val / l.superWidth = k := by
      intro r
      have he : (rows r).succ ∈ b.rows := List.mem_ofFn.mpr ⟨r, rfl⟩
      exact (stripBlocks_member hd hW _ _ b hb _ he).2
    obtain ⟨hp, hsorted⟩ := keysFor_spec l mem i k b
    have he := BlockRecords.fromRouteMasks rows scramble alphabet sample i mem (fun _ => rfl)
      hs (fun r c hne => hroute r c hne i) keys hp
    have ht : OneTurnStage.Projection.ReferenceShape t := SlotnetColumnFrame.framedStage_shape (stageAt i) j
      (OneTurnStage.Projection.checked_depths _ (physicalStages_checked _ (stageAt_mem i)))
    have hbase : t.baseline.length ≤ 202 := by
      have hB := (stageWord_limits i).1
      have hx := SlotnetColumnFrame.framedStage_baseline_length (stageAt i) j
      change t.baseline.length ≤ _ at hx
      omega
    have hswitch : t.switch.length ≤ 52 := (stageWord_limits i).2
    have hall : allRows rows = b.rows := (intervalRows_eq b.fit).symm
    have hpatterns : (OneTurnStage.sparsePatterns b.rows cs limit choice).length ≤ Z + H b := by
      have hin : b.rows ∈ RowChunks.chunks (substripWidth i l.unit) rs := by
        rw [← hrows]
        exact List.mem_map_of_mem hb
      have hbInfo := RowChunks.mem_chunks _ _ _ hin
      rw [OneTurnStage.sparsePatterns_length _ _ (hbInfo.1.nodup (depthList_nodup S))]
      exact Nat.add_le_add_right (block_patterns_le i l.unit b.rows.length hbInfo.2) _
    have h := stripMoves_length_le hm rows cols t ht choice keys he hsorted limit 202 52 hbase hswitch
    change (blockMoves rows t keys).length ≤ _
    rw [blockMoves_length]
    simp only [hall, hcols, hc] at h
    exact h.trans (by
      calc
        _ ≤ cs.length + 404 * (b.height + 1) + (Z + H b) * (4 * 52 * b.height) + 104 := by
          gcongr
        _ = _ := by ring)
  have hsum (xs : List (SubstripInterval l.side)) (hb : ∀ b ∈ xs, b ∈ bs) (j : ℕ) :
      ((xs.zipIdx j).flatMap fun (b, n) => blockWord l i k n b mem).length ≤
        xs.length * cs.length + 404 * ((xs.map SubstripInterval.height).sum + xs.length) +
        208 * ((xs.map SubstripInterval.height).sum * Z + (xs.map fun b => b.height * H b).sum) + 104 * xs.length := by
    induction xs generalizing j with
    | nil => simp
    | cons b xs ih =>
      simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      exact (Nat.add_le_add (hblock b (hb b List.mem_cons_self) j)
        (ih (fun b h => hb b (List.mem_cons_of_mem _ h)) (j + 1))).trans_eq (by ring)
  have hpad (n : ℕ) : ((List.replicate n (⟨k, i, .pad⟩ : Job l.side)).flatMap (wordFor l mem)).length = n * cs.length := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ, List.flatMap_cons, List.length_append, wordFor, padWord, List.length_map, ih]
      change cols.length + n * cs.length = _
      rw [hc]
      ring
  have hh : (bs.map SubstripInterval.height).sum = rs.length := by
    rw [stripBlocks_height_sum hd hW (substripWidth_pos i hu)]
    change _ = (depthList (stripRowsWithin (activeDepths l.side l.active) l.superWidth k)).length
    rw [strip_interval hd hW, intervalRows_length]
  have hH : (bs.map fun b => b.height * H b).sum = overweightCost i l.unit cs choice
      (RowChunks.chunks (substripWidth i l.unit) rs) := by
    rw [← hrows]
    simp only [overweightCost, List.map_map, Function.comp_def, SubstripInterval.rows, intervalRows_length, H, limit]
  have hlen : bs.length = (RowChunks.chunks (substripWidth i l.unit) rs).length := by
    simpa only [List.length_map] using congrArg List.length hrows
  have h := hsum bs (fun _ hb => hb) 0
  rw [hh, hH] at h
  unfold stageJobs
  rw [List.flatMap_append, List.length_append, hpad]
  simp only [List.flatMap_map, Function.comp_def, wordFor]
  change _ ≤ stageMoveBound i l.unit rs cs choice + 104 * (RowChunks.chunks (substripWidth i l.unit) rs).length
  exact (Nat.add_le_add_right h (OneTurnStage.padding bs.length * cs.length)).trans_eq (by
    unfold stageMoveBound
    simp only [hlen]
    dsimp only [Z]
    ring)

theorem grid_length (l : Layout) (hd : l.active ≤ l.side) (hm : 0 < l.side)
    (hu : 0 < l.unit) (hW : 0 < l.superWidth) (scramble : List (Move l.side))
    (alphabet : Fin IntegerScores.letters → EvenWires) (sample : Fin l.side → Fin IntegerScores.letters)
    (mem : ℕ → ℕ)
    (hroute : ∀ r c : Fin l.side, r ≠ c → ∀ i : Fin 61,
      (mem (l.masks + (r.val * l.side + c.val))).testBit i.val =
        choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt i) c.succ r.succ)
    (hOver : (gridOverweight l.unit l.superWidth (activeDepths l.side l.active)
      (choicesFor (scramble ++ sampleRows (alphabet ∘ sample))) : ℝ) ≤
      61 * l.side ^ 2 * (4095 / 4096 : ℝ) ^ l.unit) :
    ((sampleRows (alphabet ∘ sample)).length : ℝ) +
      (((jobs hd l.unit l.superWidth).flatMap (wordFor l mem)).length : ℝ) ≤
        gridBudget l.side l.unit l.superWidth + 12688 * (l.side + 1) := by
  let size (k : ℕ) (i : Fin 61) := ((stageJobs hd l.unit l.superWidth k i).flatMap (wordFor l mem)).length
  have hl := grid_length_of_stage_lengths hu hW (activeDepths l.side l.active) (alphabet ∘ sample) scramble size 104
    (fun k _ i => stage_length l hd hm hu hW i k scramble alphabet sample mem hroute) hOver
  simpa only [jobs, List.flatMap_assoc, List.length_flatMap, List.map_map, Function.comp_def, size, Nat.cast_ofNat,
    show (122 : ℝ) * 104 = 12688 by norm_num] using hl

end Rubik.Cube.Slotnet61.GridEmitter
