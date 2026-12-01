module

public import Rubik.Slotnet61SubstripRAM
public import Rubik.Slotnet61GridEnumeration
import Mathlib.Tactic

/-! Read-only move-emission descriptors in strip, stage, and sub-strip order. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridJobs

open Slotnet59 Cslib.Algorithms.WordRAM

inductive Task (m : ℕ) where
  | block (interval : SubstripInterval m) (number : ℕ)
  | pad

structure Job (m : ℕ) where
  strip : ℕ
  stage : Fin 61
  task : Task m

def stageJobs {m d : ℕ} (hm : d ≤ m) (u W k : ℕ) (i : Fin 61) : List (Job m) :=
  let blocks := stripBlocks hm W (substripWidth i u) k
  (blocks.zipIdx.map fun (b, n) => ⟨k, i, .block b n⟩) ++
    List.replicate (OneTurnStage.padding blocks.length) ⟨k, i, .pad⟩

def jobs {m d : ℕ} (hm : d ≤ m) (u W : ℕ) : List (Job m) :=
  (List.range (m / W + 1)).flatMap fun k => (List.finRange 61).flatMap (stageJobs hm u W k)

theorem block_mem {m d : ℕ} (hm : d ≤ m) (u W : ℕ) {j : Job m} (hj : j ∈ jobs hm u W)
    {b : SubstripInterval m} {frame : ℕ} (hb : j.task = .block b frame) :
    b ∈ stripBlocks hm W (substripWidth j.stage u) j.strip := by
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hj
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hk
  rcases List.mem_append.mp hi with hl | hr
  · obtain ⟨⟨a, n⟩, ha, rfl⟩ := List.mem_map.mp hl
    have hba : a = b := (Task.block.inj hb).1
    subst a
    rw [← List.zipIdx_map_fst 0 (stripBlocks hm W (substripWidth i u) k)]
    exact List.mem_map_of_mem ha
  · have he := (List.mem_replicate.mp hr).2
    rw [he] at hb
    cases hb

theorem block_height_le {m d : ℕ} (hm : d ≤ m) (u W : ℕ) {j : Job m} (hj : j ∈ jobs hm u W)
    {b : SubstripInterval m} {frame : ℕ} (hb : j.task = .block b frame) : b.height ≤ substripWidth j.stage u := by
  have h := block_mem hm u W hj hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact min_le_left ..

def bits (m u : ℕ) (i : Fin 61) : ℕ := substripWidth i u + Nat.log2 (m + 1) + 1

def time {m : ℕ} (u : ℕ) (j : Job m) : ℕ :=
  match j.task with
  | .block b _ => SubstripRAM.cost m b.height (bits m u j.stage) + 1000
  | .pad => 11 * m + 1002

private theorem block_time_le (m h b : ℕ) :
    SubstripRAM.cost m h b + 1000 ≤ RadixSort.timeBound m b + 7000 * (h + 1) * (m + 1) := by
  unfold SubstripRAM.cost
  have h₀ : 1375 * h + 2473 ≤ 7000 * (h + 1) := by omega
  have h₁ : 5252 * (h + 1) + 1012 ≤ 7000 * (h + 1) := by omega
  calc
    _ = RadixSort.timeBound m b + (1375 * h + 2473) * m + (5252 * (h + 1) + 1012) := by ring
    _ ≤ RadixSort.timeBound m b + 7000 * (h + 1) * m + 7000 * (h + 1) :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right m h₀) _) h₁
    _ = _ := by ring

private theorem block_sum_bound {m : ℕ} (u k : ℕ) (i : Fin 61) (blocks : List (SubstripInterval m))
    (offset : ℕ) :
    ((blocks.zipIdx offset).map fun (b, n) => time u (⟨k, i, .block b n⟩ : Job m)).sum ≤
      blocks.length * RadixSort.timeBound m (bits m u i) +
        7000 * (((blocks.map SubstripInterval.height).sum) + blocks.length) * (m + 1) := by
  induction blocks generalizing offset with
  | nil => simp
  | cons b blocks ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
    refine (Nat.add_le_add (block_time_le m b.height (bits m u i)) (ih (offset + 1))).trans_eq ?_
    ring

theorem stage_time_le {m d : ℕ} (hm : d ≤ m) (u : ℕ) {W : ℕ} (hW : 0 < W) (hu : 0 < u)
    (k : ℕ) (i : Fin 61) :
    ((stageJobs hm u W k i).map (time u)).sum ≤
      stripSortTime m u i (stripHeight d W k) +
        (7000 * (stripHeight d W k + (stripBlocks hm W (substripWidth i u) k).length) + 3036) * (m + 1) := by
  let bs := stripBlocks hm W (substripWidth i u) k
  have hblock := block_sum_bound u k i bs 0
  rw [stripBlocks_height_sum hm hW (substripWidth_pos i hu)] at hblock
  have hpad : OneTurnStage.padding bs.length ≤ 3 := by
    unfold OneTurnStage.padding
    have h := Nat.mod_lt (bs.length % 4) (by decide : 0 < 4)
    have ht := Nat.mod_lt (4 - bs.length % 4) (by decide : 0 < 4)
    omega
  have hcost : 11 * m + 1002 ≤ 1012 * (m + 1) := by omega
  have hpadCost := Nat.mul_le_mul hpad hcost
  unfold stageJobs
  change (((_ : List (Job m)) ++ List.replicate (OneTurnStage.padding bs.length)
    (⟨k, i, .pad⟩ : Job m)).map (time u)).sum ≤ _
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_replicate,
    List.sum_replicate, Nat.nsmul_eq_mul, time]
  refine (Nat.add_le_add hblock hpadCost).trans_eq ?_
  rw [show bs.length * RadixSort.timeBound m (bits m u i) = stripSortTime m u i (stripHeight d W k) by
    simp only [bs, stripBlocks_length, stripSortTime, bits]]
  ring

open Finset in
theorem time_sum_le {m d : ℕ} (hm : d ≤ m) {u W : ℕ} (hu : 0 < u) (hW : 0 < W) :
    ((jobs hm u W).map (time u)).sum ≤ gridSortTime u W (activeDepths m d) + 1525000 * (m + 1) ^ 2 := by
  let ks := List.range (m / W + 1)
  let H := fun k => stripHeight d W k
  let C := fun (i : Fin 61) k => (stripBlocks hm W (substripWidth i u) k).length
  let T := fun (i : Fin 61) k => ((stageJobs hm u W k i).map (time u)).sum
  let S := fun (i : Fin 61) k => stripSortTime m u i (H k)
  have hk : ks.length ≤ m + 1 := by
    simp only [ks, List.length_range, Nat.add_le_add_iff_right]
    exact Nat.div_le_self ..
  have hH : (ks.map H).sum ≤ m := by
    have hr := partition_row_count (activeDepths m d) (W := W)
    simp only [partitionStrips, List.map_map, Function.comp_def, strip_interval hm hW, intervalRows_length] at hr
    exact hr.le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
  have hT (i : Fin 61) : (ks.map (T i)).sum ≤ (ks.map (S i)).sum + 25000 * (m + 1) ^ 2 := by
    have hC : (ks.map (C i)).sum ≤ 2 * m + 1 := stripBlocks_total hm hW (substripWidth i u)
    calc
      _ ≤ (ks.map fun k => S i k + (7000 * (H k + C i k) + 3036) * (m + 1)).sum :=
        List.sum_le_sum (fun k _ => stage_time_le hm u hW hu k i)
      _ = (ks.map (S i)).sum + (7000 * ((ks.map H).sum + (ks.map (C i)).sum) + 3036 * ks.length) * (m + 1) := by
        rw [List.sum_map_add, List.sum_map_mul_right, List.sum_map_add, List.sum_map_mul_left, List.sum_map_add]
        have hrep : (ks.map fun _ => (3036 : ℕ)).sum = 3036 * ks.length := by simp [Nat.mul_comm]
        simp only [hrep]
      _ ≤ _ := by
        apply Nat.add_le_add_left
        rw [pow_two, ← Nat.mul_assoc]
        apply Nat.mul_le_mul_right
        omega
  have hl : ((jobs hm u W).map (time u)).sum = ∑ i : Fin 61, (ks.map (T i)).sum := by
    simp only [jobs, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
    have h (k : ℕ) : ((List.finRange 61).map (fun i => T i k)).sum = ∑ i : Fin 61, T i k := by
      rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    change (ks.map fun k => ((List.finRange 61).map fun i => T i k).sum).sum = _
    simp only [h]
    rw [← List.sum_toFinset _ (show ks.Nodup from List.nodup_range), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => List.sum_toFinset _ (show ks.Nodup from List.nodup_range))
  have hs : gridSortTime u W (activeDepths m d) = ∑ i : Fin 61, (ks.map (S i)).sum := by
    simp only [gridSortTime, partitionStrips, List.map_map, Function.comp_def, strip_interval hm hW,
      intervalRows_length, ks, S, H]
  rw [hl, hs]
  refine (Finset.sum_le_sum fun i _ => hT i).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Rubik.Cube.Slotnet61.GridJobs
