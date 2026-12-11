module

public import Rubik.FlatFourChoiceScanGeometryRAM
public import Rubik.RAMRegions
import all Rubik.FlatFourChoiceLinearGeometryRAM
import all Rubik.FlatFourChoiceRouteGeometryRAM
import all Rubik.FlatFourChoiceRowGeometryRAM
import all Rubik.FlatFourChoiceStageGeometryRAM
import Mathlib.Tactic

/-! Run the descriptor writers in separate register banks. The model
accounts for all descriptor writes, including the quadratic route
headers and the two versions of the odd central-cross plan. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout.Geometry

open Cslib.WordRAM RAMRegions RAMGeometryExpr BlockTable

attribute [local irreducible] fixedEnd routeTable blockSize

inductive Pass where
  | linear (k : LinearGeometryRAM.Kind)
  | trials
  | commits
  | route
  | stage (p : Fin 3)
  | scan (k : ScanGeometry.Kind)

def passes : List Pass :=
  [.linear .parity, .linear .strips, .linear .rows, .trials, .commits, .linear .tails,
    .linear .tags, .route, .linear .planes, .stage 0, .stage 1, .stage 2,
    .scan .prep, .scan .mid, .scan (.cross false), .scan (.cross true)]

def linSlot : LinearGeometryRAM.Kind → ℕ
  | .parity => 7
  | .strips => 8
  | .rows => 9
  | .tails => 12
  | .tags => 14
  | .planes => 16

def number : Pass → ℕ
  | .linear k => linSlot k
  | .trials => 10
  | .commits => 11
  | .route => 15
  | .stage p => 17 + p.val
  | .scan k => ScanGeometry.slot k

theorem number_bounds (k : Pass) : 7 ≤ number k ∧ number k < 24 := by
  cases k with
  | linear k => cases k <;> decide
  | trials | commits | route => decide
  | stage p => change 7 ≤ 17 + p.val ∧ 17 + p.val < 24; have := p.isLt; omega
  | scan k => cases k with
    | prep | mid => decide
    | cross c => cases c <;> decide

abbrev slot (k : Pass) : Fin 40 := ⟨number k, (number_bounds k).2.trans (by decide)⟩

def lift {r : ℕ} (h : r ≤ 512) (c : Code .standard r) : Code .standard 512 :=
  c.rename (Fin.castLE h)

def job (k : Pass) : Job 40 512 := ⟨slot k,
  match k with
  | .linear s => lift (by decide) (LinearGeometryRAM.template s).code
  | .trials => lift (by decide) RowGeometryRAM.trialTemplate.code
  | .commits => lift (by decide) RowGeometryRAM.commitTemplate.code
  | .route => lift (by decide) RouteGeometryRAM.code
  | .stage _ => lift (by decide) StageGeometryRAM.code
  | .scan s => lift (by decide) (ScanGeometry.code s)⟩

def width (u : ℕ) (p : Fin 3) : ℕ := if p = 0 then wide u else dense u

def addresses (m : ℕ) : Pass → List (ℕ × ℕ)
  | .linear k => [(84 - 1, base m (linSlot k))]
  | .trials => [(271 - 1, base m 10)]
  | .commits => [(271 - 1, base m 11)]
  | .route => [(143 - 1, base m 15)]
  | .stage p => [(74 - 1, base m (17 + p.val))]
  | .scan k => [(9, 1), (10, base m (ScanGeometry.slot k))]

def vector {n : ℕ} (a : Fin n → ℕ) : List (ℕ × ℕ) :=
  (List.finRange n).map fun i => (i.val, a i)

def fields (m u : ℕ) (k : Pass) : List (ℕ × ℕ) :=
  (match k with
  | .linear s => vector (LinearGeometryRAM.args (linear m) m u s)
  | .trials => vector (RowGeometryRAM.args (rows m) m u (m * 36))
  | .commits => vector (RowGeometryRAM.args (rows m) m u (m * 3))
  | .route => vector (RouteGeometryRAM.args (column m) m u)
  | .stage p => vector (StageGeometryRAM.args m (width u p) (base m 31) (base m 32) p)
  | .scan _ => vector (ScanGeometry.args m)) ++ addresses m k

theorem vector_mem {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : (i.val, a i) ∈ vector a :=
  List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩

def Ready (m u : ℕ) (k : Pass) (r : Fin 512 → ℕ) : Prop :=
  ∀ i : Fin 512, ∀ v, (i.val, v) ∈ fields m u k → r i = v

def records (out n d : ℕ) (expected : ℕ → List ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i < n, Block.HoldsList (out + i * d) (expected i) mem

def Post (m u : ℕ) (k : Pass) (mem : ℕ → ℕ) : Prop :=
  let out := base m (number k)
  match k with
  | .linear s => records out (LinearGeometryRAM.count m u s)
      (LinearGeometryRAM.expressions s).length
      (recordAt (LinearGeometryRAM.expressions s) LinearGeometryRAM.idx
        (LinearGeometryRAM.args (linear m) m u s)) mem
  | .trials => records out m 540
      (fun i => RowChoiceRAM.trialWords (RowGeometryRAM.layout (rows m) m u i).row u
        (RowGeometryRAM.remaining m u i)) mem
  | .commits => records out (m * 3) 11
      (fun i => (Rubik.Flat.Ternary.CommitScanRAM.fields (RowStepRAM.commitLayout
        (RowGeometryRAM.layout (rows m) m u (i / 3))) ⟨i % 3, Nat.mod_lt _ (by decide)⟩).map Prod.snd) mem
  | .route => ∀ i : Fin (RoutePassRAM.count m u), Block.HoldsList (out + i.val * 34)
      ((RoutePassRAM.fields ((routes m u).columns ((RoutePassRAM.blockAt m u) i))).map Prod.snd) mem
  | .stage p => StageHeaders m (width u p) out p mem
  | .scan s => records out (ScanGeometry.count s) 8
      (fun i => (Rubik.Flat.Ternary.MoveScanPass.fields (ScanGeometry.layouts m s i)).map Prod.snd) mem

def cost (m : ℕ) : Pass → ℕ
  | .linear s => (recordCost (LinearGeometryRAM.expressions s) + 3) * (6 * m + 3) + 2
  | .trials => (recordCost RowGeometryRAM.trialExpressions + 3) * (m * 36) + 2
  | .commits => (recordCost RowGeometryRAM.commitExpressions + 3) * (m * 3) + 2
  | .route => (recordCost RouteGeometryRAM.expressions + 3) * (6 * m ^ 2) + 2
  | .stage _ => (recordCost StageGeometryRAM.expressions + 3) * (m + 2) + 2
  | .scan _ => 4321

def RawFrame (m : ℕ) (src dest : ℕ → ℕ) : Prop :=
  ∀ p < base m 7, dest p = src p


def extent (m u : ℕ) : Pass → ℕ
  | .linear s => LinearGeometryRAM.count m u s * (LinearGeometryRAM.expressions s).length
  | .trials => m * 540
  | .commits => m * 33
  | .route => RoutePassRAM.count m u * 34
  | .stage p => Sparse.oddStripCount m (width u p) * 17
  | .scan s => ScanGeometry.count s * 8

private theorem strip_le (m w : ℕ) : Sparse.oddStripCount m w ≤ m + 2 :=
  (Sparse.oddStripCount_bounds m w).2.trans (Nat.add_le_add_right (Nat.div_le_self ..) _)

private theorem extent_le {m u : ℕ} (hw : wide u ≤ m) (hu : 64 ≤ u) (k : Pass) :
    extent m u k ≤ pitch m := by
  cases k with
  | linear s =>
    have hs := strip_le m (wide u)
    cases s <;> apply poly_span <;> simp only [extent, LinearGeometryRAM.count]
    all_goals norm_num [LinearGeometryRAM.expressions]
    all_goals nlinarith
  | trials => simpa only [extent, Nat.mul_comm 540 m] using line_span m 540 (by decide)
  | commits => simpa only [extent, Nat.mul_comm 33 m] using line_span m 33 (by decide)
  | route =>
    have h := Nat.mul_le_mul_right 34 (route_count_le hw hu)
    have hp := quadratic_span m 204 (by decide)
    unfold extent
    nlinarith
  | stage p =>
    have hs := strip_le m (width u p)
    apply poly_span
    simp only [extent]
    nlinarith
  | scan s =>
    have hc : ScanGeometry.count s ≤ 108 := by cases s <;> simp [ScanGeometry.count]
    apply poly_span
    simp only [extent]
    nlinarith

private theorem on_interval {m u : ℕ} (k : Pass) (h : extent m u k ≤ pitch m)
    (p : ℕ) (hlo : base m (number k) ≤ p) (hhi : p < base m (number k) + extent m u k) :
    In (base m) (number k) p :=
  ⟨hlo, hhi.trans_le (span_le (Nat.lt_succ_self _) h)⟩

private theorem frame_of_interval {m u : ℕ} (k : Pass) (h : extent m u k ≤ pitch m)
    {src dest : ℕ → ℕ}
    (hf : ∀ p, p < base m (number k) ∨ base m (number k) + extent m u k ≤ p → dest p = src p) :
    ∀ p, ¬ In (base m) (number k) p → dest p = src p := by
  intro p hp
  apply hf
  by_contra he
  exact hp (on_interval k h p (by omega) (by omega))

private theorem record_frame {m s n d : ℕ} (e : ℕ → List ℕ) {a b : ℕ → ℕ}
    (hl : ∀ i < n, (e i).length = d) (hb : n * d ≤ pitch m)
    (ha : records (base m s) n d e a)
    (hf : ∀ p, In (base m) s p → b p = a p) :
    records (base m s) n d e b := by
  intro i hi
  apply (ha i hi).frame
  intro p hlo hhi
  have hh : base m s + n * d ≤ base m (s + 1) := span_le (Nat.lt_succ_self _) hb
  have hp := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hp
  rw [hl i hi] at hhi
  exact hf _ ⟨(Nat.le_add_right ..).trans hlo, by omega⟩

private theorem trial_length (m u i : ℕ) :
    (RowChoiceRAM.trialWords (RowGeometryRAM.layout (rows m) m u i).row u
      (RowGeometryRAM.remaining m u i)).length = 540 := by
  rw [RowChoiceRAM.trialWords, RAMDescriptorWriter.records_length (s := 15) _ _ (fun _ => rfl)]
  simp

theorem post_local {m u : ℕ} (hw : wide u ≤ m) (hu : 64 ≤ u) (k : Pass) {a b : ℕ → ℕ}
    (ha : Post m u k a) (hf : ∀ p, In (base m) (number k) p → b p = a p) : Post m u k b := by
  have h := extent_le hw hu k
  cases k with
  | linear s =>
    exact record_frame _ (fun _ _ => by simp [recordAt, recordWords]) h ha hf
  | trials => exact record_frame _ (fun i _ => trial_length m u i) h ha hf
  | commits =>
    apply record_frame (d := 11) _ (fun _ _ => rfl) _ ha hf
    simpa only [extent, Nat.mul_assoc] using h
  | route =>
    intro i
    apply (ha i).frame
    intro p hlo hhi
    have hp := Nat.mul_le_mul_right 34 (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hp
    change p < base m 15 + i.val * 34 + 34 at hhi
    exact hf _ (on_interval .route h _ ((Nat.le_add_right ..).trans hlo) (by
      change p < base m 15 + RoutePassRAM.count m u * 34
      omega))
  | stage p => exact record_frame _ (fun _ _ => rfl) h ha hf
  | scan s => exact record_frame _ (fun _ _ => rfl) h ha hf


private theorem lift_exec {r w T : ℕ} (h : r ≤ 512) (c : Code .standard r)
    (z : Data 512) (P : (ℕ → ℕ) → Prop) (out len : ℕ)
    (he : ∃ y, ExecWithin w c (z.comap (Fin.castLE h)) y T ∧ P y.mem ∧
      ∀ p, p < out ∨ out + len ≤ p → y.mem p = z.mem p) :
    ∃ y, ExecWithin w (lift h c) z y T ∧ P y.mem ∧
      ∀ p, p < out ∨ out + len ≤ p → y.mem p = z.mem p := by
  obtain ⟨y, hy, hp, _⟩ := ExecWithin.rename_post (Fin.castLE_injective h) he
  exact ⟨y, hy, hp.1, hp.2⟩

private theorem read_vector {r n m u : ℕ} {z : Data 512} {k : Pass} (hr : r ≤ 512) (hn : n ≤ r)
    (h : Ready m u k z.regs) (a : Fin n → ℕ) (ha : ∀ i, (i.val, a i) ∈ fields m u k)
    (i : Fin n) :
    (z.comap (Fin.castLE hr)).regs (Fin.castLE hn i) = a i :=
  h _ _ (ha i)

private theorem read_field {r m u : ℕ} {z : Data 512} {k : Pass} (hr : r ≤ 512)
    (h : Ready m u k z.regs) (i : Fin r) (v : ℕ) (hv : (i.val, v) ∈ fields m u k) :
    (z.comap (Fin.castLE hr)).regs i = v := h _ _ hv

attribute [local irreducible] base pitch limit

private theorem bound_base {m s : ℕ} (hs : s ≤ 40) : base m s ≤ limit m :=
  (base_mono m hs).trans (by unfold limit; exact Nat.le_add_right ..)

private theorem bound_linear {m a : ℕ} (ha : a ≤ 540 * (m + 1)) : a ≤ limit m := by
  have hp : a ≤ pitch m := poly_span m _ (by nlinarith)
  exact hp.trans ((Nat.le_add_left _ (base m 0)).trans (within (s := 0) (by decide) le_rfl))

private theorem bound_blocks {m u : ℕ} (hw : wide u ≤ m) (hu : 64 ≤ u) : blocks u ≤ 2 * m := by
  have h := padded_width_le hu
  have hp : 0 < blockSize := by unfold blockSize; decide
  exact (Nat.le_mul_of_pos_right _ hp).trans (h.trans (Nat.mul_le_mul_left _ hw))

private theorem bound_route_count {m u : ℕ} (hw : wide u ≤ m) (hu : 64 ≤ u) :
    RoutePassRAM.count m u ≤ limit m := by
  have h : RoutePassRAM.count m u ≤ pitch m :=
    (route_count_le hw hu).trans (quadratic_span m 6 (by decide))
  exact h.trans ((Nat.le_add_left _ (base m 0)).trans (within (s := 0) (by decide) le_rfl))

private theorem bound_fixed {m : ℕ} : routeTable + 4096 ≤ limit m := calc
  routeTable + 4096 = fixedEnd := by unfold fixedEnd; rfl
  _ = base m 0 := by unfold base; simp only [Nat.zero_mul, Nat.add_zero]
  _ ≤ limit m := bound_base (m := m) (s := 0) (by decide)

private theorem vector_cons {n B : ℕ} {x : ℕ} {xs : Fin n → ℕ}
    (hx : x ≤ B) (hxs : ∀ i, xs i ≤ B) :
    ∀ i, Matrix.vecCons x xs i ≤ B := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Matrix.cons_val_zero] using hx
  | succ i => simpa only [Matrix.cons_val_succ] using hxs i

private theorem bound_row_args {m u n : ℕ} (hw : wide u ≤ m) (hn : n ≤ m * 36) :
    ∀ i, RowGeometryRAM.args (rows m) m u n i ≤ limit m := by
  have hwide : u ≤ m := by unfold wide at hw; omega
  have hl (a : ℕ) (ha : a ≤ 540 * (m + 1)) : a ≤ limit m := bound_linear ha
  have hwork := within (m := m) (s := 26) (by decide) (by simpa only [one_mul] using line_span m 1 (by decide))
  have hf := bound_fixed (m := m)
  have hflag : flagTable ≤ routeTable + 4096 := by unfold flagTable; omega
  unfold RowGeometryRAM.args
  refine vector_cons (hl 0 (by omega)) ?_
  refine vector_cons (hl n (by omega)) ?_
  refine vector_cons (hl 1 (by omega)) ?_
  refine vector_cons (hl m (by omega)) ?_
  refine vector_cons (hl u (by omega)) ?_
  refine vector_cons (bound_base (m := m) (s := 0) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 10) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 11) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 26) (by decide)) ?_
  refine vector_cons (hwork) ?_
  refine vector_cons (bound_base (m := m) (s := 25) (by decide)) ?_
  refine vector_cons (hflag.trans hf) ?_
  refine vector_cons (bound_base (m := m) (s := 13) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 24) (by decide)) ?_
  intro i
  exact Fin.elim0 i

private theorem bound_linear_args {m u : ℕ} (hw : wide u ≤ m) (s : LinearGeometryRAM.Kind) :
    ∀ i, LinearGeometryRAM.args (linear m) m u s i ≤ limit m := by
  have hwide : u ≤ m := by unfold wide at hw; omega
  have hc : LinearGeometryRAM.count m u s ≤ 6 * m + 3 := by
    have h := strip_le m (wide u)
    cases s <;> simp only [LinearGeometryRAM.count] <;> omega
  have hl (a : ℕ) (ha : a ≤ 540 * (m + 1)) : a ≤ limit m := bound_linear ha
  have hwork := within (m := m) (s := 26) (by decide) (by simpa only [one_mul] using line_span m 1 (by decide))
  have hf := bound_fixed (m := m)
  have hp (t : ℕ) (ht : t ≤ 4096) : t ≤ limit m := ht.trans (Nat.le_add_left .. |>.trans hf)
  simp only [LinearGeometryRAM.args, linear, rows]
  refine vector_cons (hl 0 (by omega)) ?_
  refine vector_cons (hl _ (by omega)) ?_
  refine vector_cons (hl 1 (by omega)) ?_
  refine vector_cons (hl m (by omega)) ?_
  refine vector_cons (hl u (by omega)) ?_
  refine vector_cons (bound_base (m := m) (s := 0) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 10) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 11) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 26) (by decide)) ?_
  refine vector_cons (hwork) ?_
  refine vector_cons (bound_base (m := m) (s := 25) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 24) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 9) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 27) (by decide)) ?_
  refine vector_cons (hp tagTable (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 30) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 31) (by decide)) ?_
  refine vector_cons (hp planeTable (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 13) (by decide)) ?_
  intro i
  exact Fin.elim0 i

private theorem bound_route_args {m u : ℕ} (hw : wide u ≤ m) (hu : 64 ≤ u) :
    ∀ i, RouteGeometryRAM.args (column m) m u i ≤ limit m := by
  have hl (a : ℕ) (ha : a ≤ 540 * (m + 1)) : a ≤ limit m := bound_linear ha
  have hb := bound_blocks hw hu
  have hf := bound_fixed (m := m)
  have hp (t : ℕ) (ht : t ≤ routeTable + 4096) : t ≤ limit m := ht.trans hf
  simp only [RouteGeometryRAM.args, column]
  refine vector_cons (hl 0 (by omega)) ?_
  refine vector_cons (bound_route_count hw hu) ?_
  refine vector_cons (hl 1 (by omega)) ?_
  refine vector_cons (hl m (by omega)) ?_
  refine vector_cons (hl (wide u) (by omega)) ?_
  refine vector_cons (hl (blocks u) (by omega)) ?_
  refine vector_cons (bound_base (m := m) (s := 27) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 28) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 29) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 30) (by decide)) ?_
  refine vector_cons (hp identityTable (by unfold identityTable; omega)) ?_
  refine vector_cons (hp allowedTable (by unfold allowedTable; omega)) ?_
  refine vector_cons (hp maskTable (by unfold maskTable; omega)) ?_
  refine vector_cons (hp routeTable (Nat.le_add_right ..)) ?_
  intro i
  exact Fin.elim0 i

private theorem bound_stage_args {m u : ℕ} (hw : wide u ≤ m) (p : Fin 3) :
    ∀ i, StageGeometryRAM.args m (width u p) (base m 31) (base m 32) p i ≤ limit m := by
  have hwidth : width u p ≤ m := by unfold width; split <;> simp only [dense, wide] at * <;> omega
  have hlog : m.log2 ≤ m := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self ..
  have hn := strip_le m (width u p)
  have hp := p.isLt
  have hl (a : ℕ) (ha : a ≤ 540 * (m + 1)) : a ≤ limit m := bound_linear ha
  unfold StageGeometryRAM.args
  refine vector_cons (hl 0 (by omega)) ?_
  refine vector_cons (hl _ (by omega)) ?_
  refine vector_cons (hl 1 (by omega)) ?_
  refine vector_cons (hl m (by omega)) ?_
  refine vector_cons (hl (width u p) (by omega)) ?_
  refine vector_cons (bound_base (m := m) (s := 31) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 32) (by decide)) ?_
  refine vector_cons (hl p.val (by omega)) ?_
  refine vector_cons (hl (m.log2 + 1) (by omega)) ?_
  intro i
  exact Fin.elim0 i

private theorem bound_scan_args (m : ℕ) : ∀ i, ScanGeometry.args m i ≤ limit m := by
  unfold ScanGeometry.args
  refine vector_cons ((Nat.le_add_right ..).trans (dimensions_le_limit m)) ?_
  refine vector_cons (bound_base (m := m) (s := 24) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 7) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 2) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 3) (by decide)) ?_
  refine vector_cons (bound_base (m := m) (s := 6) (by decide)) ?_
  intro i
  exact Fin.elim0 i

private theorem fit_exponent {m e : ℕ} (hm : 0 < m) (he : e ≤ 256) :
    Fits (wordWidth m) ((limit m + 2) ^ e) :=
  (geometry_fits hm).of_le (Nat.pow_le_pow_right (by omega) he)

private theorem fit_stage_power {m u : ℕ} (hl : wide u ≤ 2 * m.log2) (p : Fin 3) :
    Fits (wordWidth m) (2 ^ (2 * width u p)) := by
  rw [fits_iff]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold width wordWidth logBound
  split <;> simp only [wide, dense] at * <;> omega

private theorem bound_block (m : ℕ) : blockSize ≤ limit m := by
  have hp : blockSize ≤ pitch m := by
    unfold pitch
    exact (by omega : blockSize ≤ 3 * blockSize).trans (Nat.le_add_left ..)
  exact hp.trans ((Nat.le_add_left _ (base m 0)).trans (within (s := 0) (by decide) le_rfl))

set_option maxHeartbeats 1000000 in
theorem pass_exec {m u : ℕ} (hu : 64 ≤ u) (hw : wide u ≤ m) (hl : wide u ≤ 2 * m.log2)
    (k : Pass) (z : Data 512) (hr : Ready m u k z.regs) :
    ∃ y, ExecWithin (wordWidth m) (job k).code z y (cost m k) ∧ Post m u k y.mem ∧
      ∀ p, ¬ In (base m) (number k) p → y.mem p = z.mem p := by
  have hm : 0 < m := (EmitRAM.wide_pos (by omega : 0 < u)).trans_le hw
  have hs := extent_le hw hu k
  have ha := addr_fits hm (within ((number_bounds k).2.trans (by decide)) hs)
  have hconst := (Nat.le_add_left .. : 159871 ≤ m + 159871).trans (dimensions_le_limit m)
  have hconst' (n : ℕ) (hn : n ≤ 159871) := hn.trans hconst
  suffices h : ∃ y, ExecWithin (wordWidth m) (job k).code z y (cost m k) ∧ Post m u k y.mem ∧
      ∀ p, p < base m (number k) ∨ base m (number k) + extent m u k ≤ p → y.mem p = z.mem p by
    obtain ⟨y, hy, hp, hf⟩ := h
    exact ⟨y, hy, hp, frame_of_interval k hs hf⟩
  cases k with
  | linear s =>
    let cast : Fin 84 → Fin 512 := Fin.castLE (by decide)
    have hread (i : Fin 19) : (z.comap cast).regs (Fin.castLE (by decide) i) =
        LinearGeometryRAM.args (linear m) m u s i :=
      read_vector (by decide) (by decide) hr _ (fun i => List.mem_append_left _ (vector_mem _ i)) i
    have hout : (z.comap cast).regs LinearGeometryRAM.dest = base m (linSlot s) :=
      read_field (by decide) hr _ _ (List.mem_append_right _ (List.mem_cons_self ..))
    exact lift_exec _ _ z _ _ _ (LinearGeometryRAM.exec (linear m) s (z.comap cast)
      (fit_exponent hm (by decide)) (bound_linear_args hw s) hconst ha (hread 0)
      (fun i _ => hread i) hout)
  | trials =>
    let cast : Fin 271 → Fin 512 := Fin.castLE (by decide)
    have hread (i : Fin 14) : (z.comap cast).regs (Fin.castLE (by decide) i) =
        RowGeometryRAM.args (rows m) m u (m * 36) i :=
      read_vector (by decide) (by decide) hr _ (fun i => List.mem_append_left _ (vector_mem _ i)) i
    have hout : (z.comap cast).regs RowGeometryRAM.dest = base m 10 :=
      read_field (by decide) hr _ _ (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨y, hy, hp, hf⟩ := RowGeometryRAM.trial_exec (rows m) (z.comap cast)
      ⟨hread 0, fun i _ => hread i⟩ hout (geometry_fits hm) (bound_row_args hw le_rfl) hconst ha
    exact lift_exec _ _ z _ _ _ ⟨y, hy, fun i hi => hp ⟨i, hi⟩, hf⟩
  | commits =>
    let cast : Fin 271 → Fin 512 := Fin.castLE (by decide)
    have hread (i : Fin 14) : (z.comap cast).regs (Fin.castLE (by decide) i) =
        RowGeometryRAM.args (rows m) m u (m * 3) i :=
      read_vector (by decide) (by decide) hr _ (fun i => List.mem_append_left _ (vector_mem _ i)) i
    have hout : (z.comap cast).regs RowGeometryRAM.dest = base m 11 :=
      read_field (by decide) hr _ _ (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨y, hy, hp, hf⟩ := RowGeometryRAM.commit_exec (rows m) (z.comap cast)
      ⟨hread 0, fun i _ => hread i⟩ hout (geometry_fits hm) (bound_row_args hw (by omega)) hconst ha
    refine lift_exec _ _ z _ _ _ ⟨y, hy, ?_, hf⟩
    intro i hi
    let j : Fin m := ⟨i / 3, (Nat.div_lt_iff_lt_mul (by decide)).mpr hi⟩
    let k : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩
    have hh := hp j k
    have he : base m 11 + j.val * 33 + k.val * 11 = base m 11 + i * 11 := by
      have hd := Nat.div_add_mod i 3
      change base m 11 + i / 3 * 33 + i % 3 * 11 = _
      omega
    change Block.HoldsList (base m 11 + j.val * 33 + k.val * 11) _ _ at hh
    rw [he] at hh
    exact hh
  | route =>
    let cast : Fin 143 → Fin 512 := Fin.castLE (by decide)
    have hread (i : Fin 14) : (z.comap cast).regs (Fin.castLE (by decide) i) =
        RouteGeometryRAM.args (column m) m u i :=
      read_vector (by decide) (by decide) hr _ (fun i => List.mem_append_left _ (vector_mem _ i)) i
    have hout : (z.comap cast).regs RouteGeometryRAM.dest = base m 15 :=
      read_field (by decide) hr _ _ (List.mem_append_right _ (List.mem_cons_self ..))
    exact lift_exec _ _ z _ _ _ (RouteGeometryRAM.exec (column m) (z.comap cast)
      hw hu (bound_block m) (bound_route_args hw hu) (fit_exponent hm (by decide)) ha
      (hread 0) (fun i _ => hread i) hout)
  | stage p =>
    let cast : Fin 74 → Fin 512 := Fin.castLE (by decide)
    have hread (i : Fin 9) : (z.comap cast).regs (Fin.castLE (by decide) i) =
        StageGeometryRAM.args m (width u p) (base m 31) (base m 32) p i :=
      read_vector (by decide) (by decide) hr _ (fun i => List.mem_append_left _ (vector_mem _ i)) i
    have hout : (z.comap cast).regs StageGeometryRAM.dest = base m (17 + p.val) :=
      read_field (by decide) hr _ _ (List.mem_append_right _ (List.mem_cons_self ..))
    have hp : 0 < width u p := by unfold width; split <;> simp only [wide, dense] <;> omega
    exact lift_exec _ _ z _ _ _ (StageGeometryRAM.exec p (z.comap cast)
      hp (bound_stage_args hw p) (hconst' 2 (by decide)) (fit_exponent hm (by decide))
      (fit_stage_power hl p) ha (hread 0) (fun i _ => hread i) hout)
  | scan s =>
    let cast : Fin 11 → Fin 512 := Fin.castLE (by decide)
    have hread (i : Fin 6) : (z.comap cast).regs (Fin.castLE (by decide) i) = ScanGeometry.args m i :=
      read_vector (by decide) (by decide) hr _ (fun i => List.mem_append_left _ (vector_mem _ i)) i
    have hout : (z.comap cast).regs ScanGeometry.dest = base m (ScanGeometry.slot s) :=
      read_field (by decide) hr _ _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have h1 : (z.comap cast).regs ScanGeometry.one = 1 :=
      read_field (by decide) hr _ _ (List.mem_append_right _ (List.mem_cons_self ..))
    exact lift_exec _ _ z _ _ _ (ScanGeometry.exec s (z.comap cast) hout h1 hread
      (bound_scan_args m) (hconst' 64 (by decide)) (fit_exponent hm (by decide)) ha)

end Rubik.Flat.FourChoice.RAMLayout.Geometry
