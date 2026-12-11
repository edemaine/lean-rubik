module

public import Rubik.FlatFourChoiceConfiguredRAM
public import Rubik.FlatFourChoiceGeometryJobs
import all Rubik.FlatFourChoiceTailTablesRAM
import Mathlib.Tactic

/-! Concrete geometry initialization for the two flat solvers. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout.Geometry

open Cslib.WordRAM RAMRegions RAMGeometryExpr

attribute [local irreducible] fixedEnd routeTable BlockTable.blockSize

def atSlot (s : Fin 40) : Pass :=
  match s.val with
  | 7 => .linear .parity
  | 8 => .linear .strips
  | 9 => .linear .rows
  | 10 => .trials
  | 11 => .commits
  | 12 => .linear .tails
  | 14 => .linear .tags
  | 15 => .route
  | 16 => .linear .planes
  | 17 => .stage 0
  | 18 => .stage 1
  | 19 => .stage 2
  | 20 => .scan .prep
  | 21 => .scan .mid
  | 22 => .scan (.cross false)
  | 23 => .scan (.cross true)
  | _ => .route

theorem atSlot_slot (k : Pass) : atSlot (slot k) = k := by
  cases k with
  | linear k => cases k <;> rfl
  | trials | commits | route => rfl
  | stage p => fin_cases p <;> rfl
  | scan k => cases k with
    | prep | mid => rfl
    | cross b => cases b <;> rfl

theorem jobs_nodup : ((passes.map job).map Job.slot).Nodup := by decide

abbrev CoreSize := 40 * 512 + 1

def program : Code .standard CoreSize := RAMRegions.program (passes.map job)

def costBound : ℕ := (passes.map (cost 1)).sum + 1

private theorem pass_cost_bound (m : ℕ) (p : Pass) : cost m p ≤ cost 1 p * (m + 1) ^ 2 := by
  let S := (m + 1) ^ 2
  have hS : 1 ≤ S := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hm : m ≤ S := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have hm' : m ^ 2 ≤ S := Nat.pow_le_pow_left (Nat.le_succ m) 2
  have scale (a n k : ℕ) (h : n ≤ k * S) :
      a * n + 2 ≤ (a * k + 2) * S := by
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left a h) (Nat.le_mul_of_pos_right _ hS)
  cases p with
  | linear k => exact scale _ _ 9 (by omega)
  | trials => exact scale _ _ 36 (by omega)
  | commits => exact scale _ _ 3 (by omega)
  | route => exact scale _ _ 6 (Nat.mul_le_mul_left _ hm')
  | stage k => exact scale _ _ 3 (by omega)
  | scan k => exact Nat.le_mul_of_pos_right _ hS

private theorem total_cost_bound (m : ℕ) :
    ((passes.map (cost m)).sum + 1) ≤ costBound * (m + 1) ^ 2 := by
  have h (ps : List Pass) : (ps.map (cost m)).sum ≤ (ps.map (cost 1)).sum * (m + 1) ^ 2 := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (pass_cost_bound m p) ih
  unfold costBound
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (h _) (by exact Nat.one_le_pow _ _ (Nat.succ_pos _))

private theorem assemble {m u : ℕ} {mem : ℕ → ℕ} (h : ∀ k ∈ passes, Post m u k mem) :
    Headers m u mem ∧ MoveHeaders m u mem ∧ OddHeaders m mem := by
  have hi (k : Pass) (hk : k ∈ passes) : Post m u k mem := h k hk
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_⟩⟩
  · intro t
    have hw := hi (.linear .strips) (by simp [passes]) t.val t.isLt
    rw [LinearGeometryRAM.eval_strips] at hw
    rw [PrepRAM.rows_length]
    exact hw
  · intro i
    have hw := hi (.linear .rows) (by simp [passes]) i.val i.isLt
    rw [LinearGeometryRAM.eval_rows] at hw
    exact hw
  · intro i
    exact hi .trials (by simp [passes]) i.val i.isLt
  · intro i k
    have hlt : i.val * 3 + k.val < m * 3 := by have := i.isLt; have := k.isLt; omega
    have hw := hi .commits (by simp [passes]) (i.val * 3 + k.val) hlt
    have hr : (i.val * 3 + k.val) / 3 = i.val := by have := k.isLt; omega
    have hk : ((⟨(i.val * 3 + k.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) = k := by
      apply Fin.ext
      have hv := k.isLt
      change (i.val * 3 + k.val) % 3 = k.val
      omega
    change Block.HoldsList (base m 11 + (i.val * 3 + k.val) * 11)
      ((Rubik.Flat.Ternary.CommitScanRAM.fields (RowStepRAM.commitLayout
        (RowGeometryRAM.layout (rows m) m u ((i.val * 3 + k.val) / 3))) _).map Prod.snd) mem at hw
    -- Rewriting the finite column separately keeps the dependent index proof small.
    simp only [hr, hk] at hw
    have he : base m 11 + (i.val * 3 + k.val) * 11 =
        base m 11 + i.val * 33 + k.val * 11 := by ring
    rwa [he] at hw
  · intro k
    have hw := hi (.linear .tails) (by simp [passes]) k.val k.isLt
    rw [LinearGeometryRAM.eval_tails] at hw
    exact hw
  · intro i
    have hw := hi (.linear .tags) (by simp [passes]) i.val i.isLt
    rw [LinearGeometryRAM.eval_tags] at hw
    exact hw
  · exact hi .route (by simp [passes])
  · intro i
    have hw := hi (.linear .planes) (by simp [passes]) i.val i.isLt
    rw [LinearGeometryRAM.eval_planes] at hw
    exact hw
  · intro i
    have hw := hi (.linear .parity) (by simp [passes]) i.val i.isLt
    rw [LinearGeometryRAM.eval_parity] at hw
    have hv := hw ⟨0, Nat.succ_pos _⟩
    change mem (base m 7 + i.val * 1 + 0) = (Conjugated.parity (i.val / wide u)).toNat at hv
    simpa only [Fin.val_zero, Nat.mul_one, Nat.add_zero] using hv
  · intro i hlt
    rw [MovePlan.preparation_length] at hlt
    exact hi (.scan .prep) (by simp [passes]) i hlt
  · exact hi (.scan .mid) (by simp [passes])
  · exact hi (.stage 0) (by simp [passes])
  · exact hi (.stage 1) (by simp [passes])
  · exact hi (.stage 2) (by simp [passes])
  · intro b
    exact hi (.scan (.cross b)) (by cases b <;> simp [passes])


def Registers (m u : ℕ) (x : Data CoreSize) : Prop :=
  ∀ k ∈ passes, Ready m u k (x.comap (RAMRegions.bank (slot k))).regs

theorem exec {m u : ℕ} (hu : 64 ≤ u) (hw : wide u ≤ m) (hl : wide u ≤ 2 * m.log2)
    (x : Data CoreSize) (hr : Registers m u x) :
    ∃ y, ExecWithin (wordWidth m) program x y (costBound * (m + 1) ^ 2) ∧
      (∀ k ∈ passes, Post m u k y.mem) ∧ RawFrame m x.mem y.mem ∧
      ∀ i, (∀ k ∈ passes, i ∉ Set.range (RAMRegions.bank (slot k))) → y.regs i = x.regs i := by
  let active (i : Fin 40) : Prop := slot (atSlot i) = i
  let post (i : Fin 40) (mem : ℕ → ℕ) : Prop := active i → Post m u (atSlot i) mem
  have hlocal (i : Fin 40) {a b : ℕ → ℕ} (h : post i a)
      (hframe : ∀ p, In (base m) i.val p → b p = a p) : post i b := by
    intro hi
    apply post_local hw hu _ (h hi)
    intro p hp
    apply hframe
    have he : number (atSlot i) = i.val := congrArg Fin.val hi
    rwa [he] at hp
  obtain ⟨y, hy, hp, hf, hyreg⟩ := RAMRegions.exec (W := wordWidth m) (base m) (base_mono m)
    (fun i => Ready m u (atSlot i)) post hlocal
    (fun i => cost m (atSlot i)) (passes.map job) x
    (by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
      change Ready m u (atSlot (slot k)) _
      rw [atSlot_slot]
      exact hr k hk)
    jobs_nodup
    (by
      intro j hj z hz
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
      change Ready m u (atSlot (slot k)) _ at hz
      rw [atSlot_slot] at hz
      obtain ⟨y, he, hh, hf⟩ := pass_exec hu hw hl k z hz
      refine ⟨y, ?_, ?_, hf⟩
      · simpa only [show (job k).slot = slot k from rfl, atSlot_slot] using he
      · intro _
        simpa only [show (job k).slot = slot k from rfl, atSlot_slot] using hh)
  have hcost : (((passes.map job).map ((fun i => cost m (atSlot i)) ∘ Job.slot)).sum + 1) =
      (passes.map (cost m)).sum + 1 := by
    rw [List.map_map]
    congr 2
  have hmem : ∀ k ∈ passes, Post m u k y.mem := by
    intro k hk
    simpa only [show (job k).slot = slot k from rfl, atSlot_slot] using hp (job k) (List.mem_map_of_mem hk) (by simp only [active, show (job k).slot = slot k from rfl, atSlot_slot])
  refine ⟨y, hy.mono (hcost.trans_le (total_cost_bound m)), hmem, ?_, ?_⟩
  · intro p hp
    apply hf p
    intro j hj hjp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    exact (not_le_of_gt hp) ((base_mono m (number_bounds k).1).trans hjp.1)
  · intro i hi
    apply hyreg i
    intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    exact hi k hk


abbrev tailBank : Fin 18 → Fin CoreSize :=
  RAMRegions.bank (13 : Fin 40) ∘ Fin.castLE (by decide)

private theorem tailBank_inj : Function.Injective tailBank :=
  (RAMRegions.bank_injective _).comp (Fin.castLE_injective _)

def TailRegisters (m : ℕ) (x : Data CoreSize) : Prop :=
  x.regs (tailBank TailTablesRAM.cursor) = base m 12 ∧
  x.regs (tailBank TailTablesRAM.stop) = base m 12 + 24 ∧
  x.regs (tailBank TailTablesRAM.unit) = 1

def unitFor (m : ℕ) : ℕ := Cube.Slotnet61.integerWidthUnitFor 100000 m

def setup : Code .standard CoreSize := .seq program (TailTablesRAM.code.rename tailBank)

private theorem tail_span {m u : ℕ} (h : wide u ≤ m) :
    3 * TailTablesRAM.slotSize u ≤ pitch m := by
  apply poly_span
  have hp : TailTablesRAM.slotSize u ≤ (m + 1) * (2 * (m + 1)) := by
    unfold TailTablesRAM.slotSize Rubik.Flat.Ternary.TailTableRAM.length
    exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [hp, Nat.zero_le m]

private theorem tail_outside (k : Pass) : number k ≠ 13 := by
  cases k with
  | linear s => cases s <;> decide
  | trials | commits | route => decide
  | stage p => change 17 + p.val ≠ 13; omega
  | scan s => cases s with
    | prep | mid => decide
    | cross b => cases b <;> decide

private theorem tail_unchanged {m u p : ℕ} (hw : wide u ≤ m) (hp : ¬ In (base m) 13 p) :
    p < base m 13 ∨ base m 13 + 3 * TailTablesRAM.slotSize u ≤ p := by
  have h := span_le (s := 13) (t := 14) (by decide) (tail_span hw)
  by_contra hc
  apply hp
  change base m 13 ≤ p ∧ p < base m 14
  exact ⟨by omega, by omega⟩

def SetupCost : ℕ := costBound + 173

theorem setup_exec {m : ℕ} (hu : 64 ≤ unitFor m) (hw : wide (unitFor m) ≤ m)
    (x : Data CoreSize) (hr : Registers m (unitFor m) x) (ht : TailRegisters m x) :
    ∃ y, ExecWithin (wordWidth m) setup x y (SetupCost * (m + 1) ^ 2) ∧
      Headers m (unitFor m) y.mem ∧ MoveHeaders m (unitFor m) y.mem ∧ OddHeaders m y.mem ∧
      TailCells m (unitFor m) y.mem ∧ RawFrame m x.mem y.mem ∧
      ∀ i, i ∉ Set.range tailBank → (∀ k ∈ passes, i ∉ Set.range (RAMRegions.bank (slot k))) →
        y.regs i = x.regs i := by
  let u := unitFor m
  have hm : 0 < m := (EmitRAM.wide_pos (by omega : 0 < unitFor m)).trans_le hw
  obtain ⟨a, ha, hp, haf, har⟩ := exec hu hw (wide_le_log m) x hr
  obtain ⟨hh, _, _⟩ := assemble hp
  have hkeep (i : Fin 18) : (a.comap tailBank).regs i = x.regs (tailBank i) := by
    apply har
    intro k _ h
    obtain ⟨j, hj⟩ := h
    exact RAMRegions.bank_disjoint
      (show slot k ≠ (13 : Fin 40) from fun he => tail_outside k (congrArg Fin.val he)) j _ hj
  have hs : base m 12 + 24 ≤ base m 13 := span_le (by decide)
    (poly_span m _ (by nlinarith))
  have hf := addr_fits hm (within (s := 13) (by decide) (tail_span hw))
  obtain ⟨y, hy, ⟨hcell, hyf⟩, hyr⟩ := ExecWithin.rename_post tailBank_inj
    (TailTablesRAM.exec (a.comap tailBank) hw hf (tail_fits m) hs hh.tails
      ((hkeep _).trans ht.1) ((hkeep _).trans ht.2.1) ((hkeep _).trans ht.2.2))
  have hpost (k : Pass) (hk : k ∈ passes) : Post m u k y.mem := by
    apply post_local hw hu k (hp k hk)
    intro p hpi
    exact hyf p (tail_unchanged hw (outside_of_in (base_mono m) (tail_outside k) hpi))
  obtain ⟨hh', hm', ho'⟩ := assemble hpost
  refine ⟨y, (ha.seq hy).mono ?_, hh', hm', ho', hcell, ?_, ?_⟩
  · unfold SetupCost
    rw [Nat.add_mul]
    have hq : 1 ≤ (m + 1) ^ 2 := by exact Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  · intro p hp
    exact (hyf p (.inl (hp.trans_le (base_mono m (by decide))))).trans (haf p hp)
  · intro i hi hk
    exact (hyr i (fun j hj => hi ⟨j, hj⟩)).trans (har i hk)

end Rubik.Flat.FourChoice.RAMLayout.Geometry
