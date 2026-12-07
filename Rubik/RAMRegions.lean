module

public import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Compose native routines that write disjoint memory regions.
Each routine has its own bank in the program's fixed register file. -/

@[expose] public section

namespace Rubik.RAMRegions

open Cslib.WordRAM

variable {banks size : ℕ}

def bank (i : Fin banks) (j : Fin size) : Fin (banks * size + 1) :=
  ⟨i.val * size + j.val, by
    have h := Nat.mul_le_mul_right size (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at h
    have := j.isLt
    omega⟩

theorem bank_injective (i : Fin banks) : Function.Injective (bank (size := size) i) := by
  intro j k h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem bank_disjoint {i j : Fin banks} (h : i ≠ j) (a b : Fin size) :
    bank i a ≠ bank j b := by
  intro he
  have hab : i.val * size + a.val = j.val * size + b.val := congrArg Fin.val he
  have hx := a.isLt
  have hy := b.isLt
  have hne : i.val ≠ j.val := fun hh => h (Fin.ext hh)
  rcases lt_or_gt_of_ne hne with hk | hk
  · have hm := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at hm
    omega
  · have hm := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at hm
    omega

structure Job (banks size : ℕ) where
  slot : Fin banks
  code : Code .standard size

abbrev tmp : Fin (banks * size + 1) := ⟨banks * size, Nat.lt_succ_self _⟩

def program : List (Job banks size) → Code .standard (banks * size + 1)
  | [] => .op (.copy tmp tmp)
  | j :: js => .seq (j.code.rename (bank j.slot)) (program js)

def In (base : ℕ → ℕ) (i : ℕ) (p : ℕ) : Prop :=
  base i ≤ p ∧ p < base (i + 1)

theorem outside_of_in {base : ℕ → ℕ} (hb : Monotone base) {i j p : ℕ}
    (hne : i ≠ j) (hi : In base i p) : ¬ In base j p := by
  intro hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge ((hb h).trans hj.1)) hi.2
  · exact (not_lt_of_ge ((hb h).trans hi.1)) hj.2

theorem exec {W : ℕ} (base : ℕ → ℕ) (hb : Monotone base)
    (pre : Fin banks → (Fin size → ℕ) → Prop)
    (post : Fin banks → (ℕ → ℕ) → Prop)
    (locality : ∀ i {a b}, post i a → (∀ p, In base i.val p → b p = a p) → post i b)
    (time : Fin banks → ℕ) (jobs : List (Job banks size)) (x : Data (banks * size + 1))
    (hpre : ∀ j ∈ jobs, pre j.slot (x.comap (bank j.slot)).regs)
    (hn : (jobs.map Job.slot).Nodup)
    (hjobs : ∀ j ∈ jobs, ∀ z : Data size, pre j.slot z.regs →
      ∃ y, ExecWithin W j.code z y (time j.slot) ∧ post j.slot y.mem ∧
        ∀ p, ¬ In base j.slot.val p → y.mem p = z.mem p) :
    ∃ y, ExecWithin W (program jobs) x y ((jobs.map (time ∘ Job.slot)).sum + 1) ∧
      (∀ j ∈ jobs, post j.slot y.mem) ∧
      (∀ p, (∀ j ∈ jobs, ¬ In base j.slot.val p) → y.mem p = x.mem p) ∧
      ∀ i, (∀ j ∈ jobs, i ∉ Set.range (bank j.slot)) → y.regs i = x.regs i := by
  induction jobs generalizing x with
  | nil =>
    have hself : x.set tmp (x.regs tmp) = x := by cases x; simp [Data.set]
    refine ⟨x, ?_, by simp, fun _ _ => rfl, fun _ _ => rfl⟩
    simpa only [program, List.map_nil, List.sum_nil, Nat.zero_add, hself] using
      (ExecWithin.copy (B := .standard) (w := W) (x := x) (d := tmp) (s := tmp))
  | cons j js ih =>
    have hj : j ∈ j :: js := List.mem_cons_self ..
    obtain ⟨a, ha, ⟨hap, haf⟩, har⟩ := ExecWithin.rename_post (bank_injective j.slot)
      (hjobs j hj (x.comap (bank j.slot)) (hpre j hj))
    rw [List.map_cons, List.nodup_cons] at hn
    have hne k (hk : k ∈ js) : k.slot ≠ j.slot := fun he =>
      hn.1 (he ▸ List.mem_map_of_mem hk)
    have hlook k (hk : k ∈ js) :
        (a.comap (bank k.slot)).regs = (x.comap (bank k.slot)).regs := by
      funext i
      exact har _ (fun p he => bank_disjoint (hne k hk) i p he.symm)
    obtain ⟨y, hy, hyp, hym, hyr⟩ := ih a
      (fun k hk => hlook k hk ▸ hpre k (List.mem_cons_of_mem _ hk))
      hn.2 (fun k hk => hjobs k (List.mem_cons_of_mem _ hk))
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · simpa only [program, List.map_cons, List.sum_cons, Function.comp_apply, Nat.add_assoc]
        using ha.seq hy
    · intro k hk
      rcases List.mem_cons.mp hk with he | hk
      · subst k
        exact locality j.slot hap (fun p hp => hym p (fun k hk =>
          outside_of_in hb (fun he => hne k hk (Fin.ext he.symm)) hp))
      · exact hyp k hk
    · intro p hp
      exact (hym p (fun k hk => hp k (List.mem_cons_of_mem _ hk))).trans (haf p (hp j hj))
    · intro i hi
      exact (hyr i (fun k hk => hi k (List.mem_cons_of_mem _ hk))).trans
        (har i (fun a he => hi j hj ⟨a, he⟩))

end Rubik.RAMRegions
