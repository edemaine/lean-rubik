module

public import Rubik.CenterCycles
public import Rubik.Permnet61Bound
public meta import Rubik.CenterCycles
import Mathlib.Tactic

/-! Realize the greedy center solve with slice turns that preserve all other orbits. -/

@[expose] public section

namespace Rubik.Cube

open Network

private theorem cycle_rotate {a b c : Fin 24} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cycle b c a = cycle a b c := by
  apply Equiv.ext
  intro k
  rcases eq_or_ne k a with rfl | ha
  · simp [cycle, Equiv.swap_apply_of_ne_of_ne, hab, hab.symm, hac, hbc]
  rcases eq_or_ne k b with rfl | hb
  · simp [cycle, Equiv.swap_apply_of_ne_of_ne, hac.symm, hbc.symm]
  rcases eq_or_ne k c with rfl | hc
  · simp [cycle, Equiv.swap_apply_of_ne_of_ne, hac.symm, hbc.symm]
  · simp [cycle, Equiv.swap_apply_of_ne_of_ne, ha, hb, hc]

private theorem canonical_spec (a b c : Fin 24)
    (h : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a.val / 4 ≠ b.val / 4) :
    let t := canonicalTriple a b c
    usableTriple t = true ∧ cycle t.1 t.2.1 t.2.2 = cycle a b c := by
  obtain ⟨hab, hac, hbc, hface⟩ := h
  have usable {x y z : Fin 24} (hxy : x < y) (hxz : x < z) (hyz : y ≠ z)
      (hfaces : ¬ (x.val / 4 = y.val / 4 ∧ x.val / 4 = z.val / 4)) :
      usableTriple (x, y, z) = true := by
    simpa [usableTriple, hxy, hxz, hyz] using (not_and_or.mp hfaces)
  dsimp only
  unfold canonicalTriple
  split
  · rename_i ha
    exact ⟨usable (lt_of_le_of_ne ha.1 hab) (lt_of_le_of_ne ha.2 hac) hbc
      (fun he => hface he.1), rfl⟩
  · rename_i ha
    split
    · rename_i hb
      have hba : b < a := by omega
      exact ⟨usable (lt_of_le_of_ne hb hbc) hba hac.symm (fun he => hface he.2.symm),
        cycle_rotate hab hac hbc⟩
    · rename_i hb
      have hca : c < a := by omega
      have hcb : c < b := by omega
      exact ⟨usable hca hcb hab (fun he => hface (he.1.symm.trans he.2)),
        (cycle_rotate hbc hab.symm hac.symm).trans (cycle_rotate hab hac hbc)⟩

theorem orbitTarget_val (k : Fin 24) : (orbitTarget k).val = k.val / 4 := by
  fin_cases k <;> rfl

theorem usableCycle_representation {p : Equiv.Perm (Fin 24)} (hp : UsableCycle orbitTarget p) :
    ∃ t : CenterTriple, usableTriple t = true ∧ cycle t.1 t.2.1 t.2.2 = p := by
  obtain ⟨a, b, c, hab, hac, hbc, hcolor, rfl⟩ := hp
  have hfaces : a.val / 4 ≠ b.val / 4 := by
    intro h
    apply hcolor
    exact Fin.ext ((orbitTarget_val a).trans (h.trans (orbitTarget_val b).symm))
  exact ⟨canonicalTriple a b c, canonical_spec a b c ⟨hab, hac, hbc, hfaces⟩⟩

theorem usable_center_perm {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) {p : Equiv.Perm (Fin 24)}
    (hp : UsableCycle orbitTarget p) :
    ∃ w : List (Move m), w.length ≤ 12 ∧
      (∀ k : Fin 24, eval permutation w (speffz d e k) = speffz d e (p k)) ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s := by
  obtain ⟨t, ht, rfl⟩ := usableCycle_representation hp
  exact usable_center_cycle hd he hde t ht

/-- Realize a list of usable cycles through a given single-cycle implementation. -/
private theorem realize_center_word {m : ℕ} {d e : Fin (m + 1)}
    (allowed : Move m → Prop)
    (realize : ∀ p : Equiv.Perm (Fin 24), UsableCycle orbitTarget p →
      ∃ w : List (Move m), w.length ≤ 12 ∧
        (∀ k : Fin 24, eval permutation w (speffz d e k) = speffz d e (p k)) ∧
        (∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s) ∧
        ∀ u ∈ w, allowed u)
    (steps : List (Equiv.Perm (Fin 24))) (hs : ∀ p ∈ steps, UsableCycle orbitTarget p) :
    ∃ w : List (Move m), w.length ≤ 12 * steps.length ∧
      (∀ k : Fin 24, eval permutation w (speffz d e k) =
        speffz d e (eval id steps k)) ∧
      (∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s) ∧
      ∀ u ∈ w, allowed u := by
  induction steps with
  | nil => exact ⟨[], Nat.zero_le _, fun _ => rfl, fun _ _ => rfl, by simp⟩
  | cons p ps ih =>
    obtain ⟨u, hul, hua, huf, hus⟩ := realize p (hs p (by simp))
    obtain ⟨v, hvl, hva, hvf, hvs⟩ := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    refine ⟨u ++ v, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.mul_succ]
      omega
    · intro k
      rw [eval_append, eval_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hua, hva]
      rfl
    · intro s h
      rw [eval_append, Equiv.Perm.mul_apply, huf s h, hvf s h]
    · intro t ht
      exact (List.mem_append.mp ht).elim (hus t) (hvs t)

/-- Solve any center orbit with a physical implementation of its usable cycles. -/
theorem greedy_center_orbit_of_supported {m : ℕ} {d e : Fin (m + 1)}
    (allowed : Move m → Prop)
    (realize : ∀ p : Equiv.Perm (Fin 24), UsableCycle orbitTarget p →
      ∃ w : List (Move m), w.length ≤ 12 ∧
        (∀ k : Fin 24, eval permutation w (speffz d e k) = speffz d e (p k)) ∧
        (∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s) ∧
        ∀ u ∈ w, allowed u)
    (scramble : List (Move m)) :
    ∃ w : List (Move m), w.length ≤ 144 ∧
      orbitColor d e (execute w (execute scramble solved)) = orbitColor d e solved ∧
      (∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s) ∧
      ∀ u ∈ w, allowed u := by
  let state := faceIndex ∘ orbitColor d e (execute scramble solved)
  obtain ⟨p, hp⟩ := orbitColor_reordered d e scramble
  have hperm : state = permute p.symm orbitTarget := by
    rw [← labeled_solved_orbit d e]
    funext k
    exact congrArg (fun f => faceIndex (f k)) hp
  have hbalance : Balanced orbitTarget state := by
    rw [hperm]
    exact balanced_permute _ _ (fun _ => rfl) _
  have hsize (c : Color) : 2 ≤ (fiber orbitTarget c).card := by
    fin_cases c <;> decide
  obtain ⟨steps, hs, hsolve, hlen⟩ := greedy_solve orbitTarget state hbalance hsize
  obtain ⟨w, hwl, hwa, hwf, hws⟩ := realize_center_word allowed realize steps hs
  have hcard := Finset.card_le_univ (wrong orbitTarget state)
  have htw : steps.length ≤ 12 := by
    change _ ≤ Fintype.card (Fin 24) at hcard
    rw [Fintype.card_fin] at hcard
    omega
  refine ⟨w, by omega, ?_, hwf, hws⟩
  funext k
  have hback : (eval permutation w).symm (speffz d e k) =
      speffz d e ((eval id steps).symm k) := by
    apply (Equiv.symm_apply_eq _).mpr
    rw [hwa, Equiv.apply_symm_apply]
  apply faceIndex_injective
  change faceIndex (execute scramble solved ((eval permutation w).symm (speffz d e k))) =
    faceIndex (solved (speffz d e k))
  rw [hback]
  exact (congrFun hsolve k).trans (congrFun (labeled_solved_orbit d e) k).symm

/-- Solve any center orbit with a physical implementation of its usable cycles. -/
theorem greedy_center_orbit_of {m : ℕ} {d e : Fin (m + 1)}
    (realize : ∀ p : Equiv.Perm (Fin 24), UsableCycle orbitTarget p →
      ∃ w : List (Move m), w.length ≤ 12 ∧
        (∀ k : Fin 24, eval permutation w (speffz d e k) =
          speffz d e (p k)) ∧
        ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s)
    (scramble : List (Move m)) :
    ∃ w : List (Move m), w.length ≤ 144 ∧
      orbitColor d e (execute w (execute scramble solved)) = orbitColor d e solved ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s := by
  obtain ⟨w, hl, ha, hf, _⟩ := greedy_center_orbit_of_supported (fun _ => True)
    (fun p hp => by obtain ⟨w, hl, ha, hf⟩ := realize p hp
                    exact ⟨w, hl, ha, hf, fun _ _ => trivial⟩) scramble
  exact ⟨w, hl, ha, hf⟩

/-- Solve a single off-diagonal center orbit in at most twelve usable
3-cycles of at most twelve turns each, preserving every other sticker. -/
theorem greedy_center_orbit {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (scramble : List (Move m)) :
    ∃ w : List (Move m), w.length ≤ 144 ∧
      orbitColor d e (execute w (execute scramble solved)) = orbitColor d e solved ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s :=
  greedy_center_orbit_of (fun _ => usable_center_perm hd he hde) scramble

/-- This repair uses only the outer turns and the two depths of its orbit. -/
theorem greedy_center_orbit_supported {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (scramble : List (Move m)) :
    ∃ w : List (Move m), w.length ≤ 144 ∧
      orbitColor d e (execute w (execute scramble solved)) = orbitColor d e solved ∧
      (∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s) ∧
      ∀ u ∈ w, u.2.1.1 = 0 ∨ u.2.1.1 = d ∨ u.2.1.1 = e := by
  apply greedy_center_orbit_of_supported _ _ scramble
  intro p hp
  obtain ⟨t, ht, rfl⟩ := usableCycle_representation hp
  obtain ⟨w, hw, ha, hf, hs⟩ := usable_center_cycle_word_supported hd he hde t ht
  have h := centerCycleWord_correct t ht
  simp only [checkCenterCycle, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact ⟨w, hw.le.trans h.1.1, ha, hf, hs⟩

end Rubik.Cube
