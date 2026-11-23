module

public import Rubik.CenterCycles
public import Rubik.Permnet61Bound
public meta import Rubik.CenterCycles
import Mathlib.Tactic

/-! Realize the greedy center solve with slice turns that preserve all other orbits. -/

@[expose] public section

namespace Rubik.Cube

open Network

private theorem canonical_check :
    (List.finRange 24).all (fun a =>
      (List.finRange 24).all (fun b =>
        (List.finRange 24).all (fun c =>
          if a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a.val / 4 ≠ b.val / 4 then
            let t := canonicalTriple a b c
            usableTriple t &&
              (List.finRange 24).all (fun k => cycle t.1 t.2.1 t.2.2 k == cycle a b c k)
          else true))) = true := by
  decide +native

private theorem canonical_spec (a b c : Fin 24)
    (h : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a.val / 4 ≠ b.val / 4) :
    let t := canonicalTriple a b c
    usableTriple t = true ∧ cycle t.1 t.2.1 t.2.2 = cycle a b c := by
  have ha := List.all_eq_true.mp canonical_check a (List.mem_finRange a)
  have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
  have hc := List.all_eq_true.mp hb c (List.mem_finRange c)
  let t := canonicalTriple a b c
  change (if a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a.val / 4 ≠ b.val / 4 then
    usableTriple t &&
      (List.finRange 24).all (fun k => cycle t.1 t.2.1 t.2.2 k == cycle a b c k)
    else true) = true at hc
  rw [ite_eq_left h, Bool.and_eq_true_iff] at hc
  refine ⟨hc.1, Equiv.ext fun k => ?_⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 k (List.mem_finRange k))

theorem orbitTarget_val (k : Fin 24) : (orbitTarget k).val = k.val / 4 := by
  fin_cases k <;> rfl

theorem usable_center_perm {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) {p : Equiv.Perm (Fin 24)}
    (hp : UsableCycle orbitTarget p) :
    ∃ w : List (Move m), w.length ≤ 13 ∧
      (∀ k : Fin 24, eval permutation w (speffz d e k) = speffz d e (p k)) ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s := by
  obtain ⟨a, b, c, hab, hac, hbc, hcolor, rfl⟩ := hp
  have hfaces : a.val / 4 ≠ b.val / 4 := by
    intro h
    apply hcolor
    exact Fin.ext ((orbitTarget_val a).trans (h.trans (orbitTarget_val b).symm))
  have h := canonical_spec a b c ⟨hab, hac, hbc, hfaces⟩
  simpa only [h.2] using usable_center_cycle hd he hde (canonicalTriple a b c) h.1

private def shortCycleCheck (a b c : Fin 24) : Bool :=
  let t := canonicalTriple a b c
  usableTriple t && decide ((centerCycleWord t).length ≤ 12)

/-- The greedy solver only needs three-face cycles and a choice of one
helper on the receiving face for each exchange between two faces. -/
private theorem shortCycleChecks :
    (List.finRange 24).all (fun a => (List.finRange 24).all (fun b =>
      if a.val / 4 = b.val / 4 then true else
        ((List.finRange 24).any (fun d => (d != b) && (d.val / 4 == b.val / 4) &&
          shortCycleCheck a d b)) &&
        (List.finRange 24).all (fun c =>
          if c.val / 4 = a.val / 4 ∨ c.val / 4 = b.val / 4 then true
          else shortCycleCheck a b c))) = true := by
  decide +native

private theorem shortCycleChecks_at {a b : Fin 24} (hab : a.val / 4 ≠ b.val / 4) :
    ((List.finRange 24).any (fun d => (d != b) && (d.val / 4 == b.val / 4) &&
      shortCycleCheck a d b)) = true ∧
    (List.finRange 24).all (fun c =>
      if c.val / 4 = a.val / 4 ∨ c.val / 4 = b.val / 4 then true
      else shortCycleCheck a b c) = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp shortCycleChecks a (List.mem_finRange a))
    b (List.mem_finRange b)
  simpa only [ite_eq_right hab, Bool.and_eq_true_iff] using h

private def ShortCenterCycle (p : Equiv.Perm (Fin 24)) : Prop :=
  ∃ t : CenterTriple, usableTriple t = true ∧ (centerCycleWord t).length ≤ 12 ∧
    cycle t.1 t.2.1 t.2.2 = p

private theorem shortCenterCycle_of_check {a b c : Fin 24}
    (hn : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a.val / 4 ≠ b.val / 4)
    (h : shortCycleCheck a b c = true) : ShortCenterCycle (cycle a b c) := by
  simp only [shortCycleCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact ⟨canonicalTriple a b c, h.1, h.2, (canonical_spec a b c hn).2⟩

private theorem face_div_ne {a b : Fin 24} (h : orbitTarget a ≠ orbitTarget b) :
    a.val / 4 ≠ b.val / 4 := by
  intro he
  apply h
  apply Fin.ext
  simpa only [orbitTarget_val] using he

private theorem shortCenterCycle_helper (a b : Fin 24) (hab : orbitTarget a ≠ orbitTarget b) :
    ∃ d, d ≠ b ∧ orbitTarget d = orbitTarget b ∧ ShortCenterCycle (cycle a d b) := by
  have hfaces := face_div_ne hab
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp (shortCycleChecks_at hfaces).1
  simp only [Bool.and_eq_true_iff, bne_iff_ne, beq_iff_eq] at hd
  have hdcolor : orbitTarget d = orbitTarget b := Fin.ext (by simpa only [orbitTarget_val] using hd.1.2)
  have hfaces' : a.val / 4 ≠ d.val / 4 := by rwa [hd.1.2]
  exact ⟨d, hd.1.1, hdcolor, shortCenterCycle_of_check
    ⟨fun h => hfaces' (by rw [h]), fun h => hfaces (by rw [h]), hd.1.1, hfaces'⟩ hd.2⟩

private theorem shortCenterCycle_distinct (a b c : Fin 24)
    (hab : orbitTarget a ≠ orbitTarget b) (hac : orbitTarget a ≠ orbitTarget c)
    (hbc : orbitTarget b ≠ orbitTarget c) : ShortCenterCycle (cycle a b c) := by
  have hfaces := face_div_ne hab
  have h := List.all_eq_true.mp (shortCycleChecks_at hfaces).2 c (List.mem_finRange c)
  have hc : ¬ (c.val / 4 = a.val / 4 ∨ c.val / 4 = b.val / 4) :=
    not_or.mpr ⟨(face_div_ne hac).symm, (face_div_ne hbc).symm⟩
  rw [ite_eq_right hc] at h
  exact shortCenterCycle_of_check
    ⟨fun h => hab (congrArg orbitTarget h), fun h => hac (congrArg orbitTarget h),
     fun h => hbc (congrArg orbitTarget h), hfaces⟩ h

private theorem realize_center_word {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (steps : List (Equiv.Perm (Fin 24)))
    (hs : ∀ p ∈ steps, ShortCenterCycle p) :
    ∃ w : List (Move m), w.length ≤ 12 * steps.length ∧
      (∀ k : Fin 24, eval permutation w (speffz d e k) =
        speffz d e (eval id steps k)) ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s := by
  induction steps with
  | nil => exact ⟨[], Nat.zero_le _, fun _ => rfl, fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨t, ht, htlen, htp⟩ := hs p (by simp)
    obtain ⟨u, hul, hua, huf⟩ := usable_center_cycle_word hd he hde t ht
    obtain ⟨v, hvl, hva, hvf⟩ := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    refine ⟨u ++ v, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.mul_succ]
      omega
    · intro k
      rw [eval_append, eval_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hua, hva, htp]
      rfl
    · intro s h
      rw [eval_append, Equiv.Perm.mul_apply, huf s h, hvf s h]

/-- Solve a single off-diagonal center orbit in at most twelve usable
3-cycles of at most twelve turns each, preserving every other sticker. -/
theorem greedy_center_orbit {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (scramble : List (Move m)) :
    ∃ w : List (Move m), w.length ≤ 144 ∧
      orbitColor d e (execute w (execute scramble solved)) = orbitColor d e solved ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s := by
  let state := faceIndex ∘ orbitColor d e (execute scramble solved)
  obtain ⟨p, hp⟩ := orbitColor_reordered d e scramble
  have hperm : state = permute p.symm orbitTarget := by
    rw [← labeled_solved_orbit d e]
    funext k
    exact congrArg (fun f => faceIndex (f k)) hp
  have hbalance : Balanced orbitTarget state := by
    rw [hperm]
    exact balanced_permute _ _ (fun _ => rfl) _
  obtain ⟨steps, hs, hsolve, hlen⟩ :=
    greedy_solve_with orbitTarget state hbalance ShortCenterCycle
      shortCenterCycle_helper shortCenterCycle_distinct
  obtain ⟨w, hwl, hwa, hwf⟩ := realize_center_word hd he hde steps (fun p hp => (hs p hp).2)
  have hcard := Finset.card_le_univ (wrong orbitTarget state)
  have htw : steps.length ≤ 12 := by
    change _ ≤ Fintype.card (Fin 24) at hcard
    rw [Fintype.card_fin] at hcard
    omega
  refine ⟨w, by omega, ?_, hwf⟩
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

end Rubik.Cube
