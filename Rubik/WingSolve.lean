module

public import Rubik.WingBudget
public import Rubik.WingOrder
public meta import Rubik.WingAlgorithms
import Mathlib.Tactic

/-! A single schedule realizes arbitrary even permutations of the wing orbits. -/

@[expose] public section

namespace Rubik.Cube

open Equiv.Perm

private theorem mem_wingTriples (a b c : Fin 24) :
    (a, b, c) ∈ wingTriples ↔ a < b ∧ a < c ∧ b ≠ c := by
  simp [wingTriples, wingTriplesAt, List.bind_eq_flatMap, and_assoc]

def wingTripleCycle (t : CenterTriple) : Equiv.Perm (Fin 24) := cycle t.1 t.2.1 t.2.2

private theorem wingTriple_fixes (t : CenterTriple) (ht : t ∈ wingTriples) :
    wingTripleCycle t t.1 ≠ t.1 ∧ FixesBelow t.1.val (wingTripleCycle t) := by
  rcases t with ⟨a, b, c⟩
  obtain ⟨hab, hac, hbc⟩ := (mem_wingTriples a b c).mp ht
  have hf := cycle_fixes_iff hab.ne hac.ne hbc
  refine ⟨fun h => (hf a).mp h |>.1 rfl, fun i hi => (hf i).mpr ?_⟩
  exact ⟨ne_of_lt hi, ne_of_lt (hi.trans hab), ne_of_lt (hi.trans hac)⟩

private theorem wingTriple_represents (p : Equiv.Perm (Fin 24)) (hp : p.IsThreeCycle) :
    ∃ t ∈ wingTriples, wingTripleCycle t = p := by
  have hs : p.support.Nonempty := Finset.card_pos.mp (by rw [hp.card_support]; decide)
  let a := p.support.min' hs
  have ha := Finset.min'_mem _ hs
  obtain ⟨b, c, hab, hac, hbc, he⟩ := based_cycle p hp a (mem_support.mp ha)
  have hab' : a ≤ b := Finset.min'_le p.support b (by
    rw [he, mem_support]; exact fun h => (cycle_fixes_iff hab hac hbc b).mp h |>.2.1 rfl)
  have hc : a ≤ c := Finset.min'_le p.support c (by
    rw [he, mem_support]; exact fun h => (cycle_fixes_iff hab hac hbc c).mp h |>.2.2 rfl)
  exact ⟨(a, b, c), (mem_wingTriples _ _ _).mpr
    ⟨lt_of_le_of_ne hab' hab, lt_of_le_of_ne hc hac, hbc⟩, he.symm⟩

private theorem earlierWingTriple (s t : CenterTriple) (hs : s ∈ wingTriples) (ht : t ∈ wingTriples)
    (h : EarlierCycle (wingTripleCycle s) (wingTripleCycle t)) : s.1 < t.1 := by
  obtain ⟨i, hi, hfix, hfix'⟩ := h
  have h₁ := wingTriple_fixes s hs
  have h₂ := wingTriple_fixes t ht
  have hle : s.1.val ≤ i.val := Nat.le_of_not_gt (fun hlt => hi (h₁.2 i hlt))
  have hle' : i.val + 1 ≤ t.1.val := Nat.le_of_not_gt (fun hlt => h₂.1 (hfix' _ hlt))
  omega

private def tripleCode (t : CenterTriple) : ℕ := 576 * t.1.val + 24 * t.2.1.val + t.2.2.val

private theorem code_lt_of_first_lt {s t : CenterTriple} (h : s.1 < t.1) :
    tripleCode s < tripleCode t := by
  unfold tripleCode
  have := s.2.1.isLt
  have := s.2.2.isLt
  change s.1.val < t.1.val at h
  omega

private theorem wingTriples_ordered : wingTriples.Pairwise (fun s t => tripleCode s < tripleCode t) := by
  let emit (a b c : Fin 24) : List CenterTriple :=
    if a < b ∧ a < c ∧ b ≠ c then [(a, b, c)] else []
  have single {a b c : Fin 24} {t : CenterTriple} (ht : t ∈ emit a b c) : t = (a, b, c) := by
    unfold emit at ht
    split at ht <;> simp_all
  have ordered : (List.finRange 24).Pairwise (fun i j => i < j) := by decide +kernel
  change ((List.finRange 24).flatMap fun a => (List.finRange 24).flatMap fun b =>
    (List.finRange 24).flatMap (emit a b)).Pairwise _
  refine List.pairwise_flatMap.mpr ⟨?_, ordered.imp ?_⟩
  · intro a _
    refine List.pairwise_flatMap.mpr ⟨?_, ordered.imp ?_⟩
    · intro b _
      refine List.pairwise_flatMap.mpr ⟨?_, ordered.imp ?_⟩
      · intro c _
        unfold emit
        split <;> simp
      · intro c d hcd s hs t ht
        obtain rfl := single hs
        obtain rfl := single ht
        change 576 * a.val + 24 * b.val + c.val < 576 * a.val + 24 * b.val + d.val
        exact Nat.add_lt_add_left hcd _
    · intro b d hbd s hs t ht
      obtain ⟨c, _, hs⟩ := List.mem_flatMap.mp hs
      obtain ⟨e, _, ht⟩ := List.mem_flatMap.mp ht
      obtain rfl := single hs
      obtain rfl := single ht
      change 576 * a.val + 24 * b.val + c.val < 576 * a.val + 24 * d.val + e.val
      have : b.val < d.val := hbd
      have := c.isLt
      omega
  · intro a b hab s hs t ht
    obtain ⟨c, _, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨d, _, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨e, _, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨f, _, ht⟩ := List.mem_flatMap.mp ht
    obtain rfl := single hs
    obtain rfl := single ht
    exact code_lt_of_first_lt hab

/-- Every even wing permutation has a solution that is a subsequence of
the universal order of the 4,048 wing 3-cycles. -/
theorem wing_factorization (p : Equiv.Perm (Fin 24)) (hp : sign p = 1) :
    ∃ ts : List CenterTriple, ts.Sublist wingTriples ∧
      eval wingTripleCycle ts = p ∧ ts.length ≤ 12 := by
  obtain ⟨steps, horder, hsteps, heval, hlen⟩ := wing_orbit_ordered_twelve p hp
  let rep (q : {q // q ∈ steps}) : CenterTriple := (wingTriple_represents q (hsteps q q.property)).choose
  have hreps (q : {q // q ∈ steps}) :
      rep q ∈ wingTriples ∧ wingTripleCycle (rep q) = q :=
    (wingTriple_represents q (hsteps q q.property)).choose_spec
  let ts := steps.attach.map rep
  have ht (t : CenterTriple) (ht : t ∈ ts) : t ∈ wingTriples := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
    exact (hreps q).1
  have hordered : ts.Pairwise (fun a b => tripleCode a < tripleCode b) := by
    have hearlier : (steps.attach.map Subtype.val).Pairwise EarlierCycle := by
      simpa only [List.attach_map_subtype_val] using horder
    have ha : steps.attach.Pairwise (fun a b => EarlierCycle a.val b.val) :=
      List.pairwise_map.mp hearlier
    apply List.pairwise_map.mpr
    apply ha.imp
    intro q r hqr
    apply code_lt_of_first_lt
    exact earlierWingTriple (rep q) (rep r) (hreps q).1 (hreps r).1
      (by simpa only [(hreps q).2, (hreps r).2] using hqr)
  have hnd : ts.Nodup := hordered.imp fun h => fun he => (ne_of_lt h) (congrArg tripleCode he)
  have hglobal : wingTriples.Nodup :=
    wingTriples_ordered.imp fun h => fun he => (ne_of_lt h) (congrArg tripleCode he)
  let kept := wingTriples.filter fun t => decide (t ∈ ts)
  have hperm : ts.Perm kept := by
    apply (List.perm_ext_iff_of_nodup hnd (hglobal.filter _)).mpr
    intro t
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hh => ⟨ht t hh, hh⟩, And.right⟩
  have heq : ts = kept := hperm.eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim) hordered (wingTriples_ordered.filter _)
  have hmap : ts.map wingTripleCycle = steps := by
    change (steps.attach.map rep).map wingTripleCycle = steps
    calc
      _ = steps.attach.map Subtype.val := by
        rw [List.map_map]
        apply List.map_congr_left
        intro q _
        exact (hreps q).2
      _ = steps := List.attach_map_subtype_val _
  refine ⟨ts, heq.symm ▸ List.filter_sublist, ?_, by simpa [ts] using hlen⟩
  have hrev : ts.reverse.map wingTripleCycle = steps.reverse := by
    rw [List.map_reverse, hmap]
  simpa only [eval, List.map_id, hrev] using heval


private theorem length_filter_indicator {A : Type*} (xs : List A) (p : A → Bool) :
    (xs.filter p).length = (xs.map fun a => if p a then 1 else 0).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> simp [hp, ih, Nat.add_comm]

private theorem sum_exchange {A B : Type*} (xs : List A) (ys : List B) (f : A → B → ℕ) :
    (xs.map fun a => (ys.map (f a)).sum).sum = (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← List.sum_map_add]

/-- Realize any collection of even wing permutations in the batched budget
of Equation (4), excluding the separate parity correction. -/
theorem wing_parallel_solve {m : ℕ} (p : Fin m → Equiv.Perm (Fin 24))
    (hp : ∀ i, sign (p i) = 1) :
    ∃ w : List (Move m), w.length ≤ wingCycleBudget m ∧
      (∀ (i : Fin m) (k : Fin 24) (b : Bool),
        eval permutation w (wingSticker i.succ (wingWire k) b) =
          wingSticker i.succ (wingWire (p i k)) b) ∧
      ∀ s : Sticker m, (∀ (i : Fin m) (k : Fin 24) (b : Bool),
        wingSticker i.succ (wingWire k) b ≠ s) → eval permutation w s = s := by
  let ts (i : Fin m) := (wing_factorization (p i) (hp i)).choose
  have ht (i : Fin m) := (wing_factorization (p i) (hp i)).choose_spec
  let selected (t : CenterTriple) := (List.finRange m).filter fun i => decide (t ∈ ts i)
  have hin (i : Fin m) (t : CenterTriple) : i ∈ selected t ↔ t ∈ ts i := by
    simp [selected]
  have hn (t : CenterTriple) (_ : t ∈ wingTriples) : (selected t).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange m)
  have hfilter (i : Fin m) : (wingTriples.filter fun t => decide (t ∈ ts i)) = ts i := by
    let kept := wingTriples.filter fun t => decide (t ∈ ts i)
    have hglobal : wingTriples.Nodup :=
      wingTriples_ordered.imp fun h => fun he => (ne_of_lt h) (congrArg tripleCode he)
    have hperm : kept.Perm (ts i) := by
      apply (List.perm_ext_iff_of_nodup (hglobal.filter _) ((ht i).1.nodup hglobal)).mpr
      intro t
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hm => ⟨(ht i).1.subset hm, hm⟩⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim)
      (wingTriples_ordered.filter _) (wingTriples_ordered.sublist (ht i).1)
  have hcost : wingSelectionCost selected ≤ 12 * m := by
    have he : wingSelectionCost selected = ((List.finRange m).map fun i => (ts i).length).sum := by
      unfold wingSelectionCost
      simp only [selected, length_filter_indicator]
      rw [sum_exchange]
      simp only [← length_filter_indicator, hfilter]
    rw [he]
    have h := List.sum_le_length_nsmul ((List.finRange m).map fun i => (ts i).length) 12 (by
      intro n hn'
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn'
      exact (ht i).2.2)
    simpa [Nat.mul_comm] using h
  refine ⟨wingScheduleWord selected, wingScheduleWord_budget selected hcost, ?_, ?_⟩
  · intro i k b
    rw [wingScheduleWord_action selected hn i k b]
    have hcycles : wingSelectedCycles selected i = (ts i).map wingTripleCycle := by
      have he : (fun t => decide (i ∈ selected t)) = fun t => decide (t ∈ ts i) := by
        funext t
        simp only [hin]
      rw [wingSelectedCycles, he, hfilter]
      rfl
    rw [hcycles]
    have heval : eval id ((ts i).map wingTripleCycle) = eval wingTripleCycle (ts i) := by
      simp [eval, List.map_reverse]
    rw [heval, (ht i).2.1]
  · intro s hs
    by_cases hm : 0 < m
    · let words (t : CenterTriple) : List (Move m) :=
        match selected t with
        | [] => []
        | i :: ds => wingBatchWord ((i :: ds).map Fin.succ) t
      have hsingle (t : CenterTriple) (ht : t ∈ wingTriples) :
          eval permutation (words t) s = s := by
        cases hsel : selected t with
        | nil => simp [words, hsel]
        | cons i ds =>
          simp only [words, hsel]
          have hd : ((i :: ds).map Fin.succ).Nodup := (hsel ▸ hn t ht).map (Fin.succ_injective m)
          have hz : (0 : Fin (m + 1)) ∉ (i :: ds).map Fin.succ := by
            intro he
            obtain ⟨j, _, hj⟩ := List.mem_map.mp he
            exact Fin.succ_ne_zero j hj
          apply wingBatchWord_fixes hm _ hd hz t ht s
          intro d hd k b
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
          exact hs j k b
      have hfix (ts : List CenterTriple) (ht : ∀ t ∈ ts, t ∈ wingTriples) :
          eval permutation (ts.flatMap words) s = s := by
        induction ts with
        | nil => rfl
        | cons t ts ih =>
          rw [List.flatMap_cons, eval_append, Equiv.Perm.mul_apply, hsingle t (ht t (by simp))]
          exact ih (fun a ha => ht a (by simp [ha]))
      exact hfix _ (fun _ ht => ht)
    · have hnil (t : CenterTriple) : selected t = [] := by
        have : m = 0 := by omega
        subst m
        rfl
      have he (xs : List CenterTriple) : xs.flatMap (fun _ => ([] : List (Move m))) = [] := by
        induction xs <;> simp_all
      simp only [wingScheduleWord, hnil, he, eval_nil, Equiv.Perm.one_apply]

end Rubik.Cube
