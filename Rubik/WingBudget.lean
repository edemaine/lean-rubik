module

public import Rubik.WingAlgorithms
public meta import Rubik.WingAlgorithms
import Mathlib.Tactic

/-! Charge the batched wing schedule using the certified length histogram. -/

@[expose] public section

namespace Rubik.Cube

def wingSelectionCost {m : ℕ} (selected : CenterTriple → List (Fin m)) : ℕ :=
  (wingTriples.map fun t => (selected t).length).sum

def wingScheduleWord {m : ℕ} (selected : CenterTriple → List (Fin m)) : List (Move m) :=
  wingTriples.flatMap fun t =>
    match selected t with
    | [] => []
    | i :: ds => wingBatchWord ((i :: ds).map Fin.succ) t

def wingScheduleExcess (slope : ℕ) : ℕ :=
  (wingTriples.map fun t => (wingCycleWord t).length - slope).sum

theorem wingScheduleExcess_eq :
    ([13, 12, 10, 9, 8, 2] : List ℕ).map wingScheduleExcess =
      [0, 192, 1344, 2368, 4304, 28592] := by
  decide +native

theorem wingScheduleWord_length_le {m slope : ℕ}
    (hslope : 2 ≤ slope) (selected : CenterTriple → List (Fin m)) :
    (wingScheduleWord selected).length ≤ slope * wingSelectionCost selected + wingScheduleExcess slope := by
  let words (t : CenterTriple) : List (Move m) :=
    match selected t with
    | [] => []
    | i :: ds => wingBatchWord ((i :: ds).map Fin.succ) t
  let charge (t : CenterTriple) := slope * (selected t).length + ((wingCycleWord t).length - slope)
  have hword (t : CenterTriple) (ht : t ∈ wingTriples) : (words t).length ≤ charge t := by
    cases h : selected t with
    | nil => simp [words, h]
    | cons i ds =>
      simp only [words, charge, h]
      rw [wingBatchWord_length _ _ ht, List.length_map]
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      have hp := Nat.mul_le_mul_right ds.length hslope
      omega
  have h (triples : List CenterTriple) (hsub : ∀ t ∈ triples, t ∈ wingTriples) :
      (triples.flatMap words).length ≤
        slope * (triples.map fun t => (selected t).length).sum +
          (triples.map fun t => (wingCycleWord t).length - slope).sum := by
    induction triples with
    | nil => simp
    | cons t ts ih =>
      have ht := hword t (hsub t (by simp))
      have htail := ih (fun t ht => hsub t (by simp [ht]))
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Nat.mul_add]
      unfold charge at ht
      omega
  exact h _ (fun _ ht => ht)

def wingCycleBudget (m : ℕ) : ℕ :=
  min (156 * m) (min (144 * m + 192) (min (120 * m + 1344)
    (min (108 * m + 2368) (min (96 * m + 4304) (24 * m + 28592)))))

/-- The six affine bounds of Equation (4), before parity correction. -/
theorem wingScheduleWord_budget {m : ℕ} (selected : CenterTriple → List (Fin m))
    (hselection : wingSelectionCost selected ≤ 12 * m) :
    (wingScheduleWord selected).length ≤ wingCycleBudget m := by
  have hex (s e : ℕ) (hs : 2 ≤ s) (he : wingScheduleExcess s = e) :
      (wingScheduleWord selected).length ≤ (s * 12) * m + e := by
    calc
      _ ≤ s * wingSelectionCost selected + wingScheduleExcess s :=
        wingScheduleWord_length_le hs selected
      _ ≤ _ := by rw [he, Nat.mul_assoc]; gcongr
  have hall := wingScheduleExcess_eq
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hall
  unfold wingCycleBudget
  refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_))))
  · simpa using hex 13 0 (by decide) hall.1
  · exact hex 12 192 (by decide) hall.2.1
  · exact hex 10 1344 (by decide) hall.2.2.1
  · exact hex 9 2368 (by decide) hall.2.2.2.1
  · exact hex 8 4304 (by decide) hall.2.2.2.2.1
  · exact hex 2 28592 (by decide) hall.2.2.2.2.2

def wingSelectedCycles {m : ℕ} (selected : CenterTriple → List (Fin m)) (i : Fin m) :
    List (Equiv.Perm (Fin 24)) :=
  (wingTriples.filter fun t => decide (i ∈ selected t)).map fun t => cycle t.1 t.2.1 t.2.2

/-- The physical schedule applies the selected cycles in their common order. -/
theorem wingScheduleWord_action {m : ℕ} (selected : CenterTriple → List (Fin m))
    (hn : ∀ t ∈ wingTriples, (selected t).Nodup) (i : Fin m) (k : Fin 24) (b : Bool) :
    eval permutation (wingScheduleWord selected) (wingSticker i.succ (wingWire k) b) =
      wingSticker i.succ (wingWire (eval id (wingSelectedCycles selected i) k)) b := by
  let words (t : CenterTriple) : List (Move m) :=
    match selected t with
    | [] => []
    | j :: ds => wingBatchWord ((j :: ds).map Fin.succ) t
  let cycles (ts : List CenterTriple) :=
    (ts.filter fun t => decide (i ∈ selected t)).map fun t => cycle t.1 t.2.1 t.2.2
  have hsingle (t : CenterTriple) (ht : t ∈ wingTriples) (k : Fin 24) :
      eval permutation (words t) (wingSticker i.succ (wingWire k) b) =
        wingSticker i.succ (wingWire (if i ∈ selected t then cycle t.1 t.2.1 t.2.2 k else k)) b := by
    cases h : selected t with
    | nil => simp [words, h]
    | cons j ds =>
      have hd : ((j :: ds).map Fin.succ).Nodup := (h ▸ hn t ht).map (Fin.succ_injective m)
      have hzero : (0 : Fin (m + 1)) ∉ (j :: ds).map Fin.succ := by
        intro hmem
        obtain ⟨d, _, he⟩ := List.mem_map.mp hmem
        exact Fin.succ_ne_zero d he
      have he : i.succ ∈ (j :: ds).map Fin.succ ↔ i ∈ j :: ds := by
        simp [Fin.succ_inj]
      simpa only [words, h, he] using
        wingBatchWord_action (Fin.succ_ne_zero i) _ hd hzero t ht k b
  have h (ts : List CenterTriple) (hsub : ∀ t ∈ ts, t ∈ wingTriples) (k : Fin 24) :
      eval permutation (ts.flatMap words) (wingSticker i.succ (wingWire k) b) =
        wingSticker i.succ (wingWire (eval id (cycles ts) k)) b := by
    induction ts generalizing k with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons, eval_append, Equiv.Perm.mul_apply, hsingle t (hsub t (by simp)),
        ih (fun t ht => hsub t (by simp [ht]))]
      by_cases hi : i ∈ selected t <;> simp [cycles, hi, eval_cons, Equiv.Perm.mul_apply]
  exact h _ (fun _ ht => ht) k

end Rubik.Cube
