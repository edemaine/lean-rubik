module

public import Rubik.Slotnet61LookaheadEligibility
import all Rubik.Slotnet61LookaheadEligibility
import all Rubik.Slotnet61LookaheadFirstGoodPolicy
import Mathlib.Tactic

/-! Normalize the sum of two sparse pullbacks into a sorted count table.
The normalization combines weights only when their keys actually agree. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork Finset

def mergeEqualNeighbors {S : Type*} [DecidableEq S] : List (S × Nat) → List (S × Nat)
  | [] => []
  | (key, count) :: tail =>
    match mergeEqualNeighbors tail with
    | [] => [(key, count)]
    | (next, weight) :: rest =>
      if key = next then (key, count + weight) :: rest else (key, count) :: (next, weight) :: rest

theorem sparseCount_mergeEqualNeighbors {S : Type*} [DecidableEq S] (rows : List (S × Nat)) (x : S) :
    sparseCount (mergeEqualNeighbors rows) x = sparseCount rows x := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨key, count⟩ := row
    cases hr : mergeEqualNeighbors rows with
    | nil =>
      rw [hr] at ih
      simp only [sparseCount, List.map_nil, List.sum_nil] at ih
      simp [mergeEqualNeighbors, hr, sparseCount, ← ih]
    | cons row rest =>
      obtain ⟨next, weight⟩ := row
      rw [hr] at ih
      simp only [mergeEqualNeighbors, hr]
      by_cases h : key = next
      · subst next
        simp only [↓reduceIte, sparseCount, List.map_cons, List.sum_cons] at ih ⊢
        by_cases hx : key = x <;> simp only [hx, ↓reduceIte] at ih ⊢ <;> omega
      · rw [ite_eq_right h]
        simp only [sparseCount, List.map_cons, List.sum_cons] at ih ⊢
        omega

def sparseNormalize {S : Type*} [DecidableEq S] (order : S → S → Bool)
    (rows : List (S × Nat)) : List (S × Nat) :=
  mergeEqualNeighbors (rows.mergeSort fun a b => order a.1 b.1)

theorem sparseCount_normalize {S : Type*} [DecidableEq S] (order : S → S → Bool)
    (rows : List (S × Nat)) (x : S) :
    sparseCount (sparseNormalize order rows) x = sparseCount rows x := by
  rw [sparseNormalize, sparseCount_mergeEqualNeighbors]
  unfold sparseCount
  exact ((List.mergeSort_perm rows _).map (fun (key, value) =>
    if key = x then value else (0 : Nat))).sum_eq

def sparseStep {S : Type*} [DecidableEq S] (order : S → S → Bool)
    (stage : Bool → Equiv.Perm S) (rows : List (S × Nat)) : List (S × Nat) :=
  sparseNormalize order (sparsePull (stage false) rows ++ sparsePull (stage true) rows)

theorem sparseStep_sound {S : Type*} [DecidableEq S] (order : S → S → Bool)
    (stage : Bool → Equiv.Perm S) (rows : List (S × Nat)) (x : S) :
    sparseCount (sparseStep order stage rows) x =
      sparseCount rows (stage false x) + sparseCount rows (stage true x) := by
  rw [sparseStep, sparseCount_normalize, sparseCount_step]

/-- A fiber fixed by both branches can be checked on its own. This
bounds the size of each sort by the number of states sharing the
untouched wires. -/
theorem sparseStep_fiber_sound {S K : Type*} [DecidableEq S] [DecidableEq K]
    (order : S → S → Bool) (stage : Bool → Equiv.Perm S)
    (tag : S → K) (fixed : ∀ q x, tag (stage q x) = tag x)
    (rows : List (S × Nat)) (x : S) :
    sparseCount (sparseStep order stage
      (rows.filter fun r => decide (tag r.1 = tag x))) x =
      sparseCount (sparseStep order stage rows) x := by
  have retain (y : S) (h : tag y = tag x) :
      sparseCount (rows.filter fun r => decide (tag r.1 = tag x)) y = sparseCount rows y := by
    induction rows with
    | nil => rfl
    | cons row tail ih =>
      obtain ⟨key, count⟩ := row
      by_cases he : key = y
      · subst key
        simp only [List.filter_cons, h, decide_true, ↓reduceIte, sparseCount, List.map_cons,
          List.sum_cons] at ih ⊢
        omega
      · simp only [List.filter_cons]
        split <;> simp [sparseCount, he] at ih ⊢ <;> exact ih
  rw [sparseStep_sound, sparseStep_sound, retain _ (fixed false x), retain _ (fixed true x)]

abbrev PaletteState := BitVec 24 × BitVec 24

def paletteStep (stage : SwapOptions 24) (bit : Bool) : Equiv.Perm PaletteState :=
  (eval bitSwap (stage bit)).prodCongr (eval bitSwap (stage bit))

/-- The observations on a wire outside both branch words are invariant. -/
theorem paletteStep_fixed_wire (stage : SwapOptions 24) (bit : Bool) (x : PaletteState)
    (wire : Fin 24) (fixed : ∀ q, ∀ pair ∈ stage q, wire ≠ pair.1 ∧ wire ≠ pair.2) :
    let observe (y : PaletteState) := (y.1.getLsbD wire.val, y.2.getLsbD wire.val)
    observe (paletteStep stage bit x) = observe x := by
  have replay (swaps : List (Fin 24 × Fin 24))
      (hf : ∀ pair ∈ swaps, wire ≠ pair.1 ∧ wire ≠ pair.2) (z : BitVec 24) :
      (eval bitSwap swaps z).getLsbD wire.val = z.getLsbD wire.val := by
    induction swaps generalizing z with
    | nil => rfl
    | cons pair tail ih =>
      rw [eval_cons, Equiv.Perm.mul_apply]
      rw [ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))]
      obtain ⟨h₁, h₂⟩ := hf pair List.mem_cons_self
      exact (getLsbD_swapBits pair.1 pair.2 wire z).trans
        (congrArg (fun i : Fin 24 => z.getLsbD i.val) (Equiv.swap_apply_of_ne_of_ne h₁ h₂))
  exact Prod.ext (replay _ (fixed bit) x.1) (replay _ (fixed bit) x.2)

/-- Pull a paired mask through a swap word in reverse execution order. -/
def undoPaletteSwaps : List (Fin 24 × Fin 24) → PaletteState → PaletteState
  | [], x => x
  | (a, b) :: rest, x =>
    let y := undoPaletteSwaps rest x
    (swapBits a b y.1, swapBits a b y.2)

private theorem undoPaletteSwaps_eq (swaps : List (Fin 24 × Fin 24)) (x : PaletteState) :
    undoPaletteSwaps swaps x = ((eval bitSwap swaps).prodCongr (eval bitSwap swaps)).symm x := by
  let p := (eval bitSwap swaps).prodCongr (eval bitSwap swaps)
  change _ = p.symm x
  apply p.injective
  rw [Equiv.apply_symm_apply]
  dsimp only [p, Equiv.prodCongr_apply]
  induction swaps with
  | nil => rfl
  | cons swap rest ih =>
    rcases swap with ⟨a, b⟩
    simp only [undoPaletteSwaps, eval_cons]
    change (eval bitSwap rest (swapBits a b (swapBits a b (undoPaletteSwaps rest x).1)),
      eval bitSwap rest (swapBits a b (swapBits a b (undoPaletteSwaps rest x).2))) = x
    rw [swapBits_involutive, swapBits_involutive]
    exact ih

def paletteStateKey (x : PaletteState) : Nat := x.1.toNat + (x.2.toNat <<< 24)

def paletteStateFromKey (key : Nat) : PaletteState :=
  (BitVec.ofNat 24 key, BitVec.ofNat 24 (key >>> 24))

def paletteRows (raw : List (Nat × Nat)) : List (PaletteState × Nat) :=
  raw.map fun (key, count) => (paletteStateFromKey key, count)

def paletteRowKeys (rows : List (PaletteState × Nat)) : List (Nat × Nat) :=
  rows.map fun (state, count) => (paletteStateKey state, count)

theorem paletteStateFromKey_paletteStateKey (x : PaletteState) :
    paletteStateFromKey (paletteStateKey x) = x := by
  rcases x with ⟨x, y⟩
  have hx := x.isLt
  have hy := y.isLt
  apply Prod.ext <;> apply BitVec.eq_of_toNat_eq
  · change (x.toNat + (y.toNat <<< 24)) % 2 ^ 24 = x.toNat
    rw [Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  · change ((x.toNat + (y.toNat <<< 24)) >>> 24) % 2 ^ 24 = y.toNat
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (by decide : 0 < (2 : Nat) ^ 24),
      Nat.div_eq_of_lt hx, Nat.zero_add, Nat.mod_eq_of_lt hy]

theorem paletteRows_rowKeys (rows : List (PaletteState × Nat)) :
    paletteRows (paletteRowKeys rows) = rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    obtain ⟨x, count⟩ := row
    change (paletteStateFromKey (paletteStateKey x), count) :: paletteRows (paletteRowKeys tail) = _
    rw [paletteStateFromKey_paletteStateKey, ih]

/-- Sort paired masks by their 48-bit keys using binary partitions. -/
def paletteRadixSort : Nat → List (PaletteState × Nat) → List (PaletteState × Nat)
  | 0, rows => rows
  | k + 1, rows =>
    match rows with
    | [] => []
    | [row] => [row]
    | _ :: _ :: _ =>
      let upper (row : PaletteState × Nat) := (paletteStateKey row.1).testBit k
      paletteRadixSort k (rows.filter fun row => !upper row) ++
        paletteRadixSort k (rows.filter upper)

private theorem sparseCount_append {S : Type*} [DecidableEq S] (a b : List (S × Nat)) (x : S) :
    sparseCount (a ++ b) x = sparseCount a x + sparseCount b x := by
  simp only [sparseCount, List.map_append, List.sum_append]

private theorem sparseCount_partition {S : Type*} [DecidableEq S]
    (test : S × Nat → Bool) (rows : List (S × Nat)) (x : S) :
    sparseCount (rows.filter fun row => !test row) x + sparseCount (rows.filter test) x =
      sparseCount rows x := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    cases h : test row <;>
      simp only [List.filter_cons, h, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        sparseCount, List.map_cons, List.sum_cons] at ih ⊢ <;> omega

theorem paletteRadixSort_sound (digits : Nat) (rows : List (PaletteState × Nat)) (x : PaletteState) :
    sparseCount (paletteRadixSort digits rows) x = sparseCount rows x := by
  induction digits generalizing rows with
  | zero => rfl
  | succ digits ih =>
    rcases rows with _ | ⟨a, _ | ⟨b, tail⟩⟩
    · rfl
    · rfl
    · simp only [paletteRadixSort, sparseCount_append, ih, sparseCount_partition]

def paletteSparseStep (stage : SwapOptions 24) (raw : List (Nat × Nat)) : List (Nat × Nat) :=
  let pull (bit : Bool) : List (PaletteState × Nat) :=
    (paletteRows raw).map fun (x, count) => (undoPaletteSwaps (stage bit) x, count)
  paletteRowKeys (mergeEqualNeighbors (paletteRadixSort 48 (pull false ++ pull true)))

theorem paletteSparseStep_sound (stage : SwapOptions 24) (prior next : List (Nat × Nat))
    (checked : paletteSparseStep stage prior = next) (x : PaletteState) :
    sparseCount (paletteRows next) x =
      sparseCount (paletteRows prior) (paletteStep stage false x) +
      sparseCount (paletteRows prior) (paletteStep stage true x) := by
  rw [← checked, paletteSparseStep, paletteRows_rowKeys, sparseCount_mergeEqualNeighbors,
    paletteRadixSort_sound]
  simp only [undoPaletteSwaps_eq]
  exact sparseCount_step (paletteStep stage) _ x

/-- Seed weights are one for the six exceptional first-finisher outputs. -/
def paletteTerminalRows : List (Nat × Nat) :=
  [23, 86, 106, 149, 169, 232].map fun a => (255 + (a <<< 24), 1)

theorem paletteTerminalRows_sound (x : PaletteState) :
    sparseCount (paletteRows paletteTerminalRows) x = (firstPaletteTerminal x).toNat := by
  rcases x with ⟨x, y⟩
  let states : List PaletteState :=
    [(255#24, 23#24), (255#24, 86#24), (255#24, 106#24),
      (255#24, 149#24), (255#24, 169#24), (255#24, 232#24)]
  have seeds : paletteRows paletteTerminalRows = states.map (fun x => (x, 1)) := by
    decide +kernel
  have hn : states.Nodup := by decide +kernel
  have hc (s : List PaletteState) :
      sparseCount (s.map (fun x => (x, 1))) (x, y) = s.count (x, y) := by
    induction s with
    | nil => rfl
    | cons v rest ih =>
      simp only [List.map_cons, sparseCount, List.sum_cons, List.count_cons, beq_iff_eq] at ih ⊢
      rw [ih, Nat.add_comm]
  rw [seeds, hc, hn.count]
  have ranges : badPaletteMasks 0 = [23, 86, 106, 232, 169, 149] := by decide +kernel
  have hp (a : BitVec 24) :
      y = a ↔ y.toNat = a.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  have hmem : (x, y) ∈ states ↔ firstPaletteTerminal (x, y) = true := by
    simp only [states, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      firstPaletteTerminal, Bool.and_eq_true, beq_iff_eq, ranges,
      List.contains_iff_mem, hp]
    tauto
  simp only [hmem]
  cases firstPaletteTerminal (x, y) <;> rfl

def paletteSparseBackward : List (SwapOptions 24) → List (Nat × Nat)
  | [] => paletteTerminalRows
  | stage :: tail => paletteSparseStep stage (paletteSparseBackward tail)

theorem paletteSparseBackward_sound (stages : List (SwapOptions 24)) (x : PaletteState) :
    sparseCount (paletteRows (paletteSparseBackward stages)) x =
      continuationCount firstPaletteTerminal (stages.map paletteStep) x := by
  induction stages generalizing x with
  | nil => exact paletteTerminalRows_sound x
  | cons stage tail ih =>
    simp only [paletteSparseBackward, List.map_cons, continuationCount]
    rw [paletteSparseStep_sound stage _ _ rfl, ih, ih]

/-- A certified suffix table counts the words taking an input coloring to
an exceptional first palette. -/
theorem paletteSparseBackward_counts_words (stages : List (SwapOptions 24)) (input : Fin 24 → Color) :
    ∃ words : Finset (List Bool),
      (∀ word, word ∈ words ↔ word.length = stages.length ∧
        firstPaletteTerminal
          (firstPaletteState (eval colorSwap (chosenSwaps stages word) input)) = true) ∧
      words.card = sparseCount (paletteRows (paletteSparseBackward stages)) (firstPaletteState input) := by
  let action (swap : Fin 24 × Fin 24) := (bitSwap swap).prodCongr (bitSwap swap)
  have act (swaps : List (Fin 24 × Fin 24)) (x : PaletteState) :
      eval action swaps x = (eval bitSwap swaps x.1, eval bitSwap swaps x.2) := by
    induction swaps generalizing x with
    | nil => rfl
    | cons swap rest ih =>
      simp only [eval_cons, Equiv.Perm.mul_apply, ih, action, Equiv.prodCongr_apply]
      rfl
  have hsteps : (stages.map fun st b => eval action (st b)) = stages.map paletteStep := by
    apply List.map_congr_left
    intro st _
    funext b
    exact Equiv.ext (act (st b))
  obtain ⟨words, mem, count⟩ := continuationCount_eq_words action stages firstPaletteTerminal
    (firstPaletteState input)
  refine ⟨words, fun word => ?_, ?_⟩
  · rw [mem, act, firstPaletteState_eval]
  · rw [count, hsteps, paletteSparseBackward_sound]

end Rubik.Cube.Slotnet61.Lookahead
