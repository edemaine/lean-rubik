module

public import Rubik.TwoFace
public import Rubik.WireEmbedding
public import Rubik.Permnet61Color
public meta import Rubik.TwoFace
public meta import Rubik.Permnet61Color
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! The six-face sorting network in Figure 4.7, with capacity four at each face. -/

@[expose] public section

namespace Rubik.Network

/-- The comparator order used by sortnet96. -/
def faceComparators : List (Fin 6 × Fin 6) :=
  [(0, 3), (1, 4), (2, 5), (0, 2), (1, 2), (0, 1),
   (3, 5), (4, 5), (3, 4), (2, 3), (1, 2), (3, 4)]

/-- Compare each face, in order, with all faces that follow it (§4.6). -/
def allFaceComparators : List (Fin 6 × Fin 6) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4),
   (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

/-- Route as many of the stickers below a threshold as possible to the lower face. -/
def compareCounts (x : Fin 6 → Fin 5) (p : Fin 6 × Fin 6) : Fin 6 → Fin 5 :=
  let total := (x p.1).val + (x p.2).val
  fun f =>
    if f = p.1 then ⟨min 4 total, by omega⟩
    else if f = p.2 then ⟨total - 4, by have := (x p.1).isLt; have := (x p.2).isLt; omega⟩
    else x f

private def runCounts :
    List (Fin 6 × Fin 6) → (Fin 6 → Fin 5) → Fin 6 → Fin 5
  | [], x => x
  | p :: ps, x =>
    let next := Array.ofFn (compareCounts x p)
    runCounts ps (fun f => next[f.val]?.getD 0)

private theorem runCounts_eq (ps : List (Fin 6 × Fin 6)) (x : Fin 6 → Fin 5) :
    runCounts ps x = ps.foldl compareCounts x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [runCounts, List.foldl_cons, ih]
    congr 1
    funext f
    simp [f.isLt]

private def countsSort (ps : List (Fin 6 × Fin 6)) (x : Fin 6 → Fin 5) : Bool :=
  let y := runCounts ps x
  let total := ((List.finRange 6).map fun f => (x f).val).sum
  (List.finRange 6).all fun f => (y f).val == min 4 (total - 4 * f.val)

private def readCount (x : Nat) (slot : Fin 6) : Nat := (x >>> (3 * slot.val)) % 8

private def writeCount (x : Nat) (slot : Fin 6) (value : Nat) : Nat :=
  x ^^^ ((readCount x slot ^^^ value) <<< (3 * slot.val))

private theorem readCount_testBit (x : Nat) (i : Fin 6) (k : Nat) :
    (readCount x i).testBit k = (decide (k < 3) && x.testBit (3 * i.val + k)) := by
  change (((x >>> (3 * i.val)) % 2 ^ 3).testBit k) = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

private theorem smallCount_high_bit (v k : Nat) (hv : v < 8) (hk : ¬ k < 3) :
    v.testBit k = false := by
  rw [← Nat.mod_eq_of_lt hv, show (8 : Nat) = 2 ^ 3 by decide,
    Nat.testBit_mod_two_pow]
  simp [hk]

private theorem readCount_write (x : Nat) (i j : Fin 6) (v : Nat) (hv : v < 8) :
    readCount (writeCount x i v) j = if j = i then v else readCount x j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 3
  · by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl]
      simp only [readCount_testBit, decide_eq_true hk, Bool.true_and, writeCount,
        Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.le_add_right, decide_true,
        Nat.add_sub_cancel_left]
      cases x.testBit (3 * i.val + k) <;> cases v.testBit k <;> rfl
    · rw [ite_eq_right hji]
      simp only [readCount_testBit, decide_eq_true hk, Bool.true_and, writeCount, Nat.testBit_xor,
        Nat.testBit_shiftLeft]
      have hval : i.val ≠ j.val := fun he => hji (Fin.ext he.symm)
      by_cases h : 3 * i.val ≤ 3 * j.val + k
      · have hdiff : ¬ 3 * j.val + k - 3 * i.val < 3 := by omega
        simp only [h, decide_true, Bool.true_and, hdiff,
          decide_false, Bool.false_and, smallCount_high_bit v _ hv hdiff, Bool.xor_false]
      · simp [h]
  · by_cases hji : j = i
    · simp [hji, readCount_testBit, hk, smallCount_high_bit v k hv hk]
    · simp [hji, readCount_testBit, hk]

private def packCounts (x : Fin 6 → Fin 5) : Nat :=
  (x 0).val + 8 * (x 1).val + 64 * (x 2).val + 512 * (x 3).val +
    4096 * (x 4).val + 32768 * (x 5).val

private theorem readCount_pack (x : Fin 6 → Fin 5) (i : Fin 6) :
    readCount (packCounts x) i = (x i).val := by
  have h0 := (x 0).isLt
  have h1 := (x 1).isLt
  have h2 := (x 2).isLt
  have h3 := (x 3).isLt
  have h4 := (x 4).isLt
  have h5 := (x 5).isLt
  fin_cases i <;> norm_num [readCount, packCounts, Nat.shiftRight_eq_div_pow] <;> omega

private def comparePackedCounts (x : Nat) (p : Fin 6 × Fin 6) : Nat :=
  let total := readCount x p.1 + readCount x p.2
  writeCount (writeCount x p.2 (total - 4)) p.1 (min 4 total)

private theorem comparePackedCounts_value (x : Nat) (y : Fin 6 → Fin 5)
    (h : ∀ f, readCount x f = (y f).val) (p : Fin 6 × Fin 6) (f : Fin 6) :
    readCount (comparePackedCounts x p) f = (compareCounts y p f).val := by
  have hp : (y p.1).val + (y p.2).val - 4 < 8 := by
    have hl := (y p.1).isLt
    have hr := (y p.2).isLt
    omega
  have hmin : min 4 ((y p.1).val + (y p.2).val) < 8 :=
    (min_le_left _ _).trans_lt (by decide)
  simp only [comparePackedCounts, h p.1, h p.2, readCount_write _ _ _ _ hmin,
    readCount_write _ _ _ _ hp, compareCounts, h f]
  split_ifs <;> rfl

private theorem foldPackedCounts_value (ps : List (Fin 6 × Fin 6)) (x : Nat)
    (y : Fin 6 → Fin 5) (h : ∀ f, readCount x f = (y f).val) (f : Fin 6) :
    readCount (ps.foldl comparePackedCounts x) f = (ps.foldl compareCounts y f).val := by
  induction ps generalizing x y with
  | nil => exact h f
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (comparePackedCounts_value x y h p)

private def countsForCode (i : Nat) (f : Fin 6) : Fin 5 := Fin.ofNat 5 (i / 5 ^ f.val)

private def saturatedCounts (x : Fin 6 → Fin 5) (f : Fin 6) : Fin 5 :=
  let total := ((List.finRange 6).map fun i => (x i).val).sum
  ⟨min 4 (total - 4 * f.val), lt_of_le_of_lt (min_le_left _ _) (by decide)⟩

private def fastCountsSort (ps : List (Fin 6 × Fin 6)) (x : Fin 6 → Fin 5) : Bool :=
  ps.foldl comparePackedCounts (packCounts x) == packCounts (saturatedCounts x)

private theorem fastCountsSort_sound (ps : List (Fin 6 × Fin 6)) (x : Fin 6 → Fin 5)
    (h : fastCountsSort ps x = true) : countsSort ps x = true := by
  have he : ps.foldl comparePackedCounts (packCounts x) = packCounts (saturatedCounts x) :=
    beq_iff_eq.mp h
  unfold countsSort
  apply List.all_eq_true.mpr
  intro f _
  have hn := foldPackedCounts_value ps (packCounts x) x (readCount_pack x) f
  rw [he, readCount_pack] at hn
  rw [runCounts_eq, ← hn]
  simp [saturatedCounts]

private def countsBlockCheck (ps : List (Fin 6 × Fin 6)) (block : Fin 125) : Bool :=
  (List.finRange 125).all fun low => fastCountsSort ps (countsForCode (125 * block.val + low.val))

private theorem countsSort_of_blocks (ps : List (Fin 6 × Fin 6))
    (h : ∀ block : Fin 125, countsBlockCheck ps block = true) :
    (List.finRange (5 ^ 6)).all (fun i =>
      countsSort ps (fun f => ⟨i.val / 5 ^ f.val % 5, Nat.mod_lt _ (by decide)⟩)) = true := by
  apply List.all_eq_true.mpr
  intro i _
  have hi : i.val < 15625 := i.isLt
  let block : Fin 125 := ⟨i.val / 125, by omega⟩
  let low : Fin 125 := ⟨i.val % 125, Nat.mod_lt _ (by decide)⟩
  have he := List.all_eq_true.mp (h block) low (List.mem_finRange low)
  change fastCountsSort ps (countsForCode (125 * (i.val / 125) + i.val % 125)) = true at he
  rw [Nat.div_add_mod] at he
  exact fastCountsSort_sound ps _ he



private def facePairPrefix : List (Fin 6 × Fin 6) := [(0, 3), (1, 4), (2, 5)]
private def facePairTail : List (Fin 6 × Fin 6) :=
  [(0, 2), (1, 2), (0, 1), (3, 5), (4, 5), (3, 4), (2, 3), (1, 2), (3, 4)]

private def pairTotals (x : Fin 6 → Fin 5) (i : Fin 3) : Fin 9 :=
  ⟨(x (i.castAdd 3)).val + (x (i.natAdd 3)).val, by
    have h₁ := (x (i.castAdd 3)).isLt
    have h₂ := (x (i.natAdd 3)).isLt
    omega⟩

private def splitNormalized (totals : Fin 3 → Fin 9) (f : Fin 6) : Fin 5 :=
  let s := totals (Fin.ofNat 3 f.val)
  if f.val < 3 then ⟨min 4 s.val, (min_le_left _ _).trans_lt (by decide)⟩
  else ⟨s.val - 4, by have := s.isLt; omega⟩

private theorem facePairPrefix_eq (x : Fin 6 → Fin 5) :
    facePairPrefix.foldl compareCounts x = splitNormalized (pairTotals x) := by
  funext f
  apply Fin.ext
  fin_cases f <;> norm_num [facePairPrefix, compareCounts, splitNormalized, pairTotals, Fin.ofNat]

private theorem pairTotals_splitNormalized (s : Fin 3 → Fin 9) :
    pairTotals (splitNormalized s) = s := by
  funext i
  apply Fin.ext
  have h0 := (s 0).isLt
  have h1 := (s 1).isLt
  have h2 := (s 2).isLt
  fin_cases i <;> norm_num [pairTotals, splitNormalized, Fin.ofNat] <;> omega

private theorem sum_splitNormalized (x : Fin 6 → Fin 5) :
    ((List.finRange 6).map (fun f => (splitNormalized (pairTotals x) f).val)).sum =
      ((List.finRange 6).map (fun f => (x f).val)).sum := by
  change
    (splitNormalized (pairTotals x) 0).val + ((splitNormalized (pairTotals x) 1).val +
      ((splitNormalized (pairTotals x) 2).val + ((splitNormalized (pairTotals x) 3).val +
      ((splitNormalized (pairTotals x) 4).val + ((splitNormalized (pairTotals x) 5).val + 0))))) =
    (x 0).val + ((x 1).val + ((x 2).val + ((x 3).val + ((x 4).val + ((x 5).val + 0)))))
  norm_num [splitNormalized, pairTotals, Fin.ofNat]
  omega

private theorem countsSort_pairNormalize (x : Fin 6 → Fin 5) :
    countsSort faceComparators (splitNormalized (pairTotals x)) = countsSort faceComparators x := by
  have he : runCounts faceComparators (splitNormalized (pairTotals x)) =
      runCounts faceComparators x := by
    simp only [runCounts_eq]
    change (facePairPrefix ++ facePairTail).foldl compareCounts _ =
      (facePairPrefix ++ facePairTail).foldl compareCounts _
    rw [List.foldl_append, List.foldl_append, facePairPrefix_eq, facePairPrefix_eq,
      pairTotals_splitNormalized]
  simp only [countsSort, he, sum_splitNormalized]

private def totalsFromCode (code : Nat) (f : Fin 3) : Fin 9 := Fin.ofNat 9 (code / 9 ^ f.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem facePairTotals_check :
    (List.finRange 729).all (fun i =>
      fastCountsSort faceComparators (splitNormalized (totalsFromCode i.val))) = true := by
  decide +kernel

private theorem faceComparatorCounts (x : Fin 6 → Fin 5) : countsSort faceComparators x = true := by
  let s := pairTotals x
  let code := (s 0).val + 9 * (s 1).val + 81 * (s 2).val
  have h₀ := (s 0).isLt
  have h₁ := (s 1).isLt
  have h₂ := (s 2).isLt
  let i : Fin 729 := ⟨code, by dsimp [code]; omega⟩
  have he : totalsFromCode i.val = s := by
    funext f
    apply Fin.ext
    fin_cases f <;> norm_num [totalsFromCode, i, code, Fin.ofNat] <;> omega
  have h := List.all_eq_true.mp facePairTotals_check i (List.mem_finRange i)
  rw [← countsSort_pairNormalize x, ← show s = pairTotals x by rfl, ← he]
  exact fastCountsSort_sound _ _ h

private theorem countsSort_check :
    (List.finRange (5 ^ 6)).all (fun i =>
      countsSort faceComparators (fun f => ⟨i.val / 5 ^ f.val % 5, Nat.mod_lt _ (by decide)⟩)) = true :=
  List.all_eq_true.mpr fun _ _ => faceComparatorCounts _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem allCountsSort_blocks (i : Fin 125) : countsBlockCheck allFaceComparators i = true := by
  fin_cases i <;> decide +kernel

private theorem allCountsSort_check :
    (List.finRange (5 ^ 6)).all (fun i =>
      countsSort allFaceComparators (fun f => ⟨i.val / 5 ^ f.val % 5, Nat.mod_lt _ (by decide)⟩)) = true :=
  countsSort_of_blocks allFaceComparators allCountsSort_blocks

private theorem comparators_saturate (ps : List (Fin 6 × Fin 6))
    (ht : (List.finRange (5 ^ 6)).all (fun i =>
      countsSort ps (fun f => ⟨i.val / 5 ^ f.val % 5, Nat.mod_lt _ (by decide)⟩)) = true)
    (x : Fin 6 → Fin 5) (f : Fin 6) :
    (ps.foldl compareCounts x f).val =
      min 4 (((List.finRange 6).map fun i => (x i).val).sum - 4 * f.val) := by
  let n := (x 0).val + 5 * (x 1).val + 25 * (x 2).val + 125 * (x 3).val +
    625 * (x 4).val + 3125 * (x 5).val
  have h0 := (x 0).isLt
  have h1 := (x 1).isLt
  have h2 := (x 2).isLt
  have h3 := (x 3).isLt
  have h4 := (x 4).isLt
  have h5 := (x 5).isLt
  let i : Fin (5 ^ 6) := ⟨n, by dsimp [n]; omega⟩
  have he : (fun f : Fin 6 => (⟨i.val / 5 ^ f.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5)) = x := by
    funext j
    apply Fin.ext
    fin_cases j <;> dsimp [i, n] <;> omega
  have h := List.all_eq_true.mp ht i (List.mem_finRange i)
  change countsSort ps _ = true at h
  rw [he] at h
  have hc := beq_iff_eq.mp (List.all_eq_true.mp h f (List.mem_finRange f))
  rw [runCounts_eq] at hc
  exact hc

theorem faceComparators_saturate (x : Fin 6 → Fin 5) (f : Fin 6) :
    (faceComparators.foldl compareCounts x f).val =
      min 4 (((List.finRange 6).map fun i => (x i).val).sum - 4 * f.val) :=
  comparators_saturate _ countsSort_check x f

private theorem eval_colorNetwork_comp {n : ℕ} {A B : Type*} (f : A → B)
    (stages : List (List (Fin n × Fin n))) (q : Fin n → A) :
    eval id (colorNetwork stages) (f ∘ q) = f ∘ eval id (colorNetwork stages) q := by
  induction stages generalizing q with
  | nil => rfl
  | cons s ss ih =>
    simp only [colorNetwork, List.map_cons, eval_cons, Equiv.Perm.mul_apply, id_eq]
    change eval id (colorNetwork ss) (eval colorSwap s (f ∘ q)) =
      f ∘ eval id (colorNetwork ss) (eval colorSwap s q)
    rw [colorSwap_word s (f ∘ q), Function.comp_assoc, ih, ← colorSwap_word s q]

theorem CanSolve.map_colors {n : ℕ} {A B : Type*} (f : A → B)
    {stages : List (List (Fin n × Fin n))} {q r : Fin n → A}
    (h : CanSolve (colorNetwork stages) r q) :
    CanSolve (colorNetwork stages) (f ∘ r) (f ∘ q) := by
  obtain ⟨steps, hs, he⟩ := h
  obtain ⟨selected, hsel, rfl⟩ := List.sublist_map_iff.mp hs
  exact ⟨colorNetwork selected, hsel.map _, (eval_colorNetwork_comp f selected q).trans (congrArg _ he)⟩

/-- Compare two faces by sending the four smallest labels to the first face.
Ties are decided by sorting the wire indices along with their colors. -/
theorem twoFace_compare (q : Fin 8 → Color) :
    ∃ r : Fin 8 → Color, CanSolve (colorNetwork twoFaceSwaps) r q ∧
      ∀ a b : Fin 4, r (a.castAdd 4) ≤ r (b.natAdd 4) := by
  let s := Tuple.sort q
  let flag (i : Fin 8) := decide ((s.symm i).val < 4)
  have hpack : pack (fun i : Fin 8 => decide (i.val < 4)) = 15 := by decide
  have hx : (pack flag).cpop.toNat = 4 := by
    have h : Reorders (fun i : Fin 8 => decide (i.val < 4)) flag := ⟨s.symm, rfl⟩
    have he := h.cpop_pack id
    change (pack flag).cpop.toNat = (pack (fun i : Fin 8 => decide (i.val < 4))).cpop.toNat at he
    rw [he, hpack]
    decide
  obtain ⟨steps, hsub, _, hroute⟩ := twoFace_six (pack flag) hx
  obtain ⟨labels, hsolve, hlabels⟩ :=
    lift_binary_routing flag twoFaceSwaps (id : Fin 8 → Fin 8) 15 ⟨steps, hsub, hroute⟩
  refine ⟨q ∘ labels, hsolve.map_colors q, fun a b => ?_⟩
  have ha : (s.symm (labels (a.castAdd 4))).val < 4 := by
    have he : (15 : BitVec 8).getLsbD (a.castAdd 4).val = true := by fin_cases a <;> decide
    exact of_decide_eq_true ((hlabels _).trans he)
  have hb : ¬ (s.symm (labels (b.natAdd 4))).val < 4 := by
    have he : (15 : BitVec 8).getLsbD (b.natAdd 4).val = false := by fin_cases b <;> decide
    exact of_decide_eq_false ((hlabels _).trans he)
  have hm := Tuple.monotone_sort q (show s.symm (labels (a.castAdd 4)) ≤
      s.symm (labels (b.natAdd 4)) from Fin.le_def.mpr (by omega))
  simpa [s, Function.comp_def] using hm


/-- Number of entries strictly below a color threshold. -/
def belowCount {n : ℕ} (q : Fin n → Color) (k : ℕ) : ℕ :=
  ∑ i, if (q i).val < k then 1 else 0

theorem belowCount_le {n : ℕ} (q : Fin n → Color) (k : ℕ) :
    belowCount q k ≤ n := by
  unfold belowCount
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum (fun _ _ => by split <;> omega)
    _ = n := by simp

private theorem belowCount_reorders {n : ℕ} {q r : Fin n → Color}
    (h : Reorders q r) (k : ℕ) : belowCount r k = belowCount q k := by
  obtain ⟨p, rfl⟩ := h
  exact Equiv.sum_comp p (fun i => if (q i).val < k then (1 : ℕ) else 0)

private theorem belowCount_split (q : Fin 8 → Color) (k : ℕ) :
    belowCount q k = belowCount (q ∘ (Fin.castAdd 4 : Fin 4 → Fin 8)) k + belowCount (q ∘ (Fin.natAdd 4 : Fin 4 → Fin 8)) k := by
  unfold belowCount
  exact Fin.sum_univ_add (a := 4) (b := 4) _

private theorem belowCount_compare (q r : Fin 8 → Color)
    (h : Reorders q r) (hsep : ∀ a b : Fin 4, r (a.castAdd 4) ≤ r (b.natAdd 4)) (k : ℕ) :
    belowCount (r ∘ (Fin.castAdd 4 : Fin 4 → Fin 8)) k = min 4 (belowCount q k) ∧
    belowCount (r ∘ (Fin.natAdd 4 : Fin 4 → Fin 8)) k = belowCount q k - 4 := by
  have ht := (belowCount_split r k).symm.trans (belowCount_reorders h k)
  have hl := belowCount_le (r ∘ (Fin.castAdd 4 : Fin 4 → Fin 8)) k
  by_cases hall : ∀ i : Fin 4, (r (i.castAdd 4)).val < k
  · have hh : belowCount (r ∘ (Fin.castAdd 4 : Fin 4 → Fin 8)) k = 4 := by simp [belowCount, hall]
    constructor <;> omega
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hh : belowCount (r ∘ (Fin.natAdd 4 : Fin 4 → Fin 8)) k = 0 := by
      unfold belowCount
      apply Finset.sum_eq_zero
      intro j _
      exact ite_eq_right fun hj => by
        change (r (j.natAdd 4)).val < k at hj
        have hle : (r (i.castAdd 4)).val ≤ (r (j.natAdd 4)).val := hsep i j
        omega
    constructor <;> omega

def faceWire (f : Fin 6) (i : Fin 4) : Fin 24 := finProdFinEquiv (f, i)

def faceOrder (a b : Fin 6) : Equiv.Perm (Fin 6) :=
  let p := Equiv.swap 0 a
  (Equiv.swap 1 (p b)).trans p

private theorem faceOrder_zero {a b : Fin 6} (h : a ≠ b) : faceOrder a b 0 = a := by
  let p := Equiv.swap (0 : Fin 6) a
  have hb : p b ≠ 0 := by
    intro he
    apply h
    have : p b = p a := he.trans (Equiv.swap_apply_right 0 a).symm
    exact (p.injective this).symm
  change p (Equiv.swap 1 (p b) 0) = a
  rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 6) ≠ 1) (Ne.symm hb)]
  exact Equiv.swap_apply_left 0 a

private theorem faceOrder_one (a b : Fin 6) : faceOrder a b 1 = b := by
  change Equiv.swap 0 a (Equiv.swap 1 (Equiv.swap 0 a b) 1) = b
  simp

def faceWireOrder (a b : Fin 6) : Equiv.Perm (Fin 24) :=
  finProdFinEquiv.symm.trans (((faceOrder a b).prodCongr (Equiv.refl (Fin 4))).trans finProdFinEquiv)

theorem faceWireOrder_apply (a b f : Fin 6) (i : Fin 4) :
    faceWireOrder a b (faceWire f i) = faceWire (faceOrder a b f) i := by
  change finProdFinEquiv (((faceOrder a b).prodCongr (Equiv.refl (Fin 4))) (finProdFinEquiv.symm
    (finProdFinEquiv (f, i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem faceWire_zero (i : Fin 4) : faceWire 0 i = (i.castAdd 4).castAdd 16 := by
  apply Fin.ext
  change i.val + 4 * 0 = i.val
  omega

private theorem faceWire_one (i : Fin 4) : faceWire 1 i = (i.natAdd 4).castAdd 16 := by
  apply Fin.ext
  change i.val + 4 * 1 = 4 + i.val
  omega

/-- The eight physical stages on the ordered pair of faces. -/
def comparisonSwaps (p : Fin 6 × Fin 6) : List (List (Fin 24 × Fin 24)) :=
  twoFaceSwaps.map (liftSwaps (faceWireOrder p.1 p.2 ∘ Fin.castAdd 16))

def sortnet96Swaps : List (List (Fin 24 × Fin 24)) :=
  faceComparators.flatMap comparisonSwaps

theorem sortnet96_length : sortnet96Swaps.length = 96 := by decide

def faceCounts (q : Fin 24 → Color) (k : ℕ) (f : Fin 6) : Fin 5 :=
  ⟨belowCount (q ∘ faceWire f) k, Nat.lt_succ_of_le (belowCount_le _ _)⟩

private theorem compareFace (q : Fin 24 → Color) (p : Fin 6 × Fin 6) (hp : p.1 ≠ p.2) :
    ∃ r : Fin 24 → Color, CanSolve (colorNetwork (comparisonSwaps p)) r q ∧
      ∀ k, faceCounts r k = compareCounts (faceCounts q k) p := by
  let e := faceWireOrder p.1 p.2
  let u := q ∘ e ∘ Fin.castAdd 16
  let v : Fin 16 → Color := q ∘ e ∘ Fin.natAdd 8
  obtain ⟨t, ht, hsep⟩ := twoFace_compare u
  let r : Fin 24 → Color := (Fin.addCases (motive := fun _ => Color) t v) ∘ e.symm
  have hr := ht.onLeft v
  rw [← colorNetwork_onLeft] at hr
  have hs := hr.relabelWires e
  have hmap : (twoFaceSwaps.map (liftSwaps (Fin.castAdd 16))).map (liftSwaps e) =
      comparisonSwaps p := by simp [comparisonSwaps, liftSwaps, List.map_map, Function.comp_def, e]
  have hinput : (Fin.addCases (motive := fun _ => Color) u v) ∘ e.symm = q := by
    funext i
    change Fin.addCases (motive := fun _ => Color) ((q ∘ e) ∘ (Fin.castAdd 16 : Fin 8 → Fin 24))
      ((q ∘ e) ∘ (Fin.natAdd 8 : Fin 16 → Fin 24)) (e.symm i) = _
    exact (Fin.addCases_castAdd_natAdd (m := 8) (n := 16) (q ∘ e) (e.symm i)).trans
      (congrArg q (e.apply_symm_apply i))
  refine ⟨r, by rw [hmap, hinput] at hs; exact hs, ?_⟩
  intro k
  have ha (i : Fin 4) : e (faceWire 0 i) = faceWire p.1 i := by
    dsimp only [e]
    rw [faceWireOrder_apply, faceOrder_zero hp]
  have hb (i : Fin 4) : e (faceWire 1 i) = faceWire p.2 i := by
    dsimp only [e]
    rw [faceWireOrder_apply, faceOrder_one]
  have hou : u ∘ (Fin.castAdd 4 : Fin 4 → Fin 8) = q ∘ faceWire p.1 := by
    funext i
    change q (e ((i.castAdd 4).castAdd 16)) = _
    rw [← faceWire_zero, ha]
    rfl
  have hov : u ∘ (Fin.natAdd 4 : Fin 4 → Fin 8) = q ∘ faceWire p.2 := by
    funext i
    change q (e ((i.natAdd 4).castAdd 16)) = _
    rw [← faceWire_one, hb]
    rfl
  have hru : r ∘ faceWire p.1 = t ∘ (Fin.castAdd 4 : Fin 4 → Fin 8) := by
    funext i
    change Fin.addCases (motive := fun _ => Color) t v (e.symm (faceWire p.1 i)) = _
    rw [← ha, Equiv.symm_apply_apply, faceWire_zero, Fin.addCases_left]
    rfl
  have hrv : r ∘ faceWire p.2 = t ∘ (Fin.natAdd 4 : Fin 4 → Fin 8) := by
    funext i
    change Fin.addCases (motive := fun _ => Color) t v (e.symm (faceWire p.2 i)) = _
    rw [← hb, Equiv.symm_apply_apply, faceWire_one, Fin.addCases_left]
    rfl
  have hc := belowCount_compare u t (color_routing_reorders _ ht) hsep k
  rw [belowCount_split u k, hou, hov] at hc
  funext f
  apply Fin.ext
  by_cases hfa : f = p.1
  · subst f
    simpa [faceCounts, compareCounts, hru] using hc.1
  by_cases hfb : f = p.2
  · subst f
    simpa [faceCounts, compareCounts, hfa, hrv] using hc.2
  have heq : r ∘ faceWire f = q ∘ faceWire f := by
    funext i
    let g := (faceOrder p.1 p.2).symm f
    have hg : faceOrder p.1 p.2 g = f := Equiv.apply_symm_apply _ _
    have hg0 : g ≠ 0 := fun he => hfa (by rw [← hg, he, faceOrder_zero hp])
    have hg1 : g ≠ 1 := fun he => hfb (by rw [← hg, he, faceOrder_one])
    have he : e (faceWire g i) = faceWire f i := by
      dsimp only [e]
      rw [faceWireOrder_apply, hg]
    have he8 : 8 ≤ (faceWire g i).val := by
      have hg0' : g.val ≠ 0 := fun h => hg0 (Fin.ext h)
      have hg1' : g.val ≠ 1 := fun h => hg1 (Fin.ext h)
      change 8 ≤ i.val + 4 * g.val
      omega
    let j : Fin 16 := ⟨(faceWire g i).val - 8, by have := (faceWire g i).isLt; omega⟩
    have hj : j.natAdd 8 = faceWire g i := by
      apply Fin.ext
      change 8 + ((faceWire g i).val - 8) = _
      omega
    change Fin.addCases (motive := fun _ => Color) t v (e.symm (faceWire f i)) = q (faceWire f i)
    rw [← he, Equiv.symm_apply_apply, ← hj, Fin.addCases_right]
    rfl
  simp [faceCounts, compareCounts, hfa, hfb, heq]


private theorem routeComparators (ps : List (Fin 6 × Fin 6))
    (hp : ∀ p ∈ ps, p.1 ≠ p.2) (q : Fin 24 → Color) :
    ∃ r : Fin 24 → Color, CanSolve (colorNetwork (ps.flatMap comparisonSwaps)) r q ∧
      ∀ k, faceCounts r k = ps.foldl compareCounts (faceCounts q k) := by
  induction ps generalizing q with
  | nil => exact ⟨q, ⟨[], .slnil, rfl⟩, fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨r, hr, hcr⟩ := compareFace q p (hp p (by simp))
    obtain ⟨t, ht, hct⟩ := ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) r
    refine ⟨t, ?_, fun k => by rw [List.foldl_cons, hct, hcr]⟩
    simpa only [List.flatMap_cons, colorNetwork, List.map_append] using hr.append ht

private theorem belowCount_faces (q : Fin 24 → Color) (k : ℕ) :
    ((List.finRange 6).map fun f => (faceCounts q k f).val).sum = belowCount q k := by
  have hs {n : ℕ} (f : Fin n → ℕ) : ((List.finRange n).map f).sum = ∑ i, f i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.finRange_succ, Fin.sum_univ_succ, ih]
  rw [hs]
  unfold belowCount faceCounts
  change ∑ f : Fin 6, ∑ i : Fin 4, (if (q (faceWire f i)).val < k then 1 else 0) = _
  calc
    _ = ∑ p : Fin 6 × Fin 4, (if (q (finProdFinEquiv p)).val < k then 1 else 0) :=
      (Fintype.sum_prod_type _).symm
    _ = _ := Equiv.sum_comp (finProdFinEquiv (m := 6) (n := 4))
      (fun i => if (q i).val < k then (1 : ℕ) else 0)

private theorem belowCount_orbitTarget (k : Fin 7) : belowCount orbitTarget k.val = 4 * k.val := by
  fin_cases k <;> decide +kernel

private theorem belowCount_forces_color (v : Fin 4 → Color) (f : Fin 6)
    (hlo : belowCount v f.val = 0) (hhi : belowCount v (f.val + 1) = 4) (i : Fin 4) :
    v i = f := by
  apply Fin.ext
  have h₁ : ¬ (v i).val < f.val := by
    intro hi
    have h : (if (v i).val < f.val then 1 else (0 : ℕ)) ≤ belowCount v f.val := by
      unfold belowCount
      exact Finset.single_le_sum (f := fun j => if (v j).val < f.val then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp [hi, hlo] at h
  have h₂ : (v i).val < f.val + 1 := by
    by_contra! hi
    have h : belowCount v (f.val + 1) < ∑ _ : Fin 4, (1 : ℕ) := by
      unfold belowCount
      apply Finset.sum_lt_sum
      · intro j _
        split <;> omega
      · exact ⟨i, Finset.mem_univ i, by simp [not_lt_of_ge hi]⟩
    simp [hhi] at h
  omega

private theorem comparators_sort (ps : List (Fin 6 × Fin 6))
    (hd : ps.all (fun p => decide (p.1 ≠ p.2)) = true)
    (hs : ∀ (x : Fin 6 → Fin 5) (f : Fin 6), (ps.foldl compareCounts x f).val =
      min 4 (((List.finRange 6).map fun i => (x i).val).sum - 4 * f.val))
    (q : Fin 24 → Color) (hq : Reorders orbitTarget q) :
    CanSolve (colorNetwork (ps.flatMap comparisonSwaps)) orbitTarget q := by
  obtain ⟨r, hr, hcounts⟩ :=
    routeComparators ps (fun p hp => of_decide_eq_true (List.all_eq_true.mp hd p hp)) q
  have hc (k : Fin 7) (f : Fin 6) : (faceCounts r k.val f).val = min 4 (4 * k.val - 4 * f.val) := by
    rw [hcounts, hs, belowCount_faces, belowCount_reorders hq, belowCount_orbitTarget]
  have he (f : Fin 6) (i : Fin 4) : r (faceWire f i) = f := by
    have h₀ := hc (⟨f.val, by have := f.isLt; omega⟩ : Fin 7) f
    have h₁ := hc (⟨f.val + 1, by have := f.isLt; omega⟩ : Fin 7) f
    exact belowCount_forces_color (r ∘ faceWire f) f (by simpa [faceCounts] using h₀)
      (by simpa [faceCounts, Nat.mul_add] using h₁) i
  have htarget (f : Fin 6) (i : Fin 4) : orbitTarget (faceWire f i) = f := by
    fin_cases f <;> fin_cases i <;> rfl
  have hgoal : r = orbitTarget := by
    funext w
    obtain ⟨⟨f, i⟩, rfl⟩ := (finProdFinEquiv (m := 6) (n := 4)).surjective w
    exact (he f i).trans (htarget f i).symm
  exact hgoal ▸ hr

theorem sortnet96_sorts (q : Fin 24 → Color) (hq : Reorders orbitTarget q) :
    CanSolve (colorNetwork sortnet96Swaps) orbitTarget q :=
  comparators_sort faceComparators (by decide) faceComparators_saturate q hq

theorem allFaceComparators_sorts (q : Fin 24 → Color) (hq : Reorders orbitTarget q) :
    CanSolve (colorNetwork (allFaceComparators.flatMap comparisonSwaps)) orbitTarget q :=
  comparators_sort allFaceComparators (by decide) (comparators_saturate _ allCountsSort_check) q hq

end Rubik.Network
