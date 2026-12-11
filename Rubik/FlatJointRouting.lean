module

public import Rubik.FlatFourChoiceActions
import all Rubik.FlatFourChoiceBudget
import Mathlib.Tactic

/-! Nine passes with two choices per row and a common strip partition. Joint
covering depends on how many successful routes agree on a subset of the passes. -/

@[expose] public section

namespace Rubik.Flat.JointRouting

open FourChoice (localFirst)

/-- A row conjugation for each of the two choices, and a fixed row turn
after the pass. All passes turn the low column. -/
structure Pass where
  lowChoice : Fin 4
  highChoice : Fin 4
  after : Fin 4

/-- The common strip parity determines which nine-pass schedule is used. -/
def schedule (parity : Bool) : List Pass :=
  if parity then
    [⟨1, 3, 3⟩, ⟨0, 2, 3⟩, ⟨2, 3, 0⟩, ⟨0, 2, 0⟩, ⟨0, 2, 0⟩,
     ⟨1, 3, 0⟩, ⟨1, 3, 0⟩, ⟨1, 3, 1⟩, ⟨1, 2, 2⟩]
  else
    [⟨2, 3, 1⟩, ⟨0, 2, 3⟩, ⟨0, 2, 0⟩, ⟨0, 1, 0⟩, ⟨2, 3, 1⟩,
     ⟨0, 1, 0⟩, ⟨2, 3, 0⟩, ⟨0, 2, 2⟩, ⟨0, 3, 3⟩]

def Pass.apply (p : Pass) (parity chooseHigh : Bool) (q : Orbit) : Orbit :=
  let q := localFirst parity (if chooseHigh then p.highChoice else p.lowChoice) q
  let q := if p.after.val.testBit 0 then row false q else q
  if p.after.val.testBit 1 then row true q else q

def run (parity : Bool) (code : Fin 512) (q : Orbit) : Orbit :=
  ((schedule parity).zipIdx).foldl (fun q (p, i) => p.apply parity (code.val.testBit i) q) q

def successful (parity : Bool) (q : Orbit) : List ℕ :=
  ((List.finRange 512).filter fun code => run parity code q == solved).map Fin.val

/-- Counts of pairs which agree on the chosen bits, in mask order. At each
bit either leave the list alone or split it and add the two counts. -/
def agreementCounts (bitCount : ℕ) (codes : List ℕ) : List ℕ :=
  match bitCount with
  | 0 => [codes.length ^ 2]
  | k + 1 =>
    let (one, zero) := codes.partition (fun x => x.testBit k)
    agreementCounts k codes ++
      List.zipWith (· + ·) (agreementCounts k zero) (agreementCounts k one)

def maskSize (mask : ℕ) : ℕ :=
  ((List.range 9).filter fun i => mask.testBit i).length

private def check (parity : Bool) (q : Orbit) : Bool :=
  let codes := successful parity q
  decide (85 ≤ codes.length) &&
    ((agreementCounts 9 codes).zipIdx).all fun (count, mask) =>
      if mask = 0 then count = codes.length ^ 2
      else if mask = 511 then count = codes.length
      else
        let k := maskSize mask
        count * 20000 ^ k ≤ 85 ^ 2 * 12209 ^ k

/-- Agreement on the selected bits below the indicated bit count. -/
def agrees (bitCount mask x y : ℕ) : Bool :=
  match bitCount with
  | 0 => true
  | k + 1 =>
    if mask < 2 ^ k then agrees k mask x y
    else (x.testBit k == y.testBit k) && agrees k (mask - 2 ^ k) x y

def pairCount (bitCount mask : ℕ) (xs ys : List ℕ) : ℕ :=
  (xs.map fun x => ys.countP (agrees bitCount mask x)).sum

private theorem pairCount_split (k mask : ℕ) (xs : List ℕ) (h : 2 ^ k ≤ mask) :
    pairCount (k + 1) mask xs xs =
      pairCount k (mask - 2 ^ k) (xs.filter fun x => !x.testBit k) (xs.filter fun x => !x.testBit k) +
      pairCount k (mask - 2 ^ k) (xs.filter fun x => x.testBit k) (xs.filter fun x => x.testBit k) := by
  let matchLow := agrees k (mask - 2 ^ k)
  have hx (x : ℕ) :
      xs.countP (agrees (k + 1) mask x) =
        if x.testBit k then (xs.filter fun y => y.testBit k).countP (matchLow x)
        else (xs.filter fun y => !y.testBit k).countP (matchLow x) := by
    cases hb : x.testBit k <;> simp [agrees, Nat.not_lt.mpr h, matchLow, hb, List.countP_filter]
    all_goals
      apply List.countP_congr
      intro y _
      cases y.testBit k <;> simp
  simp_rw [pairCount, hx]
  suffices ∀ (l : List ℕ),
      (l.map fun x =>
        if x.testBit k then (xs.filter fun y => y.testBit k).countP (matchLow x)
        else (xs.filter fun y => !y.testBit k).countP (matchLow x)).sum =
      ((l.filter fun x => !x.testBit k).map fun x =>
        (xs.filter fun y => !y.testBit k).countP (matchLow x)).sum +
      ((l.filter fun x => x.testBit k).map fun x =>
        (xs.filter fun y => y.testBit k).countP (matchLow x)).sum by exact this xs
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    cases hb : x.testBit k <;> simp [hb, ih] <;> omega

@[simp] theorem agreementCounts_length (k : ℕ) (xs : List ℕ) :
    (agreementCounts k xs).length = 2 ^ k := by
  induction k generalizing xs with
  | zero => simp [agreementCounts]
  | succ k ih =>
    simp [agreementCounts, ih, pow_succ, Nat.mul_two]

private theorem agreementCounts_correct (k mask : ℕ) (xs : List ℕ) (h : mask < 2 ^ k) :
    (agreementCounts k xs)[mask]'(by simpa using h) = pairCount k mask xs xs := by
  induction k generalizing xs mask with
  | zero =>
    have hm : mask = 0 := by simpa using h
    subst mask
    simp [agreementCounts, pairCount, agrees, pow_two]
  | succ k ih =>
    by_cases hm : mask < 2 ^ k
    · have hl : mask < (agreementCounts k xs).length := by simpa using hm
      simp [agreementCounts, List.getElem_append_left hl, ih _ _ hm, pairCount, agrees, hm]
    · have hl : (agreementCounts k xs).length ≤ mask := by simpa using le_of_not_gt hm
      have hd : mask - 2 ^ k < 2 ^ k := by rw [pow_succ, Nat.mul_two] at h; omega
      rw [pairCount_split k mask xs (le_of_not_gt hm)]
      simp only [agreementCounts, List.partition_eq_filter_filter,
        List.getElem_append_right hl, List.getElem_zipWith, agreementCounts_length]
      rw [ih _ _ hd, ih _ _ hd]
      rfl

attribute [local instance] Fintype.decidableForallFintype

section

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem check_even_0000 : check false (false, false, false, false) = true := by
  decide +kernel

private theorem check_even_0011 : check false (false, false, true, true) = true := by
  decide +kernel

private theorem check_even_0101 : check false (false, true, false, true) = true := by
  decide +kernel

private theorem check_even_1010 : check false (true, false, true, false) = true := by
  decide +kernel

private theorem check_even_1100 : check false (true, true, false, false) = true := by
  decide +kernel

private theorem check_even_1111 : check false (true, true, true, true) = true := by
  decide +kernel

private theorem check_odd_0000 : check true (false, false, false, false) = true := by
  decide +kernel

private theorem check_odd_0011 : check true (false, false, true, true) = true := by
  decide +kernel

private theorem check_odd_0101 : check true (false, true, false, true) = true := by
  decide +kernel

private theorem check_odd_1010 : check true (true, false, true, false) = true := by
  decide +kernel

private theorem check_odd_1100 : check true (true, true, false, false) = true := by
  decide +kernel

private theorem check_odd_1111 : check true (true, true, true, true) = true := by
  decide +kernel

end

private theorem valid_cases : ∀ q : Orbit, valid q = true →
    q = (false, false, false, false) ∨
    q = (false, false, true, true) ∨
    q = (false, true, false, true) ∨
    q = (true, false, true, false) ∨
    q = (true, true, false, false) ∨
    q = (true, true, true, true) := by decide +kernel

private theorem check_valid (p : Bool) (q : Orbit) (hq : valid q = true) : check p q = true := by
  rcases valid_cases q hq with rfl | rfl | rfl | rfl | rfl | rfl
  · cases p
    · exact check_even_0000
    · exact check_odd_0000
  · cases p
    · exact check_even_0011
    · exact check_odd_0011
  · cases p
    · exact check_even_0101
    · exact check_odd_0101
  · cases p
    · exact check_even_1010
    · exact check_odd_1010
  · cases p
    · exact check_even_1100
    · exact check_odd_1100
  · cases p
    · exact check_even_1111
    · exact check_odd_1111

set_option maxRecDepth 16384 in
/-- A successful pair with shared choices on a mask is sampled with probability
larger by a factor of two for each shared bit. The resulting second-moment
ratio grows by at most 1.2209 per shared bit, for every valid orbit. -/
theorem overlap_bound (parity : Bool) (q : Orbit) (hq : valid q = true)
    (mask : Fin 512) :
    let codes := successful parity q
    85 ≤ codes.length ∧
    pairCount 9 mask.val codes codes * 20000 ^ maskSize mask.val ≤
      codes.length ^ 2 * 12209 ^ maskSize mask.val := by
  have h := check_valid parity q hq
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_⟩
  let counts := agreementCounts 9 (successful parity q)
  have hm : mask.val < counts.length := by simp [counts]
  have hmem : (counts[mask.val], mask.val) ∈ counts.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hm)
  have hb := h.2 _ hmem
  have hl : 85 ≤ (successful parity q).length := h.1
  have hc : counts[mask.val] = pairCount 9 mask.val (successful parity q) (successful parity q) :=
    agreementCounts_correct 9 mask.val _ mask.isLt
  rw [← hc]
  rcases eq_or_ne mask.val 0 with hm | hm
  · simp [hm, maskSize] at hb ⊢
    exact hb.le
  rcases eq_or_ne mask.val 511 with hm' | hm'
  · simp [hm'] at hb ⊢
    rw [hb]
    have ha : maskSize 511 = 9 := by decide
    rw [ha]
    have hpow : 20000 ^ 9 ≤ 85 * 12209 ^ 9 := by decide +kernel
    calc
      _ ≤ (successful parity q).length * (85 * 12209 ^ 9) := Nat.mul_le_mul_left _ hpow
      _ ≤ (successful parity q).length * ((successful parity q).length * 12209 ^ 9) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)
      _ = _ := by rw [pow_two, Nat.mul_assoc]
  · simp [hm, hm'] at hb
    exact hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl 2))

open Finset
open Conjugated (parity)

def stepAt (p : Bool) (k : ℕ) : Pass :=
  ((schedule p)[k]?).getD ⟨0, 0, 0⟩

private theorem schedule_steps (p : Bool) :
    (schedule p).zipIdx = (List.range 9).map (fun k => (stepAt p k, k)) := by
  cases p <;> rfl

noncomputable def phaseWord {m : ℕ} (w k : ℕ) (codes : Fin m → Fin m → Fin 512) : Sparse.Word m :=
  let pass (i : Fin m) := stepAt (parity (i.val / w)) k
  let hit (i j : Fin m) :=
    if (codes i j).val.testBit k then (pass i).highChoice else (pass i).lowChoice
  let rows (b : ℕ) := univ.filter fun i => (pass i).after.val.testBit b
  FourChoice.phase hit w ++ rowWord false (rows 0) ++ rowWord true (rows 1)

theorem execute_phaseWord {m : ℕ} (w k : ℕ) (codes : Fin m → Fin m → Fin 512)
    (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (phaseWord w k codes) q i j =
      (stepAt (parity (i.val / w)) k).apply (parity (i.val / w)) ((codes i j).val.testBit k) (q i j) := by
  simp [phaseWord, Pass.apply, FourChoice.execute_phase]

noncomputable def routeWord {m : ℕ} (w : ℕ) (codes : Fin m → Fin m → Fin 512) : Sparse.Word m :=
  (List.range 9).flatMap fun k => phaseWord w k codes

/-- Every column follows the jointly selected route using actual board moves. -/
theorem execute_routeWord {m : ℕ} (w : ℕ) (codes : Fin m → Fin m → Fin 512)
    (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (routeWord w codes) q i j =
      run (parity (i.val / w)) (codes i j) (q i j) := by
  let p := parity (i.val / w)
  suffices ∀ (l : List ℕ) (q : Board (Fin m) (Fin m)),
      execute (l.flatMap fun k => phaseWord w k codes) q i j =
        l.foldl (fun q k => (stepAt p k).apply p ((codes i j).val.testBit k) q) (q i j) by
    simpa [routeWord, run, schedule_steps, List.foldl_map, p] using this (List.range 9) q
  intro l q
  induction l generalizing q with
  | nil => rfl
  | cons k l ih =>
    simp only [List.flatMap_cons, execute_append, ih, execute_phaseWord, List.foldl_cons, p]

open RectangleStage (stripRows stripRows_card_le)

def symbols {m : ℕ} (w k : ℕ) (codes : Fin m → Fin m → Fin 512) (i j : Fin m) : Fin 4 :=
  let pass := stepAt (parity (i.val / w)) k
  if (codes i j).val.testBit k then pass.highChoice else pass.lowChoice

/-- The number of distinct column patterns controls the row-turn overhead.
There is one column turn per column in each strip and pass. -/
theorem routeWord_length {m : ℕ} (w L : ℕ) (hw : 0 < w)
    (codes : Fin m → Fin m → Fin 512)
    (h : ∀ k < 9, ∀ t, ((univ : Finset (Fin m)).image
      (FourChoice.columnPattern (symbols w k codes) (stripRows m w t))).card ≤ L) :
    (routeWord w codes).length ≤ 9 * ((m / w + 2) * (m + 4 * w * L) + 2 * m) := by
  have phaseBound (k : ℕ) (hk : k < 9) :
      (phaseWord w k codes).length ≤ (m / w + 2) * (m + 4 * w * L) + 2 * m := by
    have hstrip (t : ℕ) : (FourChoice.presentPass (symbols w k codes) (stripRows m w t)).length ≤
        m + 4 * w * L := by
      apply (FourChoice.pass_length _ _).trans
      exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (stripRows_card_le m w t hw)) (h k hk t)) _
    have hpass :
        (FourChoice.phase (symbols w k codes) w).length ≤ (m / w + 2) * (m + 4 * w * L) := by
      rw [FourChoice.phase, FourChoice.passPrefix, List.length_flatMap]
      have hp := List.sum_le_length_nsmul ((List.range (Sparse.oddStripCount m w)).map fun t =>
          (FourChoice.presentPass (symbols w k codes) (stripRows m w t)).length)
        (m + 4 * w * L) (by
          intro a ha
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
          exact hstrip t)
      simp only [List.length_map, List.length_range, nsmul_eq_mul] at hp
      exact hp.trans (Nat.mul_le_mul_right _ (Sparse.oddStripCount_bounds m w).2)
    let rows (b : ℕ) : Finset (Fin m) :=
      univ.filter fun i => (stepAt (parity (i.val / w)) k).after.val.testBit b
    have hr (b : ℕ) : (rows b).card ≤ m := by
      simpa using card_le_univ (rows b)
    change (FourChoice.phase (symbols w k codes) w ++
      (rowWord (J := Fin m) false (rows 0)) ++ rowWord true (rows 1)).length ≤ _
    simp only [rowWord, List.length_append, List.length_map, length_toList]
    have h₀ := hr 0
    have h₁ := hr 1
    omega
  rw [routeWord, List.length_flatMap]
  have hp := List.sum_le_length_nsmul ((List.range 9).map fun k => (phaseWord w k codes).length) _ (by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact phaseBound k (List.mem_range.mp hk))
  simp only [List.length_map, List.length_range, nsmul_eq_mul, Nat.cast_id] at hp
  exact hp

set_option maxRecDepth 16384 in
/-- A width of 3.472 times the logarithmic pattern budget leaves strict
slack in the local overlap rate. -/
theorem overlap_rate_width : (12209 : ℕ) ^ 3472 < 2 ^ 1000 * 10000 ^ 3472 := by
  decide +kernel

end Rubik.Flat.JointRouting
