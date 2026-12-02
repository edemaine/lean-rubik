module

public import Rubik.Slotnet61LookaheadRootCertificate
public import Rubik.Slotnet61LookaheadTailCount
import Mathlib.Tactic

/-! Join independently checked consecutive prefix windows. The checker
uses ordinary natural arithmetic, so its generated equality proofs can
be checked by the kernel in a memory-bounded build. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset PackedDigits

def checkPrefixWindow (valid start : Nat) (rows : List PrefixRoot) : Bool :=
  (rows.zipIdx start).all fun (root, i) =>
    if hi : i < firstPacketSize then root.check ⟨i, hi⟩ valid else false

theorem checkPrefixWindow_append (valid start : Nat) (a b : List PrefixRoot) :
    checkPrefixWindow valid start (a ++ b) =
      (checkPrefixWindow valid start a && checkPrefixWindow valid (start + a.length) b) := by
  simp [checkPrefixWindow, List.zipIdx_append]

theorem checkPrefixWindow_get (valid start : Nat) (rows : List PrefixRoot)
    (checked : checkPrefixWindow valid start rows = true)
    (i : Fin rows.length) (hi : start + i.val < firstPacketSize) :
    rows[i.val].check ⟨start + i.val, hi⟩ valid = true := by
  have hz : i.val < (rows.zipIdx start).length := by simp
  have hh := List.all_eq_true.mp checked _ (List.getElem_mem hz)
  simpa [List.getElem_zipIdx, hi, Nat.add_comm] using hh

def firstWindow (valid : Nat) (rows : List PrefixRoot) : Nat :=
  (rows.map (fun r => r.firstVector valid)).sum

def tailWindow (valid : Nat) (rows : List PrefixRoot) : Nat :=
  (rows.map (fun r => r.tailHistogram valid)).sum

theorem firstWindow_append (valid : Nat) (a b : List PrefixRoot) :
    firstWindow valid (a ++ b) = firstWindow valid a + firstWindow valid b := by
  simp [firstWindow]

theorem tailWindow_append (valid : Nat) (a b : List PrefixRoot) :
    tailWindow valid (a ++ b) = tailWindow valid a + tailWindow valid b := by
  simp [tailWindow]

def windowRoots (rows : List PrefixRoot) (hlen : rows.length = firstPacketSize)
    (x : FirstMask) : PrefixRoot :=
  rows[x.val]'((x.cast hlen.symm).isLt)

theorem windowRoots_checked (valid : Nat) (rows : List PrefixRoot)
    (hlen : rows.length = firstPacketSize) (checked : checkPrefixWindow valid 0 rows = true)
    (x : FirstMask) : (windowRoots rows hlen x).check x valid = true := by
  simpa [windowRoots] using checkPrefixWindow_get valid 0 rows checked (x.cast hlen.symm)
    (by simp)

private theorem windowRoots_map (rows : List PrefixRoot) (hlen : rows.length = firstPacketSize) :
    (List.finRange firstPacketSize).map (windowRoots rows hlen) = rows := by
  apply List.ext_getElem
  · simp [hlen]
  intro i hi hj
  simp only [List.getElem_map, List.getElem_finRange]
  rfl

theorem windowRoots_first (valid : Nat) (rows : List PrefixRoot)
    (hlen : rows.length = firstPacketSize) :
    prefixFirstVector (windowRoots rows hlen) valid = firstWindow valid rows := by
  unfold prefixFirstVector firstWindow
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun rs : List PrefixRoot => (rs.map (fun r => r.firstVector valid)).sum)
      (windowRoots_map rows hlen)

theorem windowRoots_tail (valid : Nat) (rows : List PrefixRoot)
    (hlen : rows.length = firstPacketSize) :
    prefixHistogram (windowRoots rows hlen) valid = tailWindow valid rows := by
  unfold prefixHistogram tailWindow
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun rs : List PrefixRoot => (rs.map (fun r => r.tailHistogram valid)).sum)
      (windowRoots_map rows hlen)

/-- Turn the checked prefix and suffix censuses into rates for the selected policy. -/
theorem prefixWindowsRates
    (valid : Nat) (rows : List PrefixRoot) (hlen : rows.length = firstPacketSize)
    (hv : ∀ i, valid.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8))
    (checked : checkPrefixWindow valid 0 rows = true)
    (second : Palette → List Nat) (hs : ∀ j, secondPacketCheck j.val (second j) = true)
    {bits : Nat} (planes : Fin bits → Nat)
    (hmass : ∀ h : CoarseTail, digit 32 (tailLane h).val (tailWindow valid rows) =
      ∑ b : Fin bits, if (planes b).testBit h.val then 2 ^ b.val else 0)
    (hfirst : ∀ i : Fin 61, i.val < 31 → (jointParameters i).limit < (jointParameters i).width →
      digit 64 i.val (firstWindow valid rows) ≤ (jointParameters i).numerator)
    (htail : ∀ i : Fin 61, 31 ≤ i.val → (jointParameters i).limit < (jointParameters i).width →
      weightedTailCount second (i.val - 31) (jointParameters i).complement planes ≤
        (jointParameters i).numerator) :
    let p := prefixPolicy (windowRoots rows hlen) valid
      (fun h => by rw [hv, tailLane_weight]; decide) (windowRoots_checked valid rows hlen checked) second hs
    @CertifiedRates jointBudget _ p.cover.table.policy := by
  dsimp only
  apply JointCover.certifiedRates
  · intro i hi active
    have hi' : i.val < 25 := (by decide : ∀ j : Fin 61, j.val < 31 →
      (jointParameters j).limit < (jointParameters j).width → j.val < 25) i hi active
    have he : prefixComplement ⟨i.val, hi'⟩ = (jointParameters i).complement := rfl
    rw [prefixPolicy_first_rectangle _ _ hv, ← he]
    change (∑ x, (windowRoots rows hlen x).firstCount valid
      (⟨i.val, hi'⟩ : PrefixStage).val (prefixComplement ⟨i.val, hi'⟩)) ≤ _
    rw [← prefixFirstVector_digit _ _ hv ⟨i.val, hi'⟩, windowRoots_first]
    exact hfirst i hi active
  · intro i hi active
    rw [prefixPolicy_tail_rectangle _ _ hv, windowRoots_tail]
    exact ((JointTable.weightedTailCount_eq _ (i.val - 31) (jointParameters i).complement
      planes (fun h => digit 32 (tailLane h).val (tailWindow valid rows)) hmass).symm.le).trans
        (htail i hi active)

/-- An executable description of the ballots together with its checked palette cache. -/
structure PrefixRecipe where
  scored : ScoredPrefix
  palettes : List Nat
  cacheOK : scored.paletteCacheCheck palettes = true

def PrefixRecipe.root (p : PrefixRecipe) (scores penalty valid : Nat) : PrefixRoot :=
  p.scored.makeCached scores penalty valid p.palettes p.cacheOK

def prefixRows (scores penalty valid : Nat) (recipes : List PrefixRecipe) : List PrefixRoot :=
  recipes.map (fun p => p.root scores penalty valid)

def PrefixRecipe.withTotals {A : Type} (p : PrefixRecipe) (scores penalty valid start : Nat)
    (k : Bool → Nat → Nat → A) : A :=
  p.scored.withRoot scores penalty valid p.palettes p.cacheOK fun root =>
    let ok := if hi : start < firstPacketSize then root.check ⟨start, hi⟩ valid else false
    forceNat (root.firstVector valid) fun f =>
    forceNat (root.tailHistogram valid) fun t =>
      match ok with
      | true => k true f t
      | false => k false f t

theorem PrefixRecipe.withTotals_eq {A : Type} (p : PrefixRecipe) (scores penalty valid start : Nat)
    (k : Bool → Nat → Nat → A) :
    p.withTotals scores penalty valid start k =
      let root := p.root scores penalty valid
      let ok := if hi : start < firstPacketSize then root.check ⟨start, hi⟩ valid else false
      k ok (root.firstVector valid) (root.tailHistogram valid) := by
  simp only [withTotals, ScoredPrefix.withRoot_eq, PrefixRecipe.root, forceNat_eq]
  generalize (if hi : start < firstPacketSize then
    (p.scored.makeCached scores penalty valid p.palettes p.cacheOK).check ⟨start, hi⟩ valid
    else false) = ok
  cases ok <;> rfl

/-- Count and check a window in one traversal. Force the packed subtotals before
passing them back to the caller so comparison and addition reuse their values. -/
def withPrefixCensus {A : Type} (scores penalty valid : Nat) :
    Nat → List PrefixRecipe → (Bool → Nat → Nat → A) → A
  | _, [], k => k true 0 0
  | start, p :: ps, k =>
    p.withTotals scores penalty valid start fun ok f0 t0 =>
    withPrefixCensus scores penalty valid (start + 1) ps fun checked f t =>
    forceNat (f0 + f) fun nextFirst =>
    forceNat (t0 + t) fun nextTail =>
      k (ok && checked) nextFirst nextTail

theorem withPrefixCensus_eq {A : Type} (scores penalty valid start : Nat)
    (recipes : List PrefixRecipe) (k : Bool → Nat → Nat → A) :
    withPrefixCensus scores penalty valid start recipes k =
      let roots := prefixRows scores penalty valid recipes
      k (checkPrefixWindow valid start roots) (firstWindow valid roots) (tailWindow valid roots) := by
  induction recipes generalizing start k with
  | nil => rfl
  | cons p ps ih =>
    simp only [withPrefixCensus, PrefixRecipe.withTotals_eq, ih, forceNat_eq,
      prefixRows, List.map_cons, checkPrefixWindow, List.zipIdx_cons, List.all_cons,
      firstWindow, tailWindow, List.sum_cons]

def prefixCensusCheck (scores penalty valid start : Nat) (recipes : List PrefixRecipe)
    (first tail : Nat) : Bool :=
  withPrefixCensus scores penalty valid start recipes fun checked f t =>
    checked && (f == first) && (t == tail)

theorem prefixCensusCheck_sound (scores penalty valid start : Nat) (recipes : List PrefixRecipe)
    (first tail : Nat) (h : prefixCensusCheck scores penalty valid start recipes first tail = true) :
    let rows := prefixRows scores penalty valid recipes
    checkPrefixWindow valid start rows = true ∧
      firstWindow valid rows = first ∧ tailWindow valid rows = tail := by
  simpa [prefixCensusCheck, withPrefixCensus_eq, Bool.and_eq_true, and_assoc] using h

/-- A reusable proof of the census for a consecutive segment of the first-mask space. -/
structure CheckedPrefixWindow (valid start length : Nat) where
  rows : List PrefixRoot
  size_eq : rows.length = length
  checked : checkPrefixWindow valid start rows = true
  first : Nat
  tail : Nat
  first_eq : firstWindow valid rows = first
  tail_eq : tailWindow valid rows = tail

def CheckedPrefixWindow.ofCheck (scores penalty valid start length : Nat)
    (recipes : List PrefixRecipe) (hsize : recipes.length = length) (first tail : Nat)
    (h : prefixCensusCheck scores penalty valid start recipes first tail = true) :
    CheckedPrefixWindow valid start length :=
  let sound := prefixCensusCheck_sound scores penalty valid start recipes first tail h
  ⟨prefixRows scores penalty valid recipes, by simp [prefixRows, hsize],
    sound.1, first, tail, sound.2.1, sound.2.2⟩

def CheckedPrefixWindow.append {valid start a b : Nat}
    (left : CheckedPrefixWindow valid start a)
    (right : CheckedPrefixWindow valid (start + a) b) : CheckedPrefixWindow valid start (a + b) where
  rows := left.rows ++ right.rows
  size_eq := by rw [List.length_append, left.size_eq, right.size_eq]
  checked := by rw [checkPrefixWindow_append, left.checked, left.size_eq, right.checked]; decide
  first := left.first + right.first
  tail := left.tail + right.tail
  first_eq := by rw [firstWindow_append, left.first_eq, right.first_eq]
  tail_eq := by rw [tailWindow_append, left.tail_eq, right.tail_eq]

/-- Move the densely stored candidate totals to their 32-bit lane positions.
The masks describe successive shifts by descending powers of two. -/
def scatterPackedFields (width : Nat) : List Nat → Nat → Nat
  | [], data => data
  | mask :: masks, data =>
    forceNat (data &&& mask) fun moved =>
    forceNat ((data ^^^ moved) ||| (moved <<< (width * (1 <<< masks.length)))) fun output =>
      scatterPackedFields width masks output

/-- Replace the sums of a group of windows by their separately checked totals. -/
def CheckedPrefixWindow.withSums {valid start length : Nat}
    (window : CheckedPrefixWindow valid start length) (first tail : Nat)
    (first_eq : window.first = first) (tail_eq : window.tail = tail) :
    CheckedPrefixWindow valid start length :=
  { window with
    first := first
    tail := tail
    first_eq := window.first_eq.trans first_eq
    tail_eq := window.tail_eq.trans tail_eq }

end Rubik.Cube.Slotnet61.Lookahead
