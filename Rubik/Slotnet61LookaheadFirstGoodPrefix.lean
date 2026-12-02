module

public import Rubik.Slotnet61LookaheadRoutes
public import Rubik.PackedBitCount
public import Rubik.PackedFieldPerm
import Mathlib.Data.BitVec

/-! The two mask-only prefix decisions of the two-finalist policy. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork PackedDigits

private def dropBits (bitmap remove : Nat) : Nat :=
  bitmap ^^^ (bitmap &&& remove)

private theorem dropBits_testBit (bitmap remove i : Nat) :
    (dropBits bitmap remove).testBit i = (bitmap.testBit i && !remove.testBit i) := by
  simp only [dropBits, Nat.testBit_xor, Nat.testBit_and]
  cases bitmap.testBit i <;> cases remove.testBit i <;> decide

private def reachableAfterOne : Nat := binaryReachable (split24.drop 1) 255#24
private def reachableAfterTwo : Nat := binaryReachable (split24.drop 2) 255#24
private def stage0 : SwapOptions 24 := split24[0]'(by decide)
private def stage1 : SwapOptions 24 := split24[1]'(by decide)

private def preferOffFirst : Nat := stagePreimageBitmap (stage0 false) reachableAfterOne
private def preferOnSecond : Nat := stagePreimageBitmap (stage1 true) reachableAfterTwo

/-- The first routing decision prefers the off branch whenever it can finish.
The second routing decision prefers the on branch. Both depend only on the
first eight-of-twenty-four mask. -/
def firstGoodPrefix (x : BitVec 24) : Bool × Bool :=
  let first := !preferOffFirst.testBit x.toNat
  (first, preferOnSecond.testBit (eval bitSwap (stage0 first) x).toNat)

/-- The first mask after applying both mask-only decisions. -/
def firstGoodAfterPrefix (x : BitVec 24) : BitVec 24 :=
  eval bitSwap (stage1 (firstGoodPrefix x).2)
    (eval bitSwap (stage0 (firstGoodPrefix x).1) x)

private theorem split24_eq_cons : split24 = stage0 :: stage1 :: split24.drop 2 := by rfl

theorem firstGoodPrefix_routes (x : BitVec 24) (hx : x.cpop.toNat = 8) :
    Routes ((split24.drop 2).map fun t b => eval bitSwap (t b))
      (firstGoodAfterPrefix x) 255#24 := by
  unfold firstGoodAfterPrefix
  have h := routes_of_binaryReachable_eq split24Checked hx
  rw [split24_eq_cons] at h
  have hs : split24.drop 1 = stage1 :: split24.drop 2 := by rfl
  have h₁ (b : Bool) :
      reachableAfterOne.testBit (eval bitSwap (stage0 b) x).toNat = true ↔
        Routes ((stage1 :: split24.drop 2).map fun t b => eval bitSwap (t b))
          (eval bitSwap (stage0 b) x) 255#24 := by
    rw [← hs]
    exact binaryReachable_testBit _ _ _
  let a := (firstGoodPrefix x).1
  let y := eval bitSwap (stage0 a) x
  have hy : reachableAfterOne.testBit y.toNat = true := by
    have he : preferOffFirst.testBit x.toNat =
        reachableAfterOne.testBit (eval bitSwap (stage0 false) x).toNat :=
      stagePreimageBitmap_testBit _ _ _
    change ∃ b, Routes ((stage1 :: split24.drop 2).map fun t b => eval bitSwap (t b))
      (eval bitSwap (stage0 b) x) 255#24 at h
    obtain ⟨b,hb⟩ := h
    cases hf : preferOffFirst.testBit x.toNat with
    | true =>
      change reachableAfterOne.testBit (eval bitSwap (stage0 (!preferOffFirst.testBit x.toNat)) x).toNat = true
      rw [hf]
      exact he.symm.trans hf
    | false =>
      cases b with
      | false => exact False.elim (by rw [(h₁ false).mpr hb] at he; simp [hf] at he)
      | true =>
        change reachableAfterOne.testBit (eval bitSwap (stage0 (!preferOffFirst.testBit x.toNat)) x).toNat = true
        rw [hf]
        exact (h₁ true).mpr hb
  have hr := (binaryReachable_testBit _ 255#24 y).mp hy
  rw [hs] at hr
  change ∃ b, Routes ((split24.drop 2).map fun t b => eval bitSwap (t b))
    (eval bitSwap (stage1 b) y) 255#24 at hr
  obtain ⟨b,hb⟩ := hr
  have he : preferOnSecond.testBit y.toNat =
      reachableAfterTwo.testBit (eval bitSwap (stage1 true) y).toNat :=
    stagePreimageBitmap_testBit _ _ _
  change Routes _ (eval bitSwap (stage1 (preferOnSecond.testBit y.toNat)) y) _
  cases hf : preferOnSecond.testBit y.toNat with
  | true =>
    exact (binaryReachable_testBit _ _ _).mp (he.symm.trans hf)
  | false =>
    cases b with
    | false => exact hb
    | true =>
      have ht := (binaryReachable_testBit _ 255#24 (eval bitSwap (stage1 true) y)).mpr hb
      change reachableAfterTwo.testBit (eval bitSwap (stage1 true) y).toNat = true at ht
      rw [ht] at he
      simp [hf] at he

def firstGoodExtend (x : BitVec 24)
    (r : Route (split24.drop 2) (firstGoodAfterPrefix x) 255#24) :
    Route split24 x 255#24 :=
  Route.prepend stage0 (firstGoodPrefix x).1
    (Route.prepend stage1 (firstGoodPrefix x).2 r)

private def rareFirst : Nat := dropBits (weightBitmap 24 8) preferOffFirst
private def rareSecond : Nat :=
  dropBits ((weightBitmap 24 8) &&& preferOffFirst) (stagePreimageBitmap (stage0 false) preferOnSecond) |||
    dropBits rareFirst (stagePreimageBitmap (stage0 true) preferOnSecond)

private theorem rareFirst_testBit (x : BitVec 24) :
    rareFirst.testBit x.toNat = (decide (x.cpop.toNat = 8) && (firstGoodPrefix x).1) := by
  rw [rareFirst, dropBits_testBit, weightBitmap_testBit]
  rfl

private theorem rareSecond_testBit (x : BitVec 24) :
    rareSecond.testBit x.toNat = (decide (x.cpop.toNat = 8) && !(firstGoodPrefix x).2) := by
  simp only [rareSecond, Nat.testBit_or, dropBits_testBit, Nat.testBit_and, weightBitmap_testBit,
    rareFirst_testBit, firstGoodPrefix, stagePreimageBitmap_testBit]
  cases preferOffFirst.testBit x.toNat <;> simp

private def countPow : Nat → Nat → Nat
  | 0, bits => countSetBits 1 bits
  | k + 1, bits =>
    if bits = 0 then 0
    else
      let span := 2 ^ k
      countPow k (bits % 2 ^ span) + countPow k (bits >>> span)

private theorem countPow_eq (k bits : Nat) : countPow k bits = countSetBits (2 ^ k) bits := by
  induction k generalizing bits with
  | zero => rfl
  | succ k ih =>
    by_cases hz : bits = 0
    · subst bits
      have h : (0 : Nat).testBit = fun _ => false := funext Nat.zero_testBit
      simp [countPow, countSetBits, h]
    rw [countPow, ite_eq_right hz]
    dsimp only
    rw [ih, ih, pow_succ, Nat.mul_two, countSetBits_split]
    congr 1
    unfold countSetBits
    apply List.countP_congr
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    simp only [List.mem_range.mp hi, decide_true, Bool.true_and]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem prefix_counts : countPow 24 rareFirst = 355 ∧ countPow 24 rareSecond = 10641 := by
  decide +kernel

/-- Exactly 355 first masks use the rare first decision. -/
theorem firstGoodPrefix_first_count :
    Nat.card {x : BitVec 24 // x.cpop.toNat = 8 ∧ (firstGoodPrefix x).1 = true} = 355 := by
  let e := Equiv.subtypeEquiv
    (p := fun x : BitVec 24 => x.cpop.toNat = 8 ∧ (firstGoodPrefix x).1 = true)
    (q := fun i : Fin (2 ^ 24) => rareFirst.testBit i.val = true)
    (BitVec.equivFin (m := 24)).toEquiv (fun x => by
    change x.cpop.toNat = 8 ∧ (firstGoodPrefix x).1 = true ↔ rareFirst.testBit x.toNat = true
    rw [rareFirst_testBit, Bool.and_eq_true, decide_eq_true_eq])
  exact (Nat.card_congr e).trans ((card_setBits _ _).trans
    ((countPow_eq _ _).symm.trans prefix_counts.1))

/-- Exactly 10,641 first masks use the rare second decision. -/
theorem firstGoodPrefix_second_count :
    Nat.card {x : BitVec 24 // x.cpop.toNat = 8 ∧ (firstGoodPrefix x).2 = false} = 10641 := by
  let e := Equiv.subtypeEquiv
    (p := fun x : BitVec 24 => x.cpop.toNat = 8 ∧ (firstGoodPrefix x).2 = false)
    (q := fun i : Fin (2 ^ 24) => rareSecond.testBit i.val = true)
    (BitVec.equivFin (m := 24)).toEquiv (fun x => by
    change x.cpop.toNat = 8 ∧ (firstGoodPrefix x).2 = false ↔ rareSecond.testBit x.toNat = true
    rw [rareSecond_testBit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'])
  exact (Nat.card_congr e).trans ((card_setBits _ _).trans
    ((countPow_eq _ _).symm.trans prefix_counts.2))

private theorem preimageSteps_eq {n : Nat} (s : List (Fin n × Fin n)) (data : Nat) :
    preimageSteps s data = stagePreimageBitmap s data := by
  induction s with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨a, b⟩ := t
    simp only [preimageSteps, forceNat_eq, ih, stagePreimageBitmap, List.foldr_cons]

/-- The first bitmap marks masks with a routing word. The second marks masks
with at least two distinct routing words. -/
def routeMultiplicity {n : Nat} (target : BitVec n) :
    List (SwapOptions n) → Nat × Nat
  | [] => (1 <<< target.toNat, 0)
  | t :: rest =>
    match routeMultiplicity target rest with
    | (reached, repeated) =>
      forceNat reached fun reached =>
      forceNat repeated fun repeated =>
      forceNat (preimageSteps (t false) reached) fun off =>
      forceNat (preimageSteps (t true) reached) fun on =>
      forceNat (preimageSteps (t false) repeated) fun offMany =>
      forceNat (preimageSteps (t true) repeated) fun onMany =>
        (off ||| on, (offMany ||| onMany) ||| (off &&& on))

/-- The number of binary words that route an input to the target. -/
def routeMultiplicityCount {n : Nat} (target : BitVec n) :
    List (SwapOptions n) → BitVec n → Nat
  | [], x => if x = target then 1 else 0
  | t :: rest, x => routeMultiplicityCount target rest (eval bitSwap (t false) x) +
    routeMultiplicityCount target rest (eval bitSwap (t true) x)

private def singletonRoutingWords {n : Nat} (target : BitVec n) :
    List (SwapOptions n) → BitVec n → List (List Bool)
  | [], x => if x = target then [[]] else []
  | t :: rest, x =>
    (singletonRoutingWords target rest (eval bitSwap (t false) x)).map (false :: ·) ++
      (singletonRoutingWords target rest (eval bitSwap (t true) x)).map (true :: ·)

private theorem singletonRoutingWords_length {n : Nat} (target x : BitVec n) (stages : List (SwapOptions n)) :
    (singletonRoutingWords target stages x).length = routeMultiplicityCount target stages x := by
  induction stages generalizing x with
  | nil => by_cases h : x = target <;> simp [singletonRoutingWords, routeMultiplicityCount, h]
  | cons t rest ih => simp [singletonRoutingWords, routeMultiplicityCount, ih]

private theorem Route.mem_singletonRoutingWords {n : Nat} {stages : List (SwapOptions n)}
    {x target : BitVec n} (r : Route stages x target) : r.word ∈ singletonRoutingWords target stages x := by
  induction stages generalizing x with
  | nil =>
    have hw : r.word = [] := List.length_eq_zero_iff.mp r.length_eq
    have hr := r.routes
    rw [hw] at hr
    simp only [chosenSwaps, List.zipWith_nil_right, List.flatten_nil, eval_nil, Equiv.Perm.one_apply] at hr
    simp [singletonRoutingWords, hw, hr]
  | cons stage rest ih =>
    cases h : r.word with
    | nil =>
      have hl := r.length_eq
      simp [h] at hl
    | cons b bits =>
      have hl := r.length_eq
      have hr := r.routes
      rw [h, eval_chosenSwaps_cons] at hr
      simp only [h, List.length_cons, Nat.succ.injEq] at hl
      have he := ih ⟨bits, hl, hr⟩
      cases b <;>
        simp [singletonRoutingWords, he]

/-- A unit multiplicity means every successful route uses the same word. -/
theorem Route.word_eq_of_multiplicity_one {n : Nat} {stages : List (SwapOptions n)}
    {x target : BitVec n} (a b : Route stages x target)
    (h : routeMultiplicityCount target stages x = 1) : a.word = b.word := by
  have hlen := (singletonRoutingWords_length target x stages).trans h
  have ha := a.mem_singletonRoutingWords
  have hb := b.mem_singletonRoutingWords
  cases hw : singletonRoutingWords target stages x with
  | nil => simp [hw] at hlen
  | cons w rest =>
    have hr : rest.length = 0 := by simpa [hw] using hlen
    have hempty := List.length_eq_zero_iff.mp hr
    rw [hw, hempty, List.mem_singleton] at ha hb
    exact ha.trans hb.symm

theorem routeMultiplicity_testBit {n : Nat} (target x : BitVec n)
    (stages : List (SwapOptions n)) :
    ((routeMultiplicity target stages).1.testBit x.toNat = true ↔
      1 ≤ routeMultiplicityCount target stages x) ∧
    ((routeMultiplicity target stages).2.testBit x.toNat = true ↔
      2 ≤ routeMultiplicityCount target stages x) := by
  induction stages generalizing x with
  | nil =>
    simp only [routeMultiplicity, routeMultiplicityCount, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.zero_testBit, Nat.testBit_two_pow, decide_eq_true_eq]
    by_cases eq : x = target
    · simp [eq]
    · have neq : x.toNat ≠ target.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
      simp [eq, Ne.symm neq]
  | cons t rest ih =>
    generalize h : routeMultiplicity target rest = pair
    obtain ⟨reached, repeated⟩ := pair
    simp only [routeMultiplicity, h, forceNat_eq, routeMultiplicityCount, Nat.testBit_or, Nat.testBit_and,
      Bool.or_eq_true, Bool.and_eq_true, preimageSteps_eq, stagePreimageBitmap_testBit]
    rw [h] at ih
    simp only [(ih _).1, (ih _).2]
    omega

/-- Masks sent to a given set by the two mask-only prefix decisions. -/
private def firstGoodPrefixPreimage (data : Nat) : Nat :=
  forceNat ((preimageSteps (stage1 true) data &&& preferOnSecond) |||
    dropBits (preimageSteps (stage1 false) data) preferOnSecond) fun one =>
      (preimageSteps (stage0 false) one &&& preferOffFirst) |||
        dropBits (preimageSteps (stage0 true) one) preferOffFirst

private theorem firstGoodPrefixPreimage_testBit (data : Nat) (x : BitVec 24) :
    (firstGoodPrefixPreimage data).testBit x.toNat =
      data.testBit (firstGoodAfterPrefix x).toNat := by
  simp only [firstGoodPrefixPreimage, forceNat_eq, Nat.testBit_or, Nat.testBit_and, dropBits_testBit,
    preimageSteps_eq, stagePreimageBitmap_testBit, firstGoodAfterPrefix, firstGoodPrefix]
  cases preferOffFirst.testBit x.toNat <;> simp
  · cases preferOnSecond.testBit (eval bitSwap (stage0 true) x).toNat <;> simp
  · cases preferOnSecond.testBit (eval bitSwap (stage0 false) x).toNat <;> simp

private def singletonCuts : Nat :=
  match routeMultiplicity 255#24 (split24.drop 2) with
  | (reached, repeated) => dropBits reached repeated

private def onSingletonCuts : Nat :=
  let reached := (routeMultiplicity 255#24 (split24.drop 3)).1
  singletonCuts &&& preimageSteps ((split24[2]'(by decide)) true) reached

private def singletonInput (cut : Nat) : Nat :=
  weightBitmap 24 8 &&& firstGoodPrefixPreimage cut

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singletonTally : countPow 24 (singletonInput singletonCuts) = 29663 := by
  decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singletonOnTally : countPow 24 (singletonInput onSingletonCuts) = 14761 := by
  decide +kernel

private theorem singletonCuts_testBit (x : BitVec 24) :
    singletonCuts.testBit x.toNat = true ↔ routeMultiplicityCount 255#24 (split24.drop 2) x = 1 := by
  have h := routeMultiplicity_testBit 255#24 x (split24.drop 2)
  unfold singletonCuts
  generalize hm : routeMultiplicity 255#24 (split24.drop 2) = pair
  obtain ⟨reach, repeated⟩ := pair
  rw [hm] at h
  rw [dropBits_testBit, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, h.1, h.2]
  omega


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singletonCutTally : countPow 24 singletonCuts = 29145 := by
  decide +kernel

/-- Count singleton cut states collectively by backward multiplicity. -/
theorem firstGood_singleton_cut_count :
    Nat.card {x : BitVec 24 // routeMultiplicityCount 255#24 (split24.drop 2) x = 1} = 29145 := by
  let e := Equiv.subtypeEquiv
    (p := fun x : BitVec 24 => routeMultiplicityCount 255#24 (split24.drop 2) x = 1)
    (q := fun i : Fin (2 ^ 24) => singletonCuts.testBit i.val = true)
    (BitVec.equivFin (m := 24)).toEquiv (fun x => (singletonCuts_testBit x).symm)
  exact (Nat.card_congr e).trans ((card_setBits _ _).trans ((countPow_eq _ _).symm.trans singletonCutTally))

private theorem count_singleton_input (cut result : Nat) (p : BitVec 24 → Prop)
    (hbits : ∀ x : BitVec 24, cut.testBit x.toNat = true ↔ p x)
    (hcount : countPow 24 (singletonInput cut) = result) :
    Nat.card {x : BitVec 24 // x.cpop.toNat = 8 ∧ p (firstGoodAfterPrefix x)} = result := by
  let e := Equiv.subtypeEquiv
    (p := fun x : BitVec 24 => x.cpop.toNat = 8 ∧ p (firstGoodAfterPrefix x))
    (q := fun i : Fin (2 ^ 24) => (singletonInput cut).testBit i.val = true)
    (BitVec.equivFin (m := 24)).toEquiv (fun x => by
    change x.cpop.toNat = 8 ∧ p (firstGoodAfterPrefix x) ↔ (singletonInput cut).testBit x.toNat = true
    rw [singletonInput, Nat.testBit_and, Bool.and_eq_true, weightBitmap_testBit, decide_eq_true_eq,
      firstGoodPrefixPreimage_testBit, hbits])
  exact (Nat.card_congr e).trans ((card_setBits _ _).trans ((countPow_eq _ _).symm.trans hcount))

/-- The singleton class has 29,663 original masks, including multiplicities
from both deterministic prefix decisions. -/
theorem firstGood_singleton_count :
    Nat.card {x : BitVec 24 // x.cpop.toNat = 8 ∧
      routeMultiplicityCount 255#24 (split24.drop 2) (firstGoodAfterPrefix x) = 1} = 29663 :=
  count_singleton_input singletonCuts _ _ singletonCuts_testBit singletonTally

/-- Of the original masks in the singleton class, 14,761 require the on
branch at stage two. -/
theorem firstGood_singleton_on_count :
    Nat.card {x : BitVec 24 // x.cpop.toNat = 8 ∧
      (routeMultiplicityCount 255#24 (split24.drop 2) (firstGoodAfterPrefix x) = 1 ∧
       1 ≤ routeMultiplicityCount 255#24 (split24.drop 3)
         (eval bitSwap ((split24[2]'(by decide)) true) (firstGoodAfterPrefix x)))} = 14761 := by
  apply count_singleton_input onSingletonCuts 14761 (fun x =>
    routeMultiplicityCount 255#24 (split24.drop 2) x = 1 ∧
      1 ≤ routeMultiplicityCount 255#24 (split24.drop 3)
        (eval bitSwap ((split24[2]'(by decide)) true) x)) _ singletonOnTally
  intro x
  rw [onSingletonCuts, Nat.testBit_and, Bool.and_eq_true, singletonCuts_testBit,
    preimageSteps_eq, stagePreimageBitmap_testBit, (routeMultiplicity_testBit _ _ _).1]

end Rubik.Cube.Slotnet61.Lookahead
