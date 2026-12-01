module

public import Rubik.Slotnet61ChoiceWords

/-! Weighted binary routes for the color-aware Slotnet selector. A word
returned by the search carries its length and routing correctness proof. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

structure Route {n : ℕ} (stages : List (SwapOptions n)) (input target : BitVec n) where
  word : List Bool
  length_eq : word.length = stages.length
  routes : eval bitSwap (chosenSwaps stages word) input = target

def Route.prepend {n : ℕ} {stages : List (SwapOptions n)} {input target : BitVec n}
    (stage : SwapOptions n) (bit : Bool)
    (route : Route stages (eval bitSwap (stage bit) input) target) :
    Route (stage :: stages) input target where
  word := bit :: route.word
  length_eq := by simp [route.length_eq]
  routes := by rw [eval_chosenSwaps_cons]; exact route.routes

def Route.greedy {n : ℕ} (stages : List (SwapOptions n)) (input target : BitVec n)
    (h : Routes (stages.map fun t b => eval bitSwap (t b)) input target) :
    Route stages input target :=
  ⟨greedyWord target stages input, greedyWord_length _ _ _, greedyWord_routes _ _ _ h⟩

theorem Route.reachable {n : ℕ} {stages : List (SwapOptions n)} {input target : BitVec n}
    (r : Route stages input target) :
    Routes (stages.map fun t b => eval bitSwap (t b)) input target := by
  induction stages generalizing input with
  | nil => simpa [Routes, chosenSwaps] using r.routes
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
      exact ⟨b, ih ⟨bits, hl, hr⟩⟩

def score (weights : List ℤ) (word : List Bool) : ℤ :=
  (weights.zipWith (fun w b => if b then w else 0) word).sum

/-- Merge two ranked branches, retaining at most the requested number of
routes. Consume the false branch first when the scores agree. -/
def mergeTop {α : Type} (cost : α → ℤ) : ℕ → List α → List α → List α
  | 0, _, _ => []
  | n + 1, [], ys => ys.take (n + 1)
  | n + 1, xs, [] => xs.take (n + 1)
  | n + 1, x :: xs, y :: ys =>
    if cost x ≤ cost y then x :: mergeTop cost n xs (y :: ys)
    else y :: mergeTop cost n (x :: xs) ys

/-- Keep up to `limit` routes with the cheapest scores. Ties favor the false
branch at the first differing position. -/
def rankedRoutes {n : ℕ} (target : BitVec n) (limit : ℕ) :
    (stages : List (SwapOptions n)) → List ℤ → (input : BitVec n) →
      List (Route stages input target)
  | [], _, input =>
    if h : input = target then [⟨[], rfl, h⟩].take limit else []
  | stage :: rest, weights, input =>
    let extend (b : Bool) :=
      (rankedRoutes target limit rest weights.tail (eval bitSwap (stage b) input)).map
        (Route.prepend stage b)
    mergeTop (fun x => score weights x.word) limit (extend false) (extend true)

/-- Compute backward support bitmaps once, for all requests to the same splitter. -/
def suffixSupports {n : ℕ} (target : BitVec n) : List (SwapOptions n) → List ℕ
  | [] => [1 <<< target.toNat]
  | t :: ts =>
    let tail := suffixSupports target ts
    let data := tail.head?.getD 0
    (stagePreimageBitmap (t false) data ||| stagePreimageBitmap (t true) data) :: tail

theorem suffixSupports_head {n : ℕ} (target : BitVec n) (ts : List (SwapOptions n)) :
    (suffixSupports target ts).head?.getD 0 = binaryReachable ts target := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [suffixSupports, List.head?_cons, Option.getD_some, ih, binaryReachable]

theorem suffixSupports_cons {n : ℕ} (target : BitVec n) (stage : SwapOptions n)
    (stages : List (SwapOptions n)) :
    suffixSupports target (stage :: stages) = binaryReachable (stage :: stages) target ::
      suffixSupports target stages := by
  simp only [suffixSupports, suffixSupports_head, binaryReachable]

/-- Drop a branch when its next input lies outside the reachable suffix. -/
def rankedWithSupports {n : ℕ} (target : BitVec n) (limit : ℕ) :
    (stages : List (SwapOptions n)) → List ℕ → List ℤ → (input : BitVec n) →
      List (Route stages input target)
  | [], _, weights, input => rankedRoutes target limit [] weights input
  | stage :: rest, supports, weights, input =>
    let tail := supports.tail
    let extend (b : Bool) :=
      let next := eval bitSwap (stage b) input
      if (tail.head?.getD 0).testBit next.toNat then
        (rankedWithSupports target limit rest tail weights.tail next).map (Route.prepend stage b)
      else []
    mergeTop (fun x => score weights x.word) limit (extend false) (extend true)

theorem rankedWithSupports_eq {n : ℕ} (target : BitVec n) (limit : ℕ)
    (stages : List (SwapOptions n)) (weights : List ℤ) (input : BitVec n) :
    rankedWithSupports target limit stages (suffixSupports target stages) weights input =
      rankedRoutes target limit stages weights input := by
  induction stages generalizing weights input with
  | nil => rfl
  | cons stage rest ih =>
    simp only [rankedWithSupports, suffixSupports_cons, List.tail_cons, ih, rankedRoutes,
      suffixSupports_head]
    have guard (b : Bool) :
        let x := eval bitSwap (stage b) input
        (if (binaryReachable rest target).testBit x.toNat then
          (rankedRoutes target limit rest weights.tail x).map (Route.prepend stage b) else []) =
          (rankedRoutes target limit rest weights.tail x).map (Route.prepend stage b) := by
      dsimp only
      split
      · rfl
      · rename_i h
        have hempty : rankedRoutes target limit rest weights.tail (eval bitSwap (stage b) input) = [] :=
          List.eq_nil_iff_forall_not_mem.mpr fun r _ =>
            h ((binaryReachable_testBit rest target _).mpr r.reachable)
        rw [hempty, List.map_nil]
    simp only [guard]

/-- Minimize the score of a route together with the score of its continuation.
The ranked list is processed in order, with the earliest candidate winning a tie. -/
def select {α : Type} (cost : α → ℤ) (candidates : List α) (fallback : α) : α :=
  (candidates.foldr (fun a found =>
    some (found.elim a fun b => if cost a ≤ cost b then a else b)) none).getD fallback

def firstWeights : List ℤ :=
  [55524, -16746, 31758, 3909, 2556, -8472, 1682, -1733, 1478, -705, -2875, -1634,
    1297, -2057, 189, 1122, 1148, 392, -2659, 1487, 1304, 96, -1442, -100]

def secondWeights : List ℤ :=
  [18356, 9666, 1889, -4177, 1317, -1669, 8, 39, 0, 0, 601, 0, 21, 225, -32, 0]

def finisherWeights (g : Fin 3) : List ℤ :=
  match g.val with
  | 0 => [-93415, -556, 1696, 70, -2568, -171, -229]
  | 1 => [43583, 323, -192, 502, 223, 0, 0]
  | _ => [44445, 221, 165, -42, 446, 0, 0]

def finisher (g : Fin 3) (x : FourMask) : Route (finish g) x.val 15#8 :=
  ((rankedRoutes 15#8 1 (finish g) (finisherWeights g) x.val).head?).getD
    (Route.greedy _ _ _ (routes_of_binaryReachable_eq (finishChecked g) x.property))

def firstCandidates (x : EightMask 24) : List (Route split24 x.val 255#24) :=
  rankedRoutes 255#24 8 split24 firstWeights x.val

def secondCandidates (x : EightMask 16) : List (Route split16 x.val 255#16) :=
  rankedRoutes 255#16 8 split16 secondWeights x.val

end Rubik.Cube.Slotnet61.Lookahead
