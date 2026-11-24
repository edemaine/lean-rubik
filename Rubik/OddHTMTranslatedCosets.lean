module

public import Rubik.OddHTMRowExceptions
public import Rubik.OddHTMDenseVerify
import Mathlib.Tactic

/-! A phase-one hit translates the same checked phase-two ball into its
coset. For several hits, only the first translate's exceptions need checking. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

theorem cosetHit_of_translated_ball {p : PositionPerm} {depth radius : Nat}
    {a g : preservedPhase} (ha : CosetHit p depth a.val)
    (hball : CosetHit 1 radius (a * g⁻¹).val) : CosetHit p (depth + radius) g.val := by
  obtain ⟨_, entry, hentry, hends⟩ := cosetHit_iff.mp ha
  have hoffset : SolvedBy radius (a * g⁻¹).val := by
    simpa only [one_mul, inv_inv] using solvedBy_inverse hball.2
  obtain ⟨tail, htail, hsol⟩ := hoffset
  change eval action tail * (a.val * g.val⁻¹) = 1 at hsol
  have hfinish : eval action tail * a.val = g.val := by
    have hh := congrArg (fun x : PositionPerm => x * g.val) hsol
    simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using hh
  refine cosetHit_iff.mpr ⟨g.property.2, entry ++ tail, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · rwa [eval_append, mul_assoc, hends]

def checkTranslatedBalls (exceptions : List DensePhaseTwo) (hits : List preservedPhase) : Bool :=
  match hits with
  | [] => false
  | a :: _ =>
    let offsets := hits.map (fun b => b * a⁻¹)
    exceptions.all (fun q => offsets.any (fun t => !(exceptions.contains (denseStep t q))))

theorem checkTranslatedBalls_sound {exceptions : List DensePhaseTwo} {radius depth : Nat}
    {hits : List preservedPhase} {p : PositionPerm}
    (hball : checkPhaseTwoExcept radius exceptions = true)
    (hhits : ∀ a ∈ hits, CosetHit p depth a.val)
    (hcover : checkTranslatedBalls exceptions hits = true) (g : preservedPhase) :
    CosetHit p (depth + radius) g.val := by
  cases hits with
  | nil => contradiction
  | cons a rest =>
    let q := rowCoords (a * g⁻¹)
    by_cases hq : q ∈ exceptions
    · unfold checkTranslatedBalls at hcover
      obtain ⟨t, ht, hmiss⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcover q hq)
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
      have hnot : denseStep (b * a⁻¹) q ∉ exceptions := by
        intro hmem
        have htrue := List.contains_iff_mem.mpr hmem
        simp only [htrue, Bool.not_true, Bool.false_eq_true] at hmiss
      have hstep : denseStep (b * a⁻¹) q = rowCoords (b * g⁻¹) := by
        change denseStep (b * a⁻¹) (rowCoords (a * g⁻¹)) = _
        rw [show denseStep (b * a⁻¹) (rowCoords (a * g⁻¹)) =
          rowCoords ((b * a⁻¹) * (a * g⁻¹)) from denseStep_correct _ _]
        rw [show (b * a⁻¹) * (a * g⁻¹) = b * g⁻¹ by group]
      exact cosetHit_of_translated_ball (hhits b hb)
        (checkPhaseTwoExcept_sound hball _ (hstep ▸ hnot))
    · exact cosetHit_of_translated_ball (hhits a (by simp))
        (checkPhaseTwoExcept_sound hball _ hq)

/-- Collect the bounded phase-one hits without allocating a coset bitmap. -/
def phaseHitsThrough (estimate : PhaseKey → ℕ) (p : cubeGroup) (depth : Nat) :
    List preservedPhase :=
  (depth + 1).fold (fun n _ acc => foldPhaseHits estimate (fun l g => g :: l)
    n none (.ofPosition p) acc) []

theorem phaseHitsThrough_sound (estimate : PhaseKey → ℕ) (p : cubeGroup) (depth : Nat) :
    ∀ g ∈ phaseHitsThrough estimate p depth, CosetHit p.val depth g.val := by
  let collect (n : Nat) := n.fold (fun i _ acc => foldPhaseHits estimate (fun l g => g :: l)
    i none (.ofPosition p) acc) ([] : List preservedPhase)
  let valid (xs : List preservedPhase) := ∀ g ∈ xs, CosetHit p.val depth g.val
  have hfold (n : Nat) (h : n ≤ depth + 1) : valid (collect n) := by
    induction n with
    | zero => simp only [collect, Nat.fold_zero, valid, List.not_mem_nil, false_implies, implies_true]
    | succ n ih =>
      simp only [collect, Nat.fold_succ]
      refine foldPhaseHits_sound estimate (fun l g => g :: l) valid
        (p := p.val) (k := depth) ?_ n none (.ofPosition p) []
        (by simp [DenseSearchState.ofPosition]) (by
          simpa only [List.length_nil, Nat.zero_add] using (show n ≤ depth by omega)) ?_
      · intro xs a hx ha g hg
        rcases List.mem_cons.mp hg with rfl | hm
        · exact ha
        · exact hx _ hm
      · exact ih (by omega)
  exact hfold (depth + 1) le_rfl

def checkTranslatedCoset (exceptions : List DensePhaseTwo) (estimate : PhaseKey → ℕ)
    (depth : Nat) (word : List Turn) : Bool :=
  checkTranslatedBalls exceptions (phaseHitsThrough estimate (wordPosition word) depth)

theorem checkTranslatedCoset_sound {exceptions : List DensePhaseTwo} {radius depth : Nat}
    {estimate : PhaseKey → ℕ} {word : List Turn}
    (hball : checkPhaseTwoExcept radius exceptions = true)
    (hcover : checkTranslatedCoset exceptions estimate depth word = true)
    {g : PositionPerm} (hg : g ∈ cubeGroup)
    (hphase : phaseOne g = phaseOne (eval action word)) :
    SolvedBy (depth + radius) g := by
  apply solvedBy_of_coset_coverage (wordPosition word) _ hg hphase
  exact checkTranslatedBalls_sound hball (phaseHitsThrough_sound estimate _ depth) hcover

end Rubik.Cube.Odd.HTM
