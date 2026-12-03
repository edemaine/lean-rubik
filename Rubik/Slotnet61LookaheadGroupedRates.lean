module

public import Rubik.Slotnet61LookaheadFirstGoodGrouping
public import Rubik.Slotnet61LookaheadFirstGoodPolicy
import all Rubik.Slotnet61LookaheadFirstGoodPolicy
import all Rubik.Slotnet61LookaheadFirstGoodCensus
import Mathlib.Tactic

/-! Group the five paid tail-splitter rates and the two tail-finisher rates. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset Network TwoOptionNetwork

set_option maxRecDepth 4096

private theorem tailReference_ordinal (y : CoarseTail) :
    tailOrdinal (tailReference y) = y :=
  congrArg Prod.fst (Equiv.symm_apply_apply tailDomain _)

/-- A fixed permutation of the residual wires permutes the coarse masks
even when its action on the hidden palettes is discarded. -/
noncomputable def tailOrdinalPerm (p : Equiv.Perm (Fin 16)) : Equiv.Perm CoarseTail := by
  let f (p : Equiv.Perm (Fin 16)) (y : CoarseTail) :=
    tailOrdinal (permuteRight p (tailReference y))
  have cancel (p : Equiv.Perm (Fin 16)) (y : CoarseTail) : f p.symm (f p y) = y := by
    calc
      _ = tailOrdinal (permuteRight p.symm (permuteRight p (tailReference y))) :=
        (permuteRight_tailOrdinal_eq _ _ _).2 (tailReference_ordinal (f p y))
      _ = y := by
        change tailOrdinal ((permuteRight p).symm (permuteRight p (tailReference y))) = y
        rw [Equiv.symm_apply_apply, tailReference_ordinal]
  exact ⟨f p, f p.symm, cancel p, fun y => by simpa only [Equiv.symm_symm] using cancel p.symm y⟩

theorem tailOrdinalPerm_apply (p : Equiv.Perm (Fin 16)) (r : RightColoring) :
    tailOrdinalPerm p (tailOrdinal r) = tailOrdinal (permuteRight p r) :=
  (permuteRight_tailOrdinal_eq _ _ _).2 (tailReference_ordinal (tailOrdinal r))

/-- Fixing the first mask and first word fixes the first finisher's bad
palettes throughout the tail-mask fiber. -/
theorem CoarseProposal.first_bad_congr {k l : FirstGoodKey}
    (a : CoarseProposal k) (b : CoarseProposal l) (mask_eq : k.1 = l.1)
    (word_eq : a.first.word = b.first.word) :
    (a.badSets k).first = (b.badSets l).first := by
  ext j
  let p : FirstGoodPalettes := (j, zeroPalette, zeroPalette)
  have flags :
      isColor 0 ∘ (firstGoodDomain (k, p)).val = isColor 0 ∘ (firstGoodDomain (l, p)).val := by
    rw [firstGoodDomain_apply, firstGoodDomain_apply, firstDomain_def, firstDomain_def, mask_eq]
    apply ordinalColoring_flag_congr
    · rfl
    · rw [constantFlag_of_reorders (tailDomain (k.2, p.2)) _ (by decide),
        constantFlag_of_reorders (tailDomain (l.2, p.2)) _ (by decide)]
  have outputs :
      isColor 0 ∘ (a.lift k p).first.applyColors (firstGoodDomain (k, p)).val =
        isColor 0 ∘ (b.lift l p).first.applyColors (firstGoodDomain (l, p)).val := by
    simp only [Route.applyColors, CoarseProposal.lift_first_word, ← eval_flags, flags, word_eq]
  have finish_eq : firstFinisher (a.lift k p) = firstFinisher (b.lift l p) := by
    unfold firstFinisher
    apply congrArg (fun x : FourMask => (preferredFinisher 0 x).word)
    apply pairMask_eq_of_flag
    exact congrArg (fun f : Fin 24 → Bool => f ∘ Fin.castAdd 16) outputs
  change p.1 ∈ (a.badSets k).first ↔ p.1 ∈ (b.badSets l).first
  rw [firstFinisherBad_iff, firstFinisherBad_iff, finish_eq]

/-- The class and the two proposed bits determine the splitter envelope. -/
abbrev SplitterBucket := Fin 4 × Bool × Bool

/-- For a splitter stage, only the masses in sixteen buckets are needed.
The two tail overlaps never enter these masses. -/
theorem sum_splitter_by_overlap_class {X : Type*} [Fintype X] {n : Nat} (hn : n = 70)
    (weight : X → Nat) (tag : X → Fin 4) (a b : X → FinisherBadSets (Fin n) (Fin n) (Fin n))
    (first second : X → Bool)
    (ha : ∀ x, (a x).first.card = 6 ∧ (a x).left.card = 6 ∧ (a x).right.card = 6)
    (hb : ∀ x, (b x).first.card = 6 ∧ (b x).left.card = 6 ∧ (b x).right.card = 6)
    (hoverlap : ∀ x, ((a x).first ∩ (b x).first).card = 2 * (tag x).val) :
    (∑ x : X, weight x * splitterCensus (a x) (b x) (first x) (second x)) ≤
      ∑ g : SplitterBucket, (∑ x ∈ univ with (tag x, first x, second x) = g, weight x) *
        splitterFirstOverlapUpper g.2.1 g.2.2 (2 * g.1.val) := by
  subst n
  let bucket (x : X) : SplitterBucket := (tag x, first x, second x)
  let count (g : SplitterBucket) := splitterFirstOverlapUpper g.2.1 g.2.2 (2 * g.1.val)
  calc
    _ ≤ ∑ x : X, weight x * count (bucket x) := by
      apply sum_le_sum
      intro x _
      apply Nat.mul_le_mul_left
      simpa only [bucket, count, ← hoverlap x] using
        splitterCensus_le_firstOverlap (a x) (b x) (ha x) (hb x) (first x) (second x)
    _ = _ := by
      rw [← sum_fiberwise univ bucket (fun x => weight x * count (bucket x))]
      apply sum_congr rfl
      intro g _
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]

/-- The two finishers each need the weighted sum of their overlap sizes.
Their baseline depends only on the total input mass. -/
theorem sum_tailFinishers_by_overlap {X : Type*} [Fintype X] {n : Nat} (hn : n = 70)
    (weight : X → Nat) (a b : X → FinisherBadSets (Fin n) (Fin n) (Fin n))
    (ha : ∀ x, (a x).first.card = 6 ∧ (a x).left.card = 6 ∧ (a x).right.card = 6)
    (hb : ∀ x, (b x).first.card = 6 ∧ (b x).left.card = 6 ∧ (b x).right.card = 6) :
    (∑ x : X, weight x * (a x).count (b x) .leftFinisher) =
        4824 * (∑ x : X, weight x) +
          4096 * (∑ x : X, weight x * ((a x).left ∩ (b x).left).card) ∧
    (∑ x : X, weight x * (a x).count (b x) .rightFinisher) =
        4824 * (∑ x : X, weight x) +
          4096 * (∑ x : X, weight x * ((a x).right ∩ (b x).right).card) := by
  subst n
  have collect (overlap total : X → Nat) (size : ∀ x, overlap x ≤ 6)
      (h : ∀ x, total x = 29400 - (6 - overlap x) * 4096) :
      (∑ x : X, weight x * total x) =
        4824 * (∑ x : X, weight x) + 4096 * (∑ x : X, weight x * overlap x) := by
    have linear (x : X) : weight x * total x = 4824 * weight x + 4096 * (weight x * overlap x) := by
      have ht : 29400 - (6 - overlap x) * 4096 = 4824 + 4096 * overlap x := by
        have := size x
        omega
      rw [h, ht]
      ring
    simp_rw [linear, sum_add_distrib, mul_sum]
  exact ⟨collect _ _ (fun x => (card_le_card inter_subset_left).trans_eq (ha x).2.1)
    (fun x => leftFinisher_count _ _ (ha x) (hb x)),
    collect _ _ (fun x => (card_le_card inter_subset_left).trans_eq (ha x).2.2)
      (fun x => rightFinisher_count _ _ (ha x) (hb x))⟩

private theorem splitter_count_unweighted {X : Type*} [Fintype X] {n : Nat} (hn : n = 70)
    (tag : X → Fin 4) (a b : X → FinisherBadSets (Fin n) (Fin n) (Fin n))
    (first second : X → Bool)
    (ha : ∀ x, (a x).first.card = 6 ∧ (a x).left.card = 6 ∧ (a x).right.card = 6)
    (hb : ∀ x, (b x).first.card = 6 ∧ (b x).left.card = 6 ∧ (b x).right.card = 6)
    (hoverlap : ∀ x, ((a x).first ∩ (b x).first).card = 2 * (tag x).val) :
    (∑ x : X, splitterCensus (a x) (b x) (first x) (second x)) ≤
      ∑ g : SplitterBucket, (univ.filter (fun x => (tag x, first x, second x) = g)).card *
        splitterFirstOverlapUpper g.2.1 g.2.2 (2 * g.1.val) := by
  simpa only [Nat.one_mul, sum_const, nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using
    sum_splitter_by_overlap_class hn (fun _ => 1) tag a b first second ha hb hoverlap

private theorem tail_count_unweighted {X : Type*} [Fintype X] {n : Nat} (hn : n = 70)
    (a b : X → FinisherBadSets (Fin n) (Fin n) (Fin n))
    (ha : ∀ x, (a x).first.card = 6 ∧ (a x).left.card = 6 ∧ (a x).right.card = 6)
    (hb : ∀ x, (b x).first.card = 6 ∧ (b x).left.card = 6 ∧ (b x).right.card = 6) :
    (∑ x : X, (a x).count (b x) .leftFinisher) =
        4824 * Fintype.card X + 4096 * (∑ x : X, ((a x).left ∩ (b x).left).card) ∧
    (∑ x : X, (a x).count (b x) .rightFinisher) =
        4824 * Fintype.card X + 4096 * (∑ x : X, ((a x).right ∩ (b x).right).card) := by
  simpa only [Nat.one_mul, sum_const, card_univ, nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using
    sum_tailFinishers_by_overlap hn (fun _ => 1) a b ha hb

/-- Apply the grouped splitter bound to the sorting policy. -/
theorem coarseFirstGoodPolicy_tailSplitter_grouped
    (a b : (k : FirstGoodKey) → CoarseProposal k) (tag : FirstGoodKey → Fin 4)
    (hoverlap : ∀ k, (((a k).badSets k).first ∩ ((b k).badSets k).first).card = 2 * (tag k).val)
    (i : Fin 6) :
    let stage := FirstGoodStage.tailSplitter i
    let branch (w : (k : FirstGoodKey) → CoarseProposal k) (k : FirstGoodKey) :=
      (w k).second.word[i.val]?.getD false ^^ stage.flip
    (univ.filter (fun q => ((coarseFirstGoodPolicy a b).word q)[stage.index]?.getD false ^^
      stage.flip)).card ≤
      ∑ g : SplitterBucket,
        (univ.filter (fun k => (tag k, branch a k, branch b k) = g)).card *
          splitterFirstOverlapUpper g.2.1 g.2.2 (2 * g.1.val) := by
  dsimp only
  rw [coarseFirstGoodPolicy_count a b (.tailSplitter i)]
  have h (k : FirstGoodKey) :
      ((a k).badSets k).count ((b k).badSets k) ((a k).decision (b k) (.tailSplitter i)) =
        splitterCensus ((a k).badSets k) ((b k).badSets k)
          ((a k).second.word[i.val]?.getD false ^^ (FirstGoodStage.tailSplitter i).flip)
          ((b k).second.word[i.val]?.getD false ^^ (FirstGoodStage.tailSplitter i).flip) := rfl
  simp only [h]
  exact splitter_count_unweighted (n := paletteSize) rfl tag (fun k => (a k).badSets k)
    (fun k => (b k).badSets k) _ _ (fun k => (a k).badSets_sixEach k)
    (fun k => (b k).badSets_sixEach k) hoverlap

/-- Apply the two overlap sums to the tail finishers in the sorting policy. -/
theorem coarseFirstGoodPolicy_tailFinishers_grouped
    (a b : (k : FirstGoodKey) → CoarseProposal k) :
    let count (s : FirstGoodStage) := (univ.filter fun q =>
      ((coarseFirstGoodPolicy a b).word q)[s.index]?.getD false ^^ s.flip).card
    count (.finisher 1) = 4824 * Fintype.card FirstGoodKey +
        4096 * (∑ k : FirstGoodKey, (((a k).badSets k).left ∩ ((b k).badSets k).left).card) ∧
    count (.finisher 2) = 4824 * Fintype.card FirstGoodKey +
        4096 * (∑ k : FirstGoodKey, (((a k).badSets k).right ∩ ((b k).badSets k).right).card) := by
  have left (k : FirstGoodKey) :
      (a k).decision (b k) (.finisher 1) = .leftFinisher := rfl
  have right (k : FirstGoodKey) :
      (a k).decision (b k) (.finisher 2) = .rightFinisher := rfl
  dsimp only
  rw [coarseFirstGoodPolicy_count a b (.finisher 1), coarseFirstGoodPolicy_count a b (.finisher 2)]
  simp only [left, right]
  exact tail_count_unweighted (n := paletteSize) rfl (fun k => (a k).badSets k)
    (fun k => (b k).badSets k) (fun k => (a k).badSets_sixEach k) (fun k => (b k).badSets_sixEach k)

end Rubik.Cube.Slotnet61.Lookahead
