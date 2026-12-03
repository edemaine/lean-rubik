module

public import Rubik.Slotnet61LookaheadGroupedRates

/-! Normalize all eligible proposals in a cut to the coordinates of one
proposal. The selection may depend on the coarse mask. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

/-- Each nomination transports the coarse mask and the palettes. Projecting
the full transport gives precisely the coarse transport. -/
structure AtlasTransport (I Y P : Type*) where
  coarse : I → Equiv.Perm Y
  full : I → Equiv.Perm (Y × P)
  project : ∀ i z, (full i z).1 = coarse i z.1

namespace AtlasTransport

variable {I Y P : Type*} (t : AtlasTransport I Y P)

/-- Express every nomination in the output coordinates of `anchor`. -/
def relativeTo (anchor : I) : AtlasTransport I Y P where
  coarse i := (t.coarse anchor).symm.trans (t.coarse i)
  full i := (t.full anchor).symm.trans (t.full i)
  project i z := by
    change (t.full i ((t.full anchor).symm z)).1 =
      t.coarse i ((t.coarse anchor).symm z.1)
    rw [t.project]
    congr 1
    apply (t.coarse anchor).injective
    rw [Equiv.apply_symm_apply, ← t.project, Equiv.apply_symm_apply]

/-- Tally an observation of the two nominations chosen from coarse scores.
The observer can also see the two transported palettes. -/
def census {S M : Type*} [Fintype Y] [Fintype P] [AddCommMonoid M]
    (score : I → Y → S) (select : (I → S) → I × I)
    (observe : I × I → (Y × P) → (Y × P) → M) : M :=
  ∑ z : Y × P,
    let pair := select (fun i => score i (t.coarse i z.1))
    observe pair (t.full pair.1 z) (t.full pair.2 z)

/-- Both the selected splitter bits and the simultaneous bad palettes can be
counted in relative coordinates. The choice rule and its tie breaking are
preserved pointwise under the change of coordinates. -/
theorem census_relativeTo {S M : Type*} [Fintype Y] [Fintype P] [AddCommMonoid M]
    (score : I → Y → S) (select : (I → S) → I × I)
    (observe : I × I → (Y × P) → (Y × P) → M) (anchor : I) :
    t.census score select observe = (t.relativeTo anchor).census score select observe := by
  unfold census
  refine Fintype.sum_equiv (t.full anchor) _ _ fun z => ?_
  simp only [relativeTo, Equiv.trans_apply, Equiv.symm_apply_apply, t.project]

/-- A splitter bucket can be tallied using only coarse masks. -/
theorem splitterMass_relativeTo {S : Type*} [Fintype Y]
    (score : I → Y → S) (select : (I → S) → I × I)
    (bucket : I × I → Y → Y → Bool) (anchor : I) :
    let mass (u : AtlasTransport I Y P) := (Finset.univ.filter fun y =>
      let pair := select (fun i => score i (u.coarse i y))
      bucket pair (u.coarse pair.1 y) (u.coarse pair.2 y)).card
    mass t = mass (t.relativeTo anchor) := by
  dsimp only
  simp only [Finset.card_filter]
  exact Fintype.sum_equiv (t.coarse anchor) _ _ fun y => by
    simp only [relativeTo, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Count the overlap on every coarse mask, with the pair chosen on that
mask. The same bad-palette test is used at the two outputs. -/
theorem overlapMass_relativeTo {S : Type*} [Fintype Y] [Fintype P]
    (score : I → Y → S) (select : (I → S) → I × I)
    (bad : Y × P → Bool) (anchor : I) :
    let mass (u : AtlasTransport I Y P) :=
      ∑ y : Y, (Finset.univ.filter fun p : P =>
        let pair := select (fun i => score i (u.coarse i y))
        bad (u.full pair.1 (y, p)) && bad (u.full pair.2 (y, p))).card
    mass t = mass (t.relativeTo anchor) := by
  let observe (_ : I × I) (a b : Y × P) : Nat := if bad a && bad b then 1 else 0
  have expand (u : AtlasTransport I Y P) :
      u.census score select observe =
        ∑ y : Y, (Finset.univ.filter fun p : P =>
          let pair := select (fun i => score i (u.coarse i y))
          bad (u.full pair.1 (y, p)) && bad (u.full pair.2 (y, p))).card := by
    unfold census
    rw [Fintype.sum_prod_type]
    simp only [observe, Finset.card_filter]
  dsimp only
  rw [← expand t, ← expand (t.relativeTo anchor)]
  exact t.census_relativeTo score select observe anchor

/-- Use the same relative census for every cut that has the same table of
relative transports, scores and selection rule. The weights can include the
number of original first masks reaching the cut. -/
theorem sum_census_by_relative_class {X G S M : Type*} [Fintype X] [DecidableEq G]
    [Fintype Y] [Fintype P] [AddCommMonoid M]
    (weight : X → Nat) (transport : X → AtlasTransport I Y P) (anchor : X → I)
    (classify : X → G) (relative : G → AtlasTransport I Y P)
    (localScore : X → I → Y → S) (score : G → I → Y → S)
    (localSelect : X → (I → S) → I × I) (select : G → (I → S) → I × I)
    (observe : I × I → (Y × P) → (Y × P) → M)
    (htransport : ∀ x, (transport x).relativeTo (anchor x) = relative (classify x))
    (hscore : ∀ x, localScore x = score (classify x))
    (hselect : ∀ x, localSelect x = select (classify x)) :
    (∑ x, weight x • (transport x).census (localScore x) (localSelect x) observe) =
      ∑ g ∈ Finset.univ.image classify, (∑ x ∈ Finset.univ with classify x = g, weight x) •
        (relative g).census (score g) (select g) observe := by
  have normalize (x : X) :
      (transport x).census (localScore x) (localSelect x) observe =
        (relative (classify x)).census (score (classify x)) (select (classify x)) observe := by
    rw [census_relativeTo _ _ _ _ (anchor x), htransport, hscore, hselect]
  simp_rw [normalize]
  rw [← Finset.sum_fiberwise_of_maps_to (g := classify) (t := Finset.univ.image classify)
    (fun x hx => Finset.mem_image_of_mem classify hx)]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]

end AtlasTransport

/-- The coarse and full reindexings used by the two-finalist policy are
induced by the same permutation of its sixteen tail wires. -/
noncomputable def wireAtlasTransport {I : Type*} (wire : I → Equiv.Perm (Fin 16)) :
    AtlasTransport I CoarseTail TailPalettes where
  coarse i := tailOrdinalPerm (wire i)
  full i := tailDomain.trans ((permuteRight (wire i)).trans tailDomain.symm)
  project i z := by
    have hz : tailOrdinal (tailDomain z) = z.1 :=
      congrArg Prod.fst (Equiv.symm_apply_apply tailDomain z)
    change tailOrdinal (permuteRight (wire i) (tailDomain z)) = _
    rw [← tailOrdinalPerm_apply, hz]

end Rubik.Cube.Slotnet61.Lookahead
