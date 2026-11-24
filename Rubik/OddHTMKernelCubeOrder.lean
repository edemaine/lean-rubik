module

public import Rubik.OddHTMKernelPhaseExact
public import Rubik.OddHTMKernelCubeOrderLower
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! Counting cubie coordinates using orientation sums and equal permutation signs. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

private theorem eq_of_prefix_and_sum {n : Nat} {A : Type} [AddCommGroup A]
    {f g : Fin (n + 1) → A} (hp : ∀ i : Fin n, f i.castSucc = g i.castSucc)
    (ht : (∑ i, f i) = ∑ i, g i) : f = g := by
  funext i
  refine Fin.lastCases ?_ hp i
  have hsum : (∑ i : Fin n, f i.castSucc) = ∑ i : Fin n, g i.castSucc :=
    Finset.sum_congr rfl (fun i _ => hp i)
  simp only [Fin.sum_univ_castSucc] at ht
  rw [hsum] at ht
  exact add_left_cancel ht

/-- Eight corner images, seven corner twists, ten edge images, and eleven edge flips. -/
abbrev CubeCoordinates :=
  (Equiv.Perm CornerIndex × (Fin 7 → CornerTwist)) ×
    ((Fin 10 ↪ EdgeIndex) × (Fin 11 → EdgeOrientation))

def CubieModel.coordinates {p : PositionPerm} (a : CubieModel p) : CubeCoordinates :=
  ((a.corner.piece, fun i => a.corner.twist i.castSucc),
    ((Fin.castLEEmb (by decide : 10 ≤ 12)).trans a.edge.piece.toEmbedding,
      fun i => a.edge.flip i.castSucc))

theorem CubieModel.eq_of_coordinates {p q : PositionPerm} {a : CubieModel p} {b : CubieModel q}
    (h : a.coordinates = b.coordinates) : p = q := by
  have hcp : a.corner.piece = b.corner.piece := congrArg (fun c : CubeCoordinates => c.1.1) h
  have hct : a.corner.twist = b.corner.twist :=
    eq_of_prefix_and_sum (congrFun (congrArg (fun c : CubeCoordinates => c.1.2) h))
      (a.corner.balanced.trans b.corner.balanced.symm)
  have hef : a.edge.flip = b.edge.flip :=
    eq_of_prefix_and_sum (congrFun (congrArg (fun c : CubeCoordinates => c.2.2) h))
      (a.edge.even.trans b.edge.even.symm)
  have hfirst (i : Fin 10) : a.edge.piece (Fin.castLE (by decide) i) =
      b.edge.piece (Fin.castLE (by decide) i) := congrArg (fun c : CubeCoordinates => c.2.1 i) h
  have hd : b.edge.piece⁻¹ * a.edge.piece = 1 := by
    apply edge_perm_eq_one (a := 10) (b := 11) _ (by decide)
    · intro i h10 h11
      have hn : i.val < 10 := by
        have hn10 : i.val ≠ 10 := fun he => h10 (Fin.ext he)
        have hn11 : i.val ≠ 11 := fun he => h11 (Fin.ext he)
        have := i.isLt
        omega
      have hi := hfirst ⟨i.val, hn⟩
      change a.edge.piece i = b.edge.piece i at hi
      change b.edge.piece.symm (a.edge.piece i) = i
      rw [hi, Equiv.symm_apply_apply]
    · have hs : Equiv.Perm.sign a.edge.piece = Equiv.Perm.sign b.edge.piece :=
        a.sign_eq.symm.trans ((congrArg Equiv.Perm.sign hcp).trans b.sign_eq)
      rw [map_mul, map_inv, hs, inv_mul_cancel]
  have hep : a.edge.piece = b.edge.piece := (inv_mul_eq_one.mp hd).symm
  apply Equiv.ext
  intro s
  rcases sticker_classified s with ⟨e, rfl⟩ | ⟨e, rfl⟩ | hs
  · rw [← a.corner_agrees, ← b.corner_agrees]
    simp only [CornerAction.onSticker, hcp, hct]
  · rw [← a.edge_agrees, ← b.edge_agrees]
    simp only [EdgeAction.onSticker, hep, hef]
  · exact (a.center_fixed s hs).trans (b.center_fixed s hs).symm

noncomputable def cubeCoordinates (p : cubeGroup) : CubeCoordinates :=
  (Classical.choice (cubeGroup_cubies p.property)).coordinates

theorem cubeCoordinates_injective : Function.Injective cubeCoordinates := by
  intro p q h
  exact Subtype.ext (CubieModel.eq_of_coordinates h)

private theorem perm_eq_of_prefix {n : Nat} {f g : Equiv.Perm (Fin (n + 1))}
    (hp : ∀ i : Fin n, f i.castSucc = g i.castSucc) : f = g := by
  apply Equiv.ext
  intro i
  refine Fin.lastCases ?_ hp i
  obtain ⟨j, hj⟩ := g.surjective (f (Fin.last n))
  revert hj
  refine Fin.lastCases (fun h => h.symm) ?_ j
  intro k h
  exact (Fin.castSucc_ne_last k (f.injective ((hp k).trans h))).elim

/-- Eighteen stickers determine whether a reachable position is solved. -/
theorem reachable_eq_one_of_markers {p : PositionPerm} (hp : p ∈ cubeGroup)
    (hc : ∀ i : Fin 7, p (cornerSticker (i.castSucc, 0)) = cornerSticker (i.castSucc, 0))
    (he : ∀ i : Fin 11, p (edgeSticker (i.castSucc, 0)) = edgeSticker (i.castSucc, 0)) :
    p = 1 := by
  obtain ⟨a⟩ := cubeGroup_cubies hp
  have hc' (i : Fin 7) : a.corner.onSticker (i.castSucc, 0) = (i.castSucc, 0) :=
    cornerSticker_injective ((a.corner_agrees _).trans (hc i))
  have he' (i : Fin 11) : a.edge.onSticker (i.castSucc, 0) = (i.castSucc, 0) :=
    edgeSticker_injective ((a.edge_agrees _).trans (he i))
  apply CubieModel.eq_of_coordinates (a := a) (b := CubieModel.one)
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact perm_eq_of_prefix (fun i => congrArg Prod.fst (hc' i))
  · funext i
    simpa only [CubieModel.coordinates, CubieModel.one, CornerAction.id,
      CornerAction.onSticker, zero_add] using congrArg Prod.snd (hc' i)
  · apply Function.Embedding.ext
    intro i
    exact congrArg Prod.fst (he' (Fin.castLE (by decide) i))
  · funext i
    simpa only [CubieModel.coordinates, CubieModel.one, EdgeAction.id,
      EdgeAction.onSticker, zero_add] using congrArg Prod.snd (he' i)

theorem cubeCoordinates_card : Nat.card CubeCoordinates = 43252003274489856000 := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp only [CubeCoordinates, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_embedding_eq, ZMod.card]
  decide

theorem cubeGroup_order : Nat.card cubeGroup = 43252003274489856000 := by
  have h := Nat.card_le_card_of_injective _ cubeCoordinates_injective
  rw [cubeCoordinates_card] at h
  exact le_antisymm h cubeGroup_order_lower

theorem phaseTwoIndex : (phaseTwoGroup.subgroupOf cubeGroup).index = 2217093120 := by
  have hle : phaseTwoGroup ≤ cubeGroup := fun _ h => (phaseTwo_le_preservedPhase h).1
  have h : Nat.card (phaseTwoGroup.subgroupOf cubeGroup) = 19508428800 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans phaseTwoGroup_order
  have : Finite (phaseTwoGroup.subgroupOf cubeGroup) :=
    Nat.finite_of_card_ne_zero (by rw [h]; decide)
  rw [Subgroup.index_eq_card_div, h, cubeGroup_order]

private def keyOfCoset : (cubeGroup ⧸ phaseTwoGroup.subgroupOf cubeGroup) →
    (Set.range fun p : cubeGroup => phaseOne p.val) :=
  Quotient.lift (fun p : cubeGroup => ⟨phaseOne p.val, p, rfl⟩) (by
    intro p q hpq
    have he := (QuotientGroup.leftRel_apply (s := phaseTwoGroup.subgroupOf cubeGroup)).mp hpq
    change p.val⁻¹ * q.val ∈ phaseTwoGroup at he
    exact Subtype.ext ((phaseOne_eq_iff_phaseTwo q.property p.property).mpr he).symm)

private theorem keyOfCoset_bijective : Function.Bijective keyOfCoset := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q hpq
    have he : phaseOne p.val = phaseOne q.val := congrArg Subtype.val hpq
    have hm := (phaseOne_eq_iff_phaseTwo q.property p.property).mp he.symm
    apply Quotient.sound
    exact (QuotientGroup.leftRel_apply (s := phaseTwoGroup.subgroupOf cubeGroup)).mpr hm
  · rintro ⟨key, p, rfl⟩
    exact ⟨Quotient.mk _ p, rfl⟩

theorem reachablePhaseKeys_card :
    Nat.card (Set.range fun p : cubeGroup => phaseOne p.val) = 2217093120 := by
  rw [← Nat.card_congr (Equiv.ofBijective keyOfCoset keyOfCoset_bijective),
    ← Subgroup.index_eq_card]
  exact phaseTwoIndex

end Rubik.Cube.Odd.HTM.WordCertificate
