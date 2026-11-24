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
