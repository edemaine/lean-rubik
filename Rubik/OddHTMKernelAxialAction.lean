module

public import Rubik.OddHTMKernelRoster
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! The axial symmetries act on valid phase-one keys. A selected canonical
key represents one orbit containing a selected edge pattern. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

def axialSubgroup : Subgroup PositionPerm where
  carrier := {s | s ∈ axialSymmetries}
  one_mem' := identity_mem_axialSymmetries
  mul_mem' := axialSymmetries_mul
  inv_mem' := axialSymmetries_inv

abbrev AxialSymmetry := ↥axialSubgroup

noncomputable instance : Fintype AxialSymmetry := by
  classical
  exact Fintype.subtype axialSymmetries.toFinset (fun _ => List.mem_toFinset)

set_option maxRecDepth 8192 in
theorem axialSymmetry_card : Fintype.card AxialSymmetry = 16 := by
  let code (p : PositionPerm) := referenceStickers.map fun s => stickerAddress (p s)
  have hs : (axialSymmetries.map code).Nodup := by
    dsimp only [code]
    decide +kernel
  classical
  have hn := List.Nodup.of_map code hs
  calc
    _ = axialSymmetries.toFinset.card := Fintype.card_of_subtype _ (fun _ => List.mem_toFinset)
    _ = axialSymmetries.length := List.toFinset_card_of_nodup hn
    _ = 16 := axialSymmetries_length

private theorem unpack_injective : Function.Injective ValidJobKey.unpack := by
  intro a b h
  refine Prod.ext (Subtype.ext (congrArg (fun k => k.1.1) h)) (Prod.ext ?_ ?_)
  · exact Subtype.ext (congrArg (fun k => k.1.2) h)
  · exact congrArg (fun k : CoverKey × TwistKey => k.2) h

private theorem jobKey_of_eval {u v : List Turn} (eq : eval action u = eval action v) :
    jobKey u = jobKey v := by
  simpa only [decodeJobKey_word] using congrArg (fun p => decodeJobKey (phaseOne p)) eq

private theorem axial_word (g : AxialSymmetry) (w : List Turn) :
    ∃ v : List Turn, eval action v = g.val⁻¹ * eval action w * g.val ∧
      jobKey v = axialJobKey g.val (jobKey w).1 (jobKey w).2 := by
  have hg : g.val ∈ axialSymmetries := g.property
  obtain ⟨v, _, h⟩ := word_conjugate (symmetries_inv (List.mem_of_mem_filter hg)) w
  rw [inv_inv] at h
  refine ⟨v, h, ?_⟩
  exact (axialJobKey_word g.val hg w v
    (congrArg EdgePattern.coverKey (reorientEdgePattern_word g.val (List.mem_of_mem_filter hg) w v h)) h).symm

theorem axial_valid (g : AxialSymmetry) (k : ValidJobKey) :
    ∃ l : ValidJobKey, l.unpack = axialJobKey g.val k.unpack.1 k.unpack.2 := by
  obtain ⟨w, hw⟩ := exists_word_of_jobKey k
  obtain ⟨v, _, hv⟩ := axial_word g w
  refine ⟨validWordKey v, ?_⟩
  rwa [validWordKey_unpack, ← hw]

noncomputable def transportKey (g : AxialSymmetry) (k : ValidJobKey) : ValidJobKey :=
  (axial_valid g k).choose

theorem transportKey_unpack (g : AxialSymmetry) (k : ValidJobKey) :
    (transportKey g k).unpack = axialJobKey g.val k.unpack.1 k.unpack.2 :=
  (axial_valid g k).choose_spec

private theorem transportKey_word (g : AxialSymmetry) (w : List Turn) :
    ∃ v : List Turn, eval action v = g.val⁻¹ * eval action w * g.val ∧
      transportKey g (validWordKey w) = validWordKey v := by
  obtain ⟨v, h, hv⟩ := axial_word g w
  refine ⟨v, h, unpack_injective ?_⟩
  rw [transportKey_unpack, validWordKey_unpack, validWordKey_unpack, hv]

private theorem transportKey_one (k : ValidJobKey) : transportKey 1 k = k := by
  obtain ⟨w, hw⟩ := exists_word_of_jobKey k
  have hk : validWordKey w = k := unpack_injective ((validWordKey_unpack w).trans hw)
  obtain ⟨v, h, hkey⟩ := transportKey_word 1 w
  rw [← hk, hkey]
  apply unpack_injective
  rw [validWordKey_unpack, validWordKey_unpack]
  exact jobKey_of_eval (by simpa using h)

private theorem transportKey_mul (a b : AxialSymmetry) (k : ValidJobKey) :
    transportKey (a * b) k = transportKey b (transportKey a k) := by
  obtain ⟨w, hw⟩ := exists_word_of_jobKey k
  have hk : validWordKey w = k := unpack_injective ((validWordKey_unpack w).trans hw)
  obtain ⟨v, hv, hkey⟩ := transportKey_word a w
  obtain ⟨u, hu, hkey'⟩ := transportKey_word b v
  obtain ⟨z, hz, hzkey⟩ := transportKey_word (a * b) w
  rw [← hk, hzkey, hkey, hkey']
  apply unpack_injective
  rw [validWordKey_unpack, validWordKey_unpack]
  apply jobKey_of_eval
  rw [hz, hu, hv]
  change (a.val * b.val)⁻¹ * eval action w * (a.val * b.val) =
    b.val⁻¹ * (a.val⁻¹ * eval action w * a.val) * b.val
  group

noncomputable instance : MulAction AxialSymmetry ValidJobKey where
  smul g k := transportKey g⁻¹ k
  one_smul k := by change transportKey (1 : AxialSymmetry)⁻¹ k = k; rw [inv_one, transportKey_one]
  mul_smul a b k := by
    change transportKey (a * b)⁻¹ k = transportKey a⁻¹ (transportKey b⁻¹ k)
    rw [mul_inv_rev, transportKey_mul]

def EdgeSelected (k : ValidJobKey) : Prop := selected k.unpack.1 = true

def EligibleKey := {k : ValidJobKey // ∃ g : AxialSymmetry, EdgeSelected (g • k)}

noncomputable instance : MulAction AxialSymmetry EligibleKey where
  smul g k := ⟨g • k.val, by
    obtain ⟨a, ha⟩ := k.property
    refine ⟨a * g⁻¹, ?_⟩
    rw [mul_smul, inv_smul_smul]
    exact ha⟩
  one_smul k := Subtype.ext (one_smul _ _)
  mul_smul a b k := Subtype.ext (mul_smul _ _ _)

instance : Finite EligibleKey :=
  Finite.of_injective (fun k : EligibleKey => k.val) Subtype.val_injective

abbrev CanonicalKey := {k : ValidJobKey // IsCanonical k.unpack}

noncomputable def canonicalEligible (k : CanonicalKey) : EligibleKey :=
  ⟨k.val, 1, by rw [one_smul]; exact k.property.1⟩

noncomputable def canonicalOrbit (k : CanonicalKey) : MulAction.orbitRel.Quotient AxialSymmetry EligibleKey :=
  Quotient.mk _ (canonicalEligible k)

set_option maxRecDepth 4000 in
private theorem canonical_min (k : CanonicalKey) (g : AxialSymmetry)
    (selected' : EdgeSelected (g • k.val)) :
    packedJobAddress k.val.unpack ≤ packedJobAddress (g • k.val).unpack := by
  change selected (transportKey g⁻¹ k.val).unpack.1 = true at selected'
  change _ ≤ packedJobAddress (transportKey g⁻¹ k.val).unpack
  rw [transportKey_unpack] at selected' ⊢
  exact k.property.2 _ (g⁻¹).property selected'

set_option maxRecDepth 4000 in
/-- The finite roster takes the least selected key in each eligible orbit. -/
theorem canonicalOrbit_bijective : Function.Bijective canonicalOrbit := by
  constructor
  · intro a b h
    have horbit : MulAction.orbitRel AxialSymmetry EligibleKey (canonicalEligible a) (canonicalEligible b) :=
      Quotient.exact h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp horbit)
    have hForward : g • b.val = a.val := congrArg (fun k : EligibleKey => k.val) hg
    have hBack : g⁻¹ • a.val = b.val := by rw [← hForward, inv_smul_smul]
    have ha : EdgeSelected a.val := a.property.1
    have hb : EdgeSelected b.val := b.property.1
    have hab := canonical_min a g⁻¹ (hBack.symm ▸ hb)
    have hba := canonical_min b g (hForward.symm ▸ ha)
    rw [hBack] at hab
    rw [hForward] at hba
    apply Subtype.ext
    apply ValidJobKey.rank_injective
    apply Fin.ext
    rw [ValidJobKey.rank_val, ValidJobKey.rank_val]
    exact le_antisymm hab hba
  · intro orbit
    refine Quotient.inductionOn orbit ?_
    intro p
    obtain ⟨g, hg⟩ := p.property
    let k := g • p.val
    obtain ⟨w, hw⟩ := exists_word_of_jobKey k
    have hwsel : selected (jobKey w).1 = true := by rw [hw]; exact hg
    obtain ⟨s, hs, v, hv, hvsel, hvmin⟩ :=
      exists_selected_job_minimum selected packedJobAddress w hwsel
    have hvCan : IsCanonical (validWordKey v).unpack := by
      rw [validWordKey_unpack]
      exact ⟨hvsel, hvmin⟩
    refine ⟨⟨validWordKey v, hvCan⟩, Quotient.sound (MulAction.orbitRel_apply.mpr ?_)⟩
    let a : AxialSymmetry := ⟨s, hs⟩
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨a⁻¹ * g, Subtype.ext ?_⟩
    change (a⁻¹ * g) • p.val = validWordKey v
    rw [mul_smul]
    change transportKey (a⁻¹)⁻¹ k = _
    rw [inv_inv]
    have hk : validWordKey w = k := unpack_injective ((validWordKey_unpack w).trans hw)
    obtain ⟨z, hz, hkey⟩ := transportKey_word a w
    rw [← hk, hkey]
    apply unpack_injective
    rw [validWordKey_unpack, validWordKey_unpack]
    exact jobKey_of_eval (hz.trans hv.symm)

/-- A count of fixed eligible keys for each symmetry suffices to count the
canonical cosets using only the edge phases and corner twists. -/
theorem canonicalJobs_card_mul_eq_sum :
    canonicalJobs.card * 16 =
      ∑ g : AxialSymmetry, Nat.card (MulAction.fixedBy EligibleKey g) := by
  classical
  let := fun g : AxialSymmetry => Fintype.ofFinite (MulAction.fixedBy EligibleKey g)
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient AxialSymmetry EligibleKey)
  let := Fintype.ofFinite CanonicalKey
  have hc : Fintype.card CanonicalKey = canonicalJobs.card := Fintype.card_of_subtype _ mem_canonicalJobs
  have he := Fintype.card_congr (Equiv.ofBijective canonicalOrbit canonicalOrbit_bijective)
  rw [← axialSymmetry_card, ← hc, he]
  simpa only [Nat.card_eq_fintype_card] using
    (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group AxialSymmetry EligibleKey).symm

abbrev ValidEdgeKey := ↥middleMasks.toFinset × ↥flipMasks.toFinset

def edgeOfJob (k : ValidJobKey) : ValidEdgeKey := (k.1, k.2.1)

def EdgeEligible (e : ValidEdgeKey) : Prop :=
  ∃ s : AxialSymmetry, selected ((axialPrepare (coverView s.val) e.1.val).key e.2.val) = true

def EdgeFixed (s : AxialSymmetry) (e : ValidEdgeKey) : Prop :=
  (axialPrepare (coverView s.val⁻¹) e.1.val).key e.2.val = (e.1.val, e.2.val)

def TwistFixed (s : AxialSymmetry) (b : TwistKey) : Prop :=
  (axialJobView s.val⁻¹).twist (extendTwists b) = b

theorem eligible_iff_edgeEligible (k : ValidJobKey) :
    (∃ g : AxialSymmetry, EdgeSelected (g • k)) ↔ EdgeEligible (edgeOfJob k) := by
  have h (g : AxialSymmetry) : EdgeSelected (g • k) ↔
      selected ((axialPrepare (coverView g.val⁻¹) k.1.val).key k.2.1.val) = true := by
    change selected (transportKey g⁻¹ k).unpack.1 = true ↔ _
    rw [transportKey_unpack]
    rfl
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, (h g).mp hg⟩
  · rintro ⟨g, hg⟩
    refine ⟨g⁻¹, (h g⁻¹).mpr ?_⟩
    change selected ((axialPrepare (coverView g.val⁻¹⁻¹) k.1.val).key k.2.1.val) = true
    rw [inv_inv]
    exact hg

theorem eligible_fixed_iff (k : EligibleKey) (g : AxialSymmetry) :
    k ∈ MulAction.fixedBy EligibleKey g ↔ EdgeFixed g (edgeOfJob k.val) ∧ TwistFixed g k.val.2.2 := by
  have raw : (g • k.val).unpack = k.val.unpack ↔
      EdgeFixed g (edgeOfJob k.val) ∧ TwistFixed g k.val.2.2 := by
    change (transportKey g⁻¹ k.val).unpack = k.val.unpack ↔ _
    rw [transportKey_unpack]
    simp only [axialJobKey, ValidJobKey.unpack, EdgeFixed, TwistFixed, edgeOfJob, Prod.mk.injEq]
    rfl
  constructor
  · intro he
    exact raw.mp (congrArg (fun k' : EligibleKey => k'.val.unpack) he)
  · intro he
    exact Subtype.ext (unpack_injective (raw.mpr he))

noncomputable def fixedKeysEquiv (g : AxialSymmetry) :
    ↥(MulAction.fixedBy EligibleKey g) ≃
      {e : ValidEdgeKey // EdgeEligible e ∧ EdgeFixed g e} × {t : TwistKey // TwistFixed g t} where
  toFun k := ⟨⟨edgeOfJob k.val.val, (eligible_iff_edgeEligible _).mp k.val.property,
    ((eligible_fixed_iff _ _).mp k.property).1⟩, ⟨k.val.val.2.2, ((eligible_fixed_iff _ _).mp k.property).2⟩⟩
  invFun p := by
    let k : ValidJobKey := (p.1.val.1, p.1.val.2, p.2.val)
    let q : EligibleKey := ⟨k, (eligible_iff_edgeEligible k).mpr p.1.property.1⟩
    exact ⟨q, (eligible_fixed_iff q g).mpr ⟨p.1.property.2, p.2.property⟩⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- Fixed keys split into independent edge and corner-twist counts. -/
theorem card_fixedKeys (g : AxialSymmetry) : Nat.card (MulAction.fixedBy EligibleKey g) =
    Nat.card {e : ValidEdgeKey // EdgeEligible e ∧ EdgeFixed g e} *
      Nat.card {t : TwistKey // TwistFixed g t} :=
  (Nat.card_congr (fixedKeysEquiv g)).trans (Nat.card_prod _ _)

end Rubik.Cube.Odd.HTM.KernelCover
