module

public import Rubik.Slotnet61LookaheadPacket
public import Rubik.Slotnet61LookaheadFrequency
import Mathlib.Tactic

/-! Identify each packet lane with a balanced coloring of the appropriate groups. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network PackedChoose

abbrev Colorings {n : Nat} (target : Fin n → Color) :=
  {q : Fin n → Color // Reorders target q}

def joinColorings {n m : Nat} {a : Fin n → Color} {b : Fin m → Color}
    (p : Colorings a × Colorings b) : Colorings (Fin.addCases a b) :=
  ⟨Fin.addCases p.1.val p.2.val, reorders_join p.1.property p.2.property⟩

def reorderColors {n : Nat} {target : Fin n → Color} (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Colorings target) where
  toFun q := ⟨q.val ∘ p, q.property.trans ⟨p, rfl⟩⟩
  invFun q := ⟨q.val ∘ p.symm, q.property.trans ⟨p.symm, rfl⟩⟩
  left_inv q := Subtype.ext (by funext i; simp)
  right_inv q := Subtype.ext (by funext i; simp)

noncomputable def orderedWires {n m : Nat} (x : Mask (n + m) n) : Fin (n + m) ≃ Fin n ⊕ Fin m :=
  x.wires.trans (Equiv.sumCongr (Equiv.refl _) (finCongr (by omega)))

noncomputable def orderedPerm {n m : Nat} (x : Mask (n + m) n) : Equiv.Perm (Fin (n + m)) :=
  (orderedWires x).trans finSumFinEquiv

theorem orderedWires_scatter {n m : Nat} (x : Mask (n + m) n) {α : Type}
    (l r : Nat → α) (i : Fin (n + m)) :
    (orderedWires x i).elim (fun j => l j.val) (fun j => r j.val) = x.scatter l r i := by
  rw [Mask.scatter_eq]
  unfold orderedWires
  simp only [Equiv.trans_apply]
  cases x.wires i <;> simp

theorem addCases_orderedPerm {n m : Nat} {α : Type} (x : Mask (n + m) n)
    (l : Fin n → α) (r : Fin m → α) (i : Fin (n + m)) :
    Fin.addCases l r (orderedPerm x i) = (orderedWires x i).elim l r := by
  unfold orderedPerm
  simp only [Equiv.trans_apply]
  cases orderedWires x i <;> simp

theorem orderedWires_flag {n m : Nat} (x : Mask (n + m) n) (i : Fin (n + m)) :
    ((orderedWires x i).elim (fun _ => true) (fun _ => false)) = x.asBitVec.getLsbD i.val := by
  rw [orderedWires_scatter x (fun _ => true) (fun _ => false) i, Mask.scatter, ← x.groupIndex_flag]
  cases (x.groupIndex i).1 <;> rfl

noncomputable def ordinalColoring {n m : Nat} {a : Fin n → Color} {b : Fin m → Color}
    (k : Fin ((n + m).choose n)) (p : Colorings a × Colorings b) :
    Colorings (Fin.addCases a b) :=
  reorderColors (orderedPerm (unrank _ _ k)) (joinColorings p)

theorem ordinalColoring_apply {n m : Nat} {a : Fin n → Color} {b : Fin m → Color}
    (k : Fin ((n + m).choose n)) (p : Colorings a × Colorings b) (i : Fin (n + m)) :
    (ordinalColoring k p).val i = (orderedWires (unrank _ _ k) i).elim p.1.val p.2.val :=
  addCases_orderedPerm _ _ _ _

theorem ordinalColoring_pack {n m : Nat} {a : Fin n → Color} {b : Fin m → Color}
    (flag : Color → Bool) (ha : ∀ i, flag (a i) = true) (hb : ∀ i, flag (b i) = false)
    (k : Fin ((n + m).choose n)) (p : Colorings a × Colorings b) :
    pack (flag ∘ (ordinalColoring k p).val) = (weightOrdinal _ _ k).val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let z : Fin (n + m) := ⟨i, hi⟩
  change (pack _).getLsbD z.val = _
  rw [getLsbD_pack, Function.comp_apply, ordinalColoring_apply,
    show (weightOrdinal _ _ k).val = unrankBits _ _ k.val from rfl, unrankBits_spec,
    ← orderedWires_flag (unrank _ _ k) z]
  obtain ⟨l, hl⟩ := p.1.property
  obtain ⟨r, hr⟩ := p.2.property
  cases orderedWires (unrank _ _ k) z <;> simp [hl, hr, ha, hb]

noncomputable def ordinalDomain {n m : Nat} {a : Fin n → Color} {b : Fin m → Color}
    (flag : Color → Bool) (ha : ∀ i, flag (a i) = true) (hb : ∀ i, flag (b i) = false)
    (weight : (pack (flag ∘ Fin.addCases a b)).cpop.toNat = n) :
    Fin ((n + m).choose n) × (Colorings a × Colorings b) ≃ Colorings (Fin.addCases a b) := by
  let f := fun p : Fin ((n + m).choose n) × (Colorings a × Colorings b) =>
    ordinalColoring p.1 p.2
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    have hk : p.1 = q.1 := (weightOrdinal _ _).injective (Subtype.ext (by
      rw [← ordinalColoring_pack flag ha hb p.1 p.2, ← ordinalColoring_pack flag ha hb q.1 q.2]
      exact congrArg (fun x : Colorings (Fin.addCases a b) => pack (flag ∘ x.val)) h))
    rcases p with ⟨x, p⟩
    rcases q with ⟨y, q⟩
    dsimp only at hk
    subst y
    apply Prod.ext (show x = x from rfl)
    have hp := (reorderColors (orderedPerm (unrank (n + m) n x))).injective h
    have hh := congrArg (fun c : Colorings (Fin.addCases a b) => groups n m Color c.val) hp
    change (groups n m Color) ((groups n m Color).symm (p.1.val, p.2.val)) =
      (groups n m Color) ((groups n m Color).symm (q.1.val, q.2.val)) at hh
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hh
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))
  · intro q
    let x : Cube.Slotnet61.WeightMask (n + m) n :=
      ⟨pack (flag ∘ q.val), (q.property.cpop_pack flag).trans weight⟩
    let k := (weightOrdinal _ _).symm x
    let p := orderedPerm (unrank _ _ k)
    let canonical := (reorderColors p).symm q
    have hflag : flag ∘ canonical.val = flag ∘ Fin.addCases a b := by
      have hq : flag ∘ q.val = (flag ∘ Fin.addCases a b) ∘ p := by
        apply pack_inj
        have he : (weightOrdinal _ _ k).val = pack (flag ∘ q.val) :=
          congrArg Subtype.val (Equiv.apply_symm_apply (weightOrdinal _ _) x)
        rw [← he, ← ordinalColoring_pack flag ha hb k
          (⟨a, ⟨Equiv.refl _, rfl⟩⟩, ⟨b, ⟨Equiv.refl _, rfl⟩⟩)]
        rfl
      funext i
      have hi := congrFun hq (p.symm i)
      change flag (q.val (p.symm i)) = flag (Fin.addCases a b i)
      change flag (q.val (p.symm i)) = flag (Fin.addCases a b (p (p.symm i))) at hi
      rwa [Equiv.apply_symm_apply] at hi
    let parts := splitFiber a b flag ha hb ⟨canonical, congrArg pack hflag⟩
    have hparts : joinColorings parts = canonical :=
      congrArg Subtype.val ((splitFiber a b flag ha hb).left_inv ⟨canonical, congrArg pack hflag⟩)
    refine ⟨(k, parts), ?_⟩
    change reorderColors p (joinColorings parts) = q
    rw [hparts, Equiv.apply_symm_apply]


theorem pair_values {a b : Color} (q : PairColoring a b) (i : Fin 8) :
    q.val i = a ∨ q.val i = b := by
  obtain ⟨p, hp⟩ := q.property
  rw [hp, Function.comp_apply]
  generalize p i = j
  fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem pair_apply {a b : Color} (h : a ≠ b) (q : PairColoring a b) (i : Fin 8) :
    q.val i = if (pairMask h q).val.getLsbD i.val then a else b := by
  change q.val i = if (pack (fun j => decide (q.val j = a))).getLsbD i.val then a else b
  rw [getLsbD_pack]
  rcases pair_values q i with he | he <;> simp [he, Ne.symm h]

theorem pairMask_bijective {a b : Color} (h : a ≠ b) : Function.Bijective (pairMask h) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by rw [pairColoring_card h, weightMask_card]; decide⟩
    intro p q hp
    apply Subtype.ext
    funext i
    rw [pair_apply h p i, pair_apply h q i, hp]

noncomputable def paletteOrdinal {a b : Color} (h : a ≠ b) : Fin paletteSize ≃ PairColoring a b :=
  (weightOrdinal 8 4).trans (Equiv.ofBijective (pairMask h) (pairMask_bijective h)).symm

theorem paletteOrdinal_apply {a b : Color} (h : a ≠ b) (j : Fin paletteSize) (i : Fin 8) :
    (paletteOrdinal h j).val i = if (paletteMask j.val).getLsbD i.val then a else b := by
  rw [pair_apply h]
  have he : pairMask h (paletteOrdinal h j) = weightOrdinal 8 4 j :=
    (Equiv.apply_symm_apply (Equiv.ofBijective (pairMask h) (pairMask_bijective h)) _)
  rw [he]
  rfl

abbrev FirstKey := Fin paletteSize × Fin firstPacketSize
abbrev SecondKey := Fin paletteSize × Fin secondPacketSize

theorem firstPacketSize_eq : firstPacketSize = (24 : Nat).choose 8 := by
  rw [Nat.choose_eq_fast_choose]
  decide

theorem coarseSecondSize_eq : coarseSecondSize = (16 : Nat).choose 8 := by
  rw [Nat.choose_eq_fast_choose]
  decide

noncomputable def firstDomain : FirstKey × RightColoring ≃ BalancedColoring :=
  ((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((finCongr firstPacketSize_eq).prodCongr
        ((paletteOrdinal (by decide : (0 : Color) ≠ 1)).prodCongr (Equiv.refl _))).trans
        (ordinalDomain firstFlag firstLeftFlag firstRightFlag (by decide))))

def secondLanes : Fin paletteSize × Fin coarseSecondSize ≃ Fin secondPacketSize := finProdFinEquiv

def reorderSecond : SecondKey ≃ Fin coarseSecondSize × (Fin paletteSize × Fin paletteSize) where
  toFun k := let p := secondLanes.symm k.2; (p.2, k.1, p.1)
  invFun k := (k.2.1, secondLanes (k.2.2, k.1))
  left_inv k := by simp
  right_inv k := by simp

noncomputable def secondDomain : SecondKey ≃ RightColoring :=
  reorderSecond.trans
    (((finCongr coarseSecondSize_eq).prodCongr ((paletteOrdinal (by decide : (2 : Color) ≠ 3)).prodCongr
      (paletteOrdinal (by decide : (4 : Color) ≠ 5)))).trans
        (ordinalDomain secondFlag secondLeftFlag secondRightFlag (by decide)))

theorem firstDomain_def (key : FirstKey) (q : RightColoring) :
    firstDomain (key, q) = ordinalColoring (key.2.cast firstPacketSize_eq)
      (paletteOrdinal (by decide : (0 : Color) ≠ 1) key.1, q) := rfl

theorem secondDomain_def (j z : Fin paletteSize) (x : Fin coarseSecondSize) :
    secondDomain (j, secondLanes (z, x)) = ordinalColoring (x.cast coarseSecondSize_eq)
      (paletteOrdinal (by decide : (2 : Color) ≠ 3) j,
       paletteOrdinal (by decide : (4 : Color) ≠ 5) z) := by
  let t := secondLanes.symm (secondLanes (z, x))
  change ordinalColoring (t.2.cast coarseSecondSize_eq)
    (paletteOrdinal (by decide : (2 : Color) ≠ 3) j,
      paletteOrdinal (by decide : (4 : Color) ≠ 5) t.1) = _
  have ht : t = (z, x) := Equiv.symm_apply_apply _ _
  rw [ht]

end Rubik.Cube.Slotnet61.Lookahead
