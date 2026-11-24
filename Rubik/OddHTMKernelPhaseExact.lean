module

public import Rubik.OddHTMKernelCubieActions
public import Rubik.OddHTMKernelPhaseOrder
import Mathlib.Tactic

/-! A phase-preserving position is determined by its upper and lower marks
and the images of two middle edges. Cubie parity rules out exchanging just
the remaining pair. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

private theorem cornerCode_sticker (e : CornerSticker) : cornerCode (cornerSticker e) = e := by
  obtain ⟨i, b⟩ := e
  fin_cases i <;> fin_cases b <;> decide +kernel

private theorem edgeCode_sticker (e : EdgeSticker) : edgeCode (edgeSticker e) = e := by
  obtain ⟨i, b⟩ := e
  fin_cases i <;> fin_cases b <;> decide +kernel

private theorem cornerSticker_injective : Function.Injective cornerSticker :=
  (show Function.LeftInverse cornerCode cornerSticker from cornerCode_sticker).injective

private theorem edgeSticker_injective : Function.Injective edgeSticker :=
  (show Function.LeftInverse edgeCode edgeSticker from edgeCode_sticker).injective

private theorem index_classified (i : Fin 54) :
    ((cornerStickers.any (fun e => cornerAddress e == i) ||
      edgeStickers.any (fun e => edgeAddress e == i)) ||
      decide (pieceArity (stickerAt i) = 1)) = true := by
  fin_cases i <;> decide +kernel

theorem sticker_classified (s : Sticker 0) :
    (∃ e, cornerSticker e = s) ∨ (∃ e, edgeSticker e = s) ∨ pieceArity s = 1 := by
  obtain ⟨i, rfl⟩ := stickerAt_surjective s
  have h := index_classified i
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (⟨e, _, he⟩ | ⟨e, _, he⟩) | hc
  · exact Or.inl ⟨e, (cornerAddress_agrees e).symm.trans (congrArg stickerAt he)⟩
  · exact Or.inr (Or.inl ⟨e, (edgeAddress_agrees e).symm.trans (congrArg stickerAt he)⟩)
  · exact Or.inr (Or.inr hc)

private theorem marked_nodup (arity : Nat) (label : Axis) :
    (markedStickers arity label).Nodup :=
  referenceStickers_nodup.filter _

def middleMarker (i : Fin 2) : Mark 2 .x :=
  let hi : i.val < (markedStickers 2 .x).length :=
    i.isLt.trans_le (by rw [marked_sizes.2.2]; decide)
  ⟨(markedStickers 2 .x)[i.val], List.getElem_mem hi⟩

theorem middleMarker_injective : Function.Injective middleMarker := by
  intro i j h
  apply Fin.ext
  exact (marked_nodup 2 .x).getElem_inj.mp (congrArg Subtype.val h)

private theorem corner_zero_marked (i : CornerIndex) :
    cornerSticker (i, 0) ∈ markedStickers 3 .y := by
  fin_cases i <;> decide +kernel

private theorem edge_zero_classified (i : EdgeIndex) :
    edgeSticker (i, 0) ∈ markedStickers 2 .y ∨
      edgeSticker (i, 0) = (middleMarker 0).val ∨
      edgeSticker (i, 0) = (middleMarker 1).val ∨ i = 5 ∨ i = 7 := by
  fin_cases i <;> decide +kernel

private theorem edge_zero_label (i : EdgeIndex) (b : EdgeOrientation) :
    phaseLabel (edgeSticker (i, b)) = phaseLabel (edgeSticker (i, 0)) → b = 0 := by
  have different (j : EdgeIndex) :
      (phaseLabel (edgeSticker (j, 1)) == phaseLabel (edgeSticker (j, 0))) = false := by
    fin_cases j <;> decide +kernel
  fin_cases b
  · intro _
    rfl
  · intro h
    have he := beq_iff_eq.mpr h
    change (phaseLabel (edgeSticker (i, 1)) == phaseLabel (edgeSticker (i, 0))) = true at he
    rw [different i] at he
    contradiction

theorem edge_perm_eq_one (p : Equiv.Perm EdgeIndex) {a b : EdgeIndex} (hab : a ≠ b)
    (hfix : ∀ i, i ≠ a → i ≠ b → p i = i) (hsgn : Equiv.Perm.sign p = 1) :
    p = 1 := by
  have hmem {i} (hi : i = a ∨ i = b) : p i = a ∨ p i = b := by
    by_contra! hn
    have he := p.injective (hfix (p i) hn.1 hn.2)
    rcases hi with h | h
    · exact hn.1 (he.trans h)
    · exact hn.2 (he.trans h)
  rcases hmem (i := a) (Or.inl rfl) with ha | ha
  · have hb : p b = b := (hmem (i := b) (Or.inr rfl)).resolve_left fun h =>
      hab (p.injective (ha.trans h.symm))
    apply Equiv.ext
    intro i
    change p i = i
    rcases eq_or_ne i a with rfl | hn
    · exact ha
    rcases eq_or_ne i b with rfl | hm
    · exact hb
    exact hfix i hn hm
  · have hb : p b = a := (hmem (i := b) (Or.inr rfl)).resolve_right fun h =>
      hab (p.injective (ha.trans h.symm))
    have he : p = Equiv.swap a b := by
      apply Equiv.ext
      intro i
      rcases eq_or_ne i a with rfl | hn
      · simpa only [Equiv.swap_apply_left] using ha
      rcases eq_or_ne i b with rfl | hm
      · simpa only [Equiv.swap_apply_right] using hb
      rw [Equiv.swap_apply_of_ne_of_ne hn hm, hfix i hn hm]
    rw [he, Equiv.Perm.sign_swap hab] at hsgn
    exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) hsgn)

theorem phaseMarkers_faithful (p : preservedPhase)
    (hc : ∀ s ∈ markedStickers 3 .y, p.val s = s)
    (he : ∀ s ∈ markedStickers 2 .y, p.val s = s)
    (hm : ∀ i, p.val (middleMarker i).val = (middleMarker i).val) : p = 1 := by
  obtain ⟨a⟩ := cubeGroup_cubies p.property.1
  have hcorner (i : CornerIndex) : a.corner.onSticker (i, 0) = (i, 0) :=
    cornerSticker_injective ((a.corner_agrees (i, 0)).trans (hc _ (corner_zero_marked i)))
  have hcp : a.corner.piece = 1 := Equiv.ext fun i => congrArg Prod.fst (hcorner i)
  have hct (i : CornerIndex) : a.corner.twist i = 0 := by
    simpa only [CornerAction.onSticker, zero_add] using congrArg Prod.snd (hcorner i)
  have hfix (i : EdgeIndex) (h5 : i ≠ 5) (h7 : i ≠ 7) :
      p.val (edgeSticker (i, 0)) = edgeSticker (i, 0) := by
    rcases edge_zero_classified i with h | h | h | h | h
    · exact he _ h
    · rw [h]; exact hm 0
    · rw [h]; exact hm 1
    · exact (h5 h).elim
    · exact (h7 h).elim
  have hep : a.edge.piece = 1 := by
    apply edge_perm_eq_one (a := 5) (b := 7) _ (by decide)
    · intro i h5 h7
      have hi := edgeSticker_injective ((a.edge_agrees (i, 0)).trans (hfix i h5 h7))
      exact congrArg Prod.fst hi
    · rw [← a.sign_eq, hcp, map_one]
  have hef (i : EdgeIndex) : a.edge.flip i = 0 := by
    apply edge_zero_label i
    have h := p.property.2 (edgeSticker (i, 0))
    rw [← a.edge_agrees (i, 0)] at h
    simpa only [EdgeAction.onSticker, hep, Equiv.Perm.one_apply, zero_add] using h
  apply Subtype.ext
  apply Equiv.ext
  intro s
  change p.val s = s
  rcases sticker_classified s with ⟨e, rfl⟩ | ⟨e, rfl⟩ | hs
  · rw [← a.corner_agrees]
    simp only [CornerAction.onSticker, hcp, Equiv.Perm.one_apply, hct, add_zero]
  · rw [← a.edge_agrees]
    simp only [EdgeAction.onSticker, hep, Equiv.Perm.one_apply, hef, add_zero]
  · exact a.center_fixed s hs

theorem marked_move {arity : Nat} {label : Axis} {s : Sticker 0}
    (p : preservedPhase) (hs : s ∈ markedStickers arity label) :
    p.val s ∈ markedStickers arity label := by
  obtain ⟨ha, hb⟩ := mark_mem_iff.mp hs
  exact mark_mem_iff.mpr
    ⟨(cubeGroup_le_arityStabilizer p.property.1 s).trans ha, (p.property.2 s).trans hb⟩

def markedPerm (p : preservedPhase) (arity : Nat) (label : Axis) : Equiv.Perm (Mark arity label) where
  toFun s := ⟨p.val s.val, marked_move p s.property⟩
  invFun s := ⟨p.val.symm s.val, marked_move p⁻¹ s.property⟩
  left_inv s := Subtype.ext (p.val.symm_apply_apply s.val)
  right_inv s := Subtype.ext (p.val.apply_symm_apply s.val)

def phaseCoordinates (p : preservedPhase) : PhaseCoordinates :=
  (markedPerm p 3 .y, markedPerm p 2 .y,
    ⟨fun i => markedPerm p 2 .x (middleMarker i),
      (markedPerm p 2 .x).injective.comp middleMarker_injective⟩)

theorem phaseCoordinates_injective : Function.Injective phaseCoordinates := by
  intro p q h
  have hc := congrArg Prod.fst h
  have he := congrArg (Prod.fst ∘ Prod.snd) h
  have hm := congrArg (Prod.snd ∘ Prod.snd) h
  have hfixed : q⁻¹ * p = 1 := by
    apply phaseMarkers_faithful
    · intro s hs
      have hv := congrArg (fun f : Equiv.Perm (Mark 3 .y) => (f ⟨s, hs⟩).val) hc
      change p.val s = q.val s at hv
      change q.val.symm (p.val s) = s
      rw [hv, Equiv.symm_apply_apply]
    · intro s hs
      have hv := congrArg (fun f : Equiv.Perm (Mark 2 .y) => (f ⟨s, hs⟩).val) he
      change p.val s = q.val s at hv
      change q.val.symm (p.val s) = s
      rw [hv, Equiv.symm_apply_apply]
    · intro i
      have hv := congrArg (fun f : Fin 2 ↪ Mark 2 .x => (f i).val) hm
      change p.val (middleMarker i).val = q.val (middleMarker i).val at hv
      change q.val.symm (p.val (middleMarker i).val) = (middleMarker i).val
      rw [hv, Equiv.symm_apply_apply]
  exact (inv_mul_eq_one.mp hfixed).symm

private theorem mark_card (arity : Nat) (label : Axis) :
    Nat.card (Mark arity label) = (markedStickers arity label).length := by
  rw [Nat.card_congr ((marked_nodup arity label).getEquiv _).symm, Nat.card_fin]

theorem phaseCoordinates_card : Nat.card PhaseCoordinates = 19508428800 := by
  classical
  have hc := (mark_card 3 .y).trans marked_sizes.1
  have he := (mark_card 2 .y).trans marked_sizes.2.1
  let letters : Mark 2 .x ≃ Fin 4 :=
    ((marked_nodup 2 .x).getEquiv _).symm.trans (finCongr marked_sizes.2.2)
  have hm : Nat.card (Fin 2 ↪ Mark 2 .x) = 12 := by
    rw [Nat.card_congr (Equiv.embeddingCongr (.refl _) letters), Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    decide
  unfold PhaseCoordinates
  rw [Nat.card_prod, Nat.card_prod, Nat.card_perm, Nat.card_perm, hc, he, hm]
  decide

theorem preservedPhase_order_le : Nat.card preservedPhase ≤ 19508428800 := by
  let _ : Finite PhaseCoordinates := Nat.finite_of_card_ne_zero (by rw [phaseCoordinates_card]; decide)
  rw [← phaseCoordinates_card]
  exact Nat.card_le_card_of_injective _ phaseCoordinates_injective

theorem phaseTwoGroup_eq : phaseTwoGroup = preservedPhase := by
  let _ : Finite PhaseCoordinates := Nat.finite_of_card_ne_zero (by rw [phaseCoordinates_card]; decide)
  have : Finite preservedPhase := Finite.of_injective _ phaseCoordinates_injective
  exact Subgroup.eq_of_le_of_card_ge phaseTwo_le_preservedPhase
    (preservedPhase_order_le.trans phaseTwoGroup_order_lower)

theorem phaseTwoGroup_order : Nat.card phaseTwoGroup = 19508428800 :=
  le_antisymm (phaseTwoGroup_eq.symm ▸ preservedPhase_order_le) phaseTwoGroup_order_lower

theorem phaseCoordinates_bijective : Function.Bijective phaseCoordinates := by
  classical
  let _ : Finite PhaseCoordinates := Nat.finite_of_card_ne_zero (by rw [phaseCoordinates_card]; decide)
  have : Finite preservedPhase := Finite.of_injective _ phaseCoordinates_injective
  let _ := Fintype.ofFinite preservedPhase
  let _ := Fintype.ofFinite PhaseCoordinates
  have h : Fintype.card preservedPhase = Fintype.card PhaseCoordinates := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← phaseTwoGroup_eq,
      phaseTwoGroup_order, phaseCoordinates_card]
  let e := Fintype.equivOfCardEq h
  exact ⟨phaseCoordinates_injective, (Finite.injective_iff_surjective_of_equiv e).mp phaseCoordinates_injective⟩

theorem phaseOne_eq_iff_phaseTwo {p q : PositionPerm} (hp : p ∈ cubeGroup) (hq : q ∈ cubeGroup) :
    phaseOne p = phaseOne q ↔ q⁻¹ * p ∈ phaseTwoGroup := by
  rw [phaseTwoGroup_eq, phaseOne_eq_iff]
  exact ⟨fun h => ⟨cubeGroup.mul_mem (cubeGroup.inv_mem hq) hp, h⟩, fun h => h.2⟩

end Rubik.Cube.Odd.HTM.WordCertificate
