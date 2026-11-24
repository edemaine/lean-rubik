module

public import Rubik.OddHTMRowBitmap
public import RubikKernel.RowMissing
import Mathlib.Tactic

/-! Exact complement membership for the packed phase-two bitmap. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

theorem mem_collectMissingEdges (bytes : ByteArray) (c : Fin 40320)
    (n : Nat) (hn : n ≤ 40320) (out : Array MissingRow) (r : MissingRow) :
    r ∈ collectMissingEdges bytes c n hn out ↔
      r ∈ out ∨ (r.corner = c ∧ r.edge.val < n ∧
        r.mask = missingRowMask bytes c r.edge ∧ r.mask ≠ 0) := by
  induction n with
  | zero => simp [collectMissingEdges]
  | succ n ih =>
    let edge : Fin 40320 := ⟨n, hn⟩
    let mask := missingRowMask bytes c edge
    let prev := collectMissingEdges bytes c n (by omega) out
    simp only [collectMissingEdges, Nat.fold_succ]
    change r ∈ (if mask == 0 then prev else prev.push ⟨c, edge, mask⟩) ↔ _
    have hprev := ih (Nat.le_of_succ_le hn)
    by_cases hm : mask = 0
    · simp only [hm, beq_self_eq_true, ↓reduceIte, prev, hprev]
      constructor
      · rintro (h | ⟨hc, he, hr, hnz⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hc, Nat.lt_succ_of_lt he, hr, hnz⟩
      · rintro (h | ⟨hc, he, hr, hnz⟩)
        · exact Or.inl h
        · apply Or.inr
          refine ⟨hc, ?_, hr, hnz⟩
          by_contra! h
          have heq : r.edge = edge := Fin.ext (by dsimp [edge]; omega)
          exact hnz (hr.trans (heq ▸ hm))
    · have htest : (mask == 0) = false := beq_eq_false_iff_ne.mpr hm
      simp only [htest, Bool.false_eq_true, ↓reduceIte, Array.mem_push, prev, hprev]
      constructor
      · rintro ((h | ⟨hc, he, hr, hnz⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨hc, Nat.lt_succ_of_lt he, hr, hnz⟩
        · subst r
          exact Or.inr ⟨rfl, Nat.lt_succ_self _, rfl, hm⟩
      · rintro (h | ⟨hc, he, hr, hnz⟩)
        · exact Or.inl (Or.inl h)
        · by_cases h : r.edge.val < n
          · exact Or.inl (Or.inr ⟨hc, h, hr, hnz⟩)
          · apply Or.inr
            have heq : r.edge = edge := Fin.ext (by dsimp [edge]; omega)
            cases r
            simp_all [mask]

theorem mem_collectMissingRows (bytes : ByteArray) (n : Nat)
    (hn : n ≤ 40320) (r : MissingRow) :
    r ∈ collectMissingRows bytes n hn ↔ r.corner.val < n ∧
      r.mask = missingRowMask bytes r.corner r.edge ∧ r.mask ≠ 0 := by
  induction n with
  | zero => simp [collectMissingRows]
  | succ n ih =>
    let c : Fin 40320 := ⟨n, hn⟩
    simp only [collectMissingRows, Nat.fold_succ]
    change r ∈ collectMissingEdges bytes c 40320 le_rfl
      (collectMissingRows bytes n (by omega)) ↔ _
    rw [mem_collectMissingEdges, ih]
    constructor
    · rintro (⟨hc, hr, hnz⟩ | ⟨hc, _, hr, hnz⟩)
      · exact ⟨Nat.lt_succ_of_lt hc, hr, hnz⟩
      · exact ⟨by rw [hc]; exact Nat.lt_succ_self _, hc ▸ hr, hnz⟩
    · rintro ⟨hc, hr, hnz⟩
      by_cases h : r.corner.val < n
      · exact Or.inl ⟨h, hr, hnz⟩
      · have he : r.corner = c := Fin.ext (by dsimp [c]; omega)
        exact Or.inr ⟨he, r.edge.isLt, he ▸ hr, hnz⟩

theorem mem_missingRows (bytes : ByteArray) (r : MissingRow) :
    r ∈ missingRows bytes ↔ r.mask = missingRowMask bytes r.corner r.edge ∧ r.mask ≠ 0 := by
  rw [missingRows, mem_collectMissingRows, and_iff_right r.corner.isLt]

theorem missingRowMask_bit (bytes : ByteArray) (c e : Fin 40320) (m : Fin 12) :
    (missingRowMask bytes c e).toNat.testBit m.val = !rowMarked bytes (c, e, m) := by
  unfold missingRowMask rowMarked
  simp only [UInt16.toNat_and, UInt16.toNat_xor, Nat.testBit_and, Nat.testBit_xor,
    show (4095 : UInt16).toNat = 2 ^ 12 - 1 by decide,
    Nat.testBit_two_pow_sub_one, decide_eq_true m.isLt, Bool.and_true]
  cases (readRow bytes (rowIndex c.val e.val)).toNat.testBit m.val <;> rfl

theorem exists_missingRow_of_unmarked (bytes : ByteArray) (q : DensePhaseTwo)
    (hq : rowMarked bytes q = false) :
    ∃ r ∈ missingRows bytes, r.corner = q.1 ∧ r.edge = q.2.1 ∧
      r.mask.toNat.testBit q.2.2.val = true := by
  rcases q with ⟨c, e, m⟩
  let r : MissingRow := ⟨c, e, missingRowMask bytes c e⟩
  have hbit : r.mask.toNat.testBit m.val = true := by
    change (missingRowMask bytes c e).toNat.testBit m.val = true
    rw [missingRowMask_bit, hq, Bool.not_false]
  refine ⟨r, (mem_missingRows bytes r).mpr ⟨rfl, ?_⟩, rfl, rfl, hbit⟩
  intro hzero
  rw [hzero] at hbit
  simp at hbit

def PackedRowMember (q : DensePhaseTwo) (rows : Array MissingRow) : Prop :=
  ∃ r ∈ rows, r.corner = q.1 ∧ r.edge = q.2.1 ∧ r.mask.toNat.testBit q.2.2.val = true

theorem packedRowMember_missingRows (bytes : ByteArray) (q : DensePhaseTwo) :
    PackedRowMember q (missingRows bytes) ↔ rowMarked bytes q = false := by
  constructor
  · rintro ⟨r, hr, hc, he, hbit⟩
    rw [(mem_missingRows bytes r).mp hr |>.1, hc, he, missingRowMask_bit, Prod.eta] at hbit
    cases h : rowMarked bytes q <;> simp_all
  · exact exists_missingRow_of_unmarked bytes q

theorem subtractRow_bit (layer : ByteArray) (shift : preservedPhase) (r : MissingRow) (m : Fin 12) :
    (subtractRow layer (rowPull shift⁻¹) r).mask.toNat.testBit m.val =
      (r.mask.toNat.testBit m.val && !rowMarked layer (denseStep shift (r.corner, r.edge, m))) := by
  have hinj := densePhaseTwo.surjective.comp phaseCoordinates_bijective.2
  obtain ⟨g, hg⟩ := hinj (r.corner, r.edge, m)
  change rowCoords g = _ at hg
  have hp := rowPull_predecessor shift⁻¹ g layer
  simp only [inv_inv] at hp
  rw [show rowCoords (shift * g) = denseStep shift (rowCoords g) from (denseStep_correct _ _).symm,
    hg] at hp
  unfold subtractRow
  simp only [UInt16.toNat_and, UInt16.toNat_xor, Nat.testBit_and, Nat.testBit_xor,
    show (4095 : UInt16).toNat = 2 ^ 12 - 1 by decide,
    Nat.testBit_two_pow_sub_one, decide_eq_true m.isLt]
  change (_ && (((rowPull shift⁻¹).bits
    (readRow layer ((rowPull shift⁻¹).sourceRow r.corner r.edge))).toNat.testBit m.val ^^ true)) = _
  rw [hp]
  cases rowMarked layer (denseStep shift (r.corner, r.edge, m)) <;> rfl

theorem packedRowMember_subtractRows {layer : ByteArray} {shift : preservedPhase}
    {rows : Array MissingRow} {q : DensePhaseTwo} :
    PackedRowMember q (subtractRows layer (rowPull shift⁻¹) rows) ↔
      PackedRowMember q rows ∧ rowMarked layer (denseStep shift q) = false := by
  rcases q with ⟨c, e, m⟩
  constructor
  · rintro ⟨result, hresult, hc, he, hm⟩
    unfold subtractRows at hresult
    obtain ⟨r, hr, hsome⟩ := Array.mem_filterMap.mp hresult
    dsimp only at hsome
    split at hsome
    · contradiction
    · have h := Option.some.inj hsome
      subst result
      change r.corner = c at hc
      change r.edge = e at he
      change (subtractRow layer (rowPull shift⁻¹) r).mask.toNat.testBit m.val = true at hm
      rw [subtractRow_bit, hc, he, Bool.and_eq_true] at hm
      refine ⟨⟨r, hr, hc, he, hm.1⟩, ?_⟩
      cases h : rowMarked layer (denseStep shift (c, e, m)) <;> simp_all
  · rintro ⟨⟨r, hr, hc, he, hm⟩, hmiss⟩
    let result := subtractRow layer (rowPull shift⁻¹) r
    have hbit : result.mask.toNat.testBit m.val = true := by
      change r.corner = c at hc
      change r.edge = e at he
      simpa only [result, subtractRow_bit, hc, he, hmiss, Bool.not_false, Bool.and_true] using hm
    have hnz : result.mask ≠ 0 := by
      intro hzero
      simp [hzero] at hbit
    refine ⟨result, Array.mem_filterMap.mpr ⟨r, hr, ?_⟩, hc, he, hbit⟩
    change (if result.mask == 0 then none else some result) = some result
    simp only [show (result.mask == 0) = false from beq_eq_false_iff_ne.mpr hnz,
      Bool.false_eq_true, ↓reduceIte]

theorem residualRowsCovered_sound {checks : List (ByteArray × preservedPhase)}
    {rows : Array MissingRow}
    (h : residualRowsCovered (checks.map fun (layer, shift) => (layer, rowPull shift⁻¹)) rows = true)
    {q : DensePhaseTwo} (hq : PackedRowMember q rows) :
    ∃ check ∈ checks, rowMarked check.1 (denseStep check.2 q) = true := by
  by_contra! hmiss
  obtain ⟨r, hr, hc, he, hbit⟩ := hq
  let step (r : MissingRow) (check : ByteArray × RowPull) :=
    if r.mask == 0 then r else subtractRow check.1 check.2 r
  let prepared := checks.map fun (layer, shift) => (layer, rowPull shift⁻¹)
  let valid (a : MissingRow) := a.corner = q.1 ∧ a.edge = q.2.1 ∧
    a.mask.toNat.testBit q.2.2.val = true
  have hp : valid (prepared.foldl step r) := by
    apply List.foldlRecOn (motive := valid)
    · exact ⟨hc, he, hbit⟩
    · intro prior hprior check hcheck
      obtain ⟨⟨layer, shift⟩, hpair, rfl⟩ := List.mem_map.mp hcheck
      change valid (if prior.mask == 0 then prior else subtractRow layer (rowPull shift⁻¹) prior)
      split
      · exact hprior
      · obtain ⟨hc', he', hb⟩ := hprior
        refine ⟨hc', he', ?_⟩
        have hm : rowMarked layer (denseStep shift q) = false := by
          cases hh : rowMarked layer (denseStep shift q) with
          | false => rfl
          | true => exact (hmiss (layer, shift) hpair hh).elim
        rw [subtractRow_bit, hc', he', Prod.eta, hm, Bool.not_false, Bool.and_true]
        exact hb
  have hzero : (prepared.foldl step r).mask = 0 :=
    beq_iff_eq.mp (Array.all_eq_true_iff_forall_mem.mp h r hr)
  have hfalse := hp.2.2
  rw [hzero] at hfalse
  simp at hfalse

end Rubik.Cube.Odd.HTM.CosetBitmap
