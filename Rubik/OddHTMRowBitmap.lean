module

public import Rubik.OddHTMRowStorage
public import Rubik.OddHTMDenseBitmap
public import Rubik.NetworkColor
import Mathlib.Tactic

/-! The packed pull is sound because each pulled bit is the predecessor
under a face turn. A pull table is built from the inverse of that turn. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

def rowCoords (g : preservedPhase) : DensePhaseTwo :=
  densePhaseTwo (phaseCoordinates g)

def rowMarked (bytes : ByteArray) (q : DensePhaseTwo) : Bool :=
  (readRow bytes (rowIndex q.1.val q.2.1.val)).toNat.testBit q.2.2.val

def RowSound (p : PositionPerm) (k : Nat) (bytes : ByteArray) : Prop :=
  ∀ g : preservedPhase, rowMarked bytes (rowCoords g) = true → CosetHit p k g.val

theorem RowSound.mono {p : PositionPerm} {k l : Nat} {bytes : ByteArray}
    (h : RowSound p k bytes) (hkl : k ≤ l) : RowSound p l bytes :=
  fun g hm => let ⟨hs, hb⟩ := h g hm; ⟨hs, solvedBy_mono hb hkl⟩

def permuteRow (pull : Fin 12 → Fin 12) (bits : Nat) : UInt16 :=
  UInt16.ofNat (Network.pack fun i => bits.testBit (pull i).val).toNat

/-- Cache the move itself before multiplying it by each of the 8! coordinate
permutations. The cache retains both directions of the same permutation. -/
def cachePerm {n : Nat} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let forward := Vector.ofFn p
  let backward := Vector.ofFn p.symm
  { toFun := fun i => forward[i.val]
    invFun := fun i => backward[i.val]
    left_inv := by intro i; simp only [forward, backward, Vector.getElem_ofFn, Fin.eta,
      Equiv.symm_apply_apply]
    right_inv := by intro i; simp only [forward, backward, Vector.getElem_ofFn, Fin.eta,
      Equiv.apply_symm_apply] }

theorem cachePerm_eq {n : Nat} (p : Equiv.Perm (Fin n)) : cachePerm p = p := by
  apply Equiv.ext
  intro i
  simp only [cachePerm, Equiv.coe_fn_mk, Vector.getElem_ofFn, Fin.eta]

def rowPull (a : preservedPhase) : RowPull :=
  let undo := a⁻¹
  let corners := cachePerm (phaseCornerIndex.permCongr (markedPermutation undo 3 .y))
  let edges := cachePerm (phaseEdgeIndex.permCongr (markedPermutation undo 2 .y))
  let middle := Vector.ofFn (denseMiddleStep undo)
  let codec := permIndex 8
  ⟨Vector.ofFn fun c => (codec (corners * codec.symm c)).val * 40320,
    Vector.ofFn fun e => (codec (edges * codec.symm e)).val,
    Vector.ofFn fun m : Fin 4096 => permuteRow (fun i => middle[i.val]) m.val⟩

private theorem rank_mul_cache {A : Type} (e : A ≃ Fin 8) (a : Equiv.Perm A) (i : Fin 40320) :
    (permIndex 8) (cachePerm (e.permCongr a) * (permIndex 8).symm i) =
      (e.permCongr.trans (permIndex 8)) (a * ((e.permCongr.trans (permIndex 8)).symm i)) := by
  rw [cachePerm_eq]
  change _ = (permIndex 8) (e.permCongr (a * (e.permCongr).symm ((permIndex 8).symm i)))
  rw [Equiv.permCongr_mul, Equiv.apply_symm_apply]

theorem rowPull_formula (a : preservedPhase) : rowPull a =
    ⟨Vector.ofFn fun c => (denseCornerStep a⁻¹ c).val * 40320,
     Vector.ofFn fun e => (denseEdgeStep a⁻¹ e).val,
     Vector.ofFn fun m : Fin 4096 => permuteRow (denseMiddleStep a⁻¹) m.val⟩ := by
  simp only [rowPull, rank_mul_cache, denseCornerStep, cornerRankEquiv,
    denseEdgeStep, edgeRankEquiv, Vector.getElem_ofFn, Fin.eta]
  rfl

theorem permuteRow_bit (pull : Fin 12 → Fin 12) (bits : Nat) (i : Fin 12) :
    (permuteRow pull bits).toNat.testBit i.val = bits.testBit (pull i).val := by
  let packed := Network.pack (fun j => bits.testBit (pull j).val)
  have hb : packed.toNat < UInt16.size := packed.isLt.trans_le (by decide)
  unfold permuteRow
  rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hb]
  exact Network.getLsbD_pack _ i

theorem rowPull_bits (a : preservedPhase) (bits : UInt16) (i : Fin 12) :
    ((rowPull a).bits bits).toNat.testBit i.val =
      bits.toNat.testBit (denseMiddleStep a⁻¹ i).val := by
  have hb : (bits &&& (4095 : UInt16)).toNat < 4096 :=
    UInt16.and_lt_add_one (by decide : (4095 : UInt16) ≠ -1)
  let table := (rowPull a).mask
  change table[(bits &&& (4095 : UInt16)).toNat]!.toNat.testBit i.val = _
  rw [getElem!_pos table _ hb]
  simp only [table, rowPull_formula, Vector.getElem_ofFn, permuteRow_bit]
  rw [UInt16.toNat_and, Nat.testBit_and, show (4095 : UInt16).toNat = 2 ^ 12 - 1 by decide,
    Nat.testBit_two_pow_sub_one, decide_eq_true (denseMiddleStep a⁻¹ i).isLt, Bool.and_true]

theorem rowPull_predecessor (a g : preservedPhase) (bytes : ByteArray) :
    let q := rowCoords g
    ((rowPull a).bits (readRow bytes ((rowPull a).sourceRow q.1 q.2.1))).toNat.testBit q.2.2.val =
      rowMarked bytes (rowCoords (a⁻¹ * g)) := by
  dsimp only
  rw [rowPull_bits]
  simp only [rowMarked, RowPull.sourceRow, rowPull_formula, Vector.getElem_ofFn, Fin.eta]
  have h : denseStep a⁻¹ (rowCoords g) = rowCoords (a⁻¹ * g) := denseStep_correct _ _
  rw [← h]
  rfl

def phaseTwoRowPulls : List RowPull :=
  phaseTwoMoves.attach.map fun t => rowPull (phaseTwoTurn t.val t.property)

theorem phaseTwoRowPulls_spec {pull : RowPull} (hp : pull ∈ phaseTwoRowPulls) :
    ∃ (t : Turn) (ht : t ∈ phaseTwoMoves), pull = rowPull (phaseTwoTurn t ht) := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨t.val, t.property, rfl⟩

theorem gatherRows_sound {p : PositionPerm} {k : Nat} {bytes : ByteArray}
    (h : RowSound p k bytes) : RowSound p (k + 1) (gatherRows phaseTwoRowPulls bytes) := by
  intro g
  let q := rowCoords g
  unfold rowMarked
  rw [readRow_gatherRows]
  unfold gatherRow
  refine List.foldlRecOn (motive := fun bits : UInt16 =>
    bits.toNat.testBit q.2.2.val = true → CosetHit p (k + 1) g.val) _ _ ?_ ?_
  · exact h.mono (Nat.le_succ k) g
  · intro bits hbits pull hp
    split
    · exact hbits
    · intro hm
      rw [UInt16.toNat_or, Nat.testBit_or] at hm
      rcases Bool.or_eq_true_iff.mp hm with hold | hnew
      · exact hbits hold
      · obtain ⟨t, ht, rfl⟩ := phaseTwoRowPulls_spec hp
        let a := phaseTwoTurn t ht
        have hpred : rowMarked bytes (rowCoords (a⁻¹ * g)) = true :=
          (rowPull_predecessor a g bytes).symm.trans hnew
        have hh := cosetHit_prepass (h (a⁻¹ * g) hpred) ht
        change CosetHit p (k + 1) (a * (a⁻¹ * g)).val at hh
        rwa [mul_inv_cancel_left] at hh

theorem rowIndex_lt (c e : Fin 40320) : rowIndex c.val e.val < rowCount := by
  have hc := c.isLt
  have he := e.isLt
  unfold rowIndex rowCount
  omega

theorem rowIndex_inj {c e a b : Fin 40320}
    (h : rowIndex c.val e.val = rowIndex a.val b.val) : c = a ∧ e = b := by
  have hc := c.isLt
  have he := e.isLt
  have ha := a.isLt
  have hb := b.isLt
  unfold rowIndex at h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

def rowSingleton (q : DensePhaseTwo) : ByteArray :=
  singletonRows (rowIndex q.1.val q.2.1.val) (UInt16.ofNat (2 ^ q.2.2.val))

theorem rowMarked_rowSingleton {q r : DensePhaseTwo}
    (h : rowMarked (rowSingleton q) r = true) : r = q := by
  change (readRow (rowSingleton q) (rowIndex r.1.val r.2.1.val)).toNat.testBit r.2.2.val = true at h
  unfold rowSingleton at h
  rw [readRow_singletonRows _ _ ⟨_, rowIndex_lt r.1 r.2.1⟩] at h
  split at h
  · rename_i hix
    have hpow : 2 ^ q.2.2.val < UInt16.size :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (q.2.2.isLt.trans (by decide : 12 < 16))
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hpow, Nat.testBit_two_pow] at h
    obtain ⟨hc, he⟩ := rowIndex_inj hix
    exact Prod.ext hc (Prod.ext he (Fin.ext (of_decide_eq_true h).symm))
  · simp at h

theorem rowSingleton_sound (p : PositionPerm) (k : Nat) (g : preservedPhase)
    (h : CosetHit p k g.val) : RowSound p k (rowSingleton (rowCoords g)) := by
  intro a ha
  have he := rowMarked_rowSingleton ha
  have hEq : denseRank a = denseRank g := congrArg densePhaseIndex he
  exact denseRank_bijective.injective hEq ▸ h

def rowPasses (pulls : List RowPull) (initial : ByteArray) (n : Nat) : ByteArray :=
  n.fold (fun _ _ bytes => gatherRows pulls bytes) initial

theorem rowPasses_sound {p : PositionPerm} {k : Nat} {bytes : ByteArray}
    (h : RowSound p k bytes) (n : Nat) :
    RowSound p (k + n) (rowPasses phaseTwoRowPulls bytes n) := by
  induction n with
  | zero => simpa only [rowPasses, Nat.fold_zero, Nat.add_zero] using h
  | succ n ih => simpa only [rowPasses, Nat.fold_succ, Nat.add_assoc] using gatherRows_sound ih

theorem fullRows_coset {p : PositionPerm} {k : Nat} {bytes : ByteArray}
    (h : RowSound p k bytes) (hf : fullRows bytes = true) (g : preservedPhase) :
    CosetHit p k g.val := by
  apply h g
  unfold rowMarked
  rw [readRow_fullRows hf (rowIndex_lt _ _), show (4095 : UInt16).toNat = 2 ^ 12 - 1 by decide,
    Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (rowCoords g).2.2.isLt

end Rubik.Cube.Odd.HTM.CosetBitmap
