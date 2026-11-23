module

public import Rubik.Select
public import Rubik.WireEmbedding

/-! Combine masks for the phases of a selective permutation network. -/

@[expose] public section

namespace Rubik.Network

theorem runMask_map_action {S T : Type*} (stages : List (Equiv.Perm S)) (bits : List Bool) (q : S)
    (f : S → T) (lift : Equiv.Perm S → Equiv.Perm T)
    (hlift : ∀ p x, f (p x) = lift p (f x)) :
    f (runMask stages bits q) = runMask (stages.map lift) bits (f q) := by
  induction stages generalizing q bits with
  | nil => rfl
  | cons p ps ih =>
    change f (runMask ps (bits.drop 1) (if bits.headD false then p q else q)) =
      runMask (ps.map lift) (bits.drop 1)
        (if bits.headD false then lift p (f q) else f q)
    rw [ih]
    cases hb : bits.headD false
    · rfl
    · simp only [ite_true, hlift]

theorem runMask_onLeft {n m : ℕ} {C : Type*} (stages : List (Equiv.Perm (Fin n → C)))
    (bits : List Bool) (q : Fin n → C) (r : Fin m → C) :
    runMask (stages.map onLeft) bits (Fin.addCases q r) =
      Fin.addCases (runMask stages bits q) r :=
  (runMask_map_action stages bits q (fun q' => (groups n m C).symm (q', r)) onLeft
    (fun p q' => by simp [onLeft])).symm

theorem runMask_onRight {n m : ℕ} {C : Type*} (stages : List (Equiv.Perm (Fin m → C)))
    (bits : List Bool) (q : Fin n → C) (r : Fin m → C) :
    runMask (stages.map onRight) bits (Fin.addCases q r) =
      Fin.addCases q (runMask stages bits r) :=
  (runMask_map_action stages bits r (fun r' => (groups n m C).symm (q, r')) onRight
    (fun p r' => by simp [onRight])).symm

/-- Select the stages of the splitter from its binary projection, then
recurse independently on the two components of its output. -/
def splitMask {n m : ℕ} {C : Type*} (target : Fin (n + m) → C) (flag : C → Bool)
    (stages : List (List (Fin (n + m) × Fin (n + m))))
    (leftMask : (Fin n → C) → List Bool) (rightMask : (Fin m → C) → List Bool) :
    (Fin (n + m) → C) → List Bool :=
  let choose := binaryMask flag stages (pack (flag ∘ target))
  let network := colorNetwork stages
  fun q =>
    let bits := choose q
    let r := runMask network bits q
    bits ++ leftMask (r ∘ Fin.castAdd m) ++ rightMask (r ∘ Fin.natAdd n)

theorem splitMask_spec {n m : ℕ} {C : Type*} (left : Fin n → C) (right : Fin m → C)
    (flag : C → Bool) (hl : ∀ i, flag (left i) = true) (hr : ∀ i, flag (right i) = false)
    (split : List (List (Fin (n + m) × Fin (n + m))))
    (ls : List (Equiv.Perm (Fin n → C))) (rs : List (Equiv.Perm (Fin m → C)))
    (lm : (Fin n → C) → List Bool) (rm : (Fin m → C) → List Bool)
    (hcheck : ∀ x : BitVec (n + m),
      x.cpop.toNat = (pack (flag ∘ Fin.addCases left right)).cpop.toNat →
      CanSolve (bitNetwork split) (pack (flag ∘ Fin.addCases left right)) x)
    (hleft : ∀ q, Reorders left q → (lm q).length = ls.length ∧ runMask ls (lm q) q = left)
    (hright : ∀ q, Reorders right q → (rm q).length = rs.length ∧ runMask rs (rm q) q = right)
    (q : Fin (n + m) → C) (hq : Reorders (Fin.addCases left right) q) :
    let masks := splitMask (Fin.addCases left right) flag split lm rm q
    let net := colorNetwork split ++ ls.map onLeft ++ rs.map onRight
    masks.length = net.length ∧ runMask net masks q = Fin.addCases left right := by
  let target : Fin (n + m) → C := Fin.addCases left right
  let bits := binaryMask flag split (pack (flag ∘ target)) q
  let state := runMask (colorNetwork split) bits q
  obtain ⟨hlen, hrun⟩ := binaryMask_spec flag split _ q (hcheck _ (hq.cpop_pack flag))
  have hreorder := hq.trans (color_routing_reorders split (runMask_sublist _ bits q))
  have hflag : flag ∘ state = flag ∘ target :=
    funext fun i => (hrun i).trans (getLsbD_pack _ i)
  obtain ⟨hql, hqr⟩ := hreorder.restrict flag hl hr hflag
  let ql := state ∘ Fin.castAdd m
  let qr := state ∘ Fin.natAdd n
  obtain ⟨hll, hlr⟩ := hleft ql hql
  obtain ⟨hrl, hrr⟩ := hright qr hqr
  have hbits : bits.length = (colorNetwork (C := C) split).length :=
    hlen.trans (List.length_map _).symm
  have hstate : state = Fin.addCases ql qr :=
    (funext (Fin.addCases_castAdd_natAdd state)).symm
  refine ⟨?_, ?_⟩
  · change (bits ++ lm ql ++ rm qr).length =
      (colorNetwork split ++ ls.map onLeft ++ rs.map onRight).length
    simp only [List.length_append, List.length_map, hll, hrl, hbits]
  · change runMask (colorNetwork split ++ ls.map onLeft ++ rs.map onRight)
      (bits ++ lm ql ++ rm qr) q = target
    rw [List.append_assoc, List.append_assoc, runMask_append _ _ _ _ hbits,
      runMask_append _ _ _ _ (hll.trans (List.length_map _).symm)]
    change runMask (rs.map onRight) (rm qr)
      (runMask (ls.map onLeft) (lm ql) state) = target
    rw [hstate, runMask_onLeft, hlr, runMask_onRight, hrr]

end Rubik.Network
