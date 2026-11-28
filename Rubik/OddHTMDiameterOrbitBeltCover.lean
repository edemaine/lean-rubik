module

public import Rubik.OddHTMDiameterOrbitBeltData
import Mathlib.Tactic

/-! Check that every compatible triple of exceptional projections has a certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit.Belts

abbrev ExceptionalIndex := Fin 124

abbrev CertificateIndex := Fin 384

def key (b : Fin 3) (i : ExceptionalIndex) : Nat :=
  signatureKeys[b.val * 124 + i.val]'(by have := b.isLt; have := i.isLt; omega)

def thirdKey (i j : ExceptionalIndex) : Nat :=
  2 * (4095 - (key 0 i / 2 + key 1 j / 2)) + ((key 0 i + key 1 j) % 2)

def thirdCandidates (code : Nat) : List ExceptionalIndex :=
  thirdBuckets[code % 521]'(Nat.mod_lt _ (by decide))

def certRecord (t : CertificateIndex) : Nat := exceptionCertificates[t.val]

def certProjection (b : Fin 3) (t : CertificateIndex) : ExceptionalIndex :=
  Fin.ofNat 124 ((certRecord t >>> (7 * b.val)) % 128)

def certificateCandidates (i j k : ExceptionalIndex) : List CertificateIndex :=
  exceptionBuckets[(i.val * 131 ^ 2 + j.val * 131 + k.val) % 1021]'(Nat.mod_lt _ (by decide))

def checkTriple (i j k : ExceptionalIndex) : Bool :=
  (certificateCandidates i j k).any fun t =>
    certProjection 0 t == i && certProjection 1 t == j && certProjection 2 t == k

def checkPair (i j : ExceptionalIndex) : Bool :=
  let needed := thirdKey i j
  (thirdCandidates needed).all fun k => key 2 k != needed || checkTriple i j k

def checkFirst (i : ExceptionalIndex) : Bool :=
  (List.finRange 124).all (checkPair i)

set_option maxHeartbeats 0 in
private theorem thirdCovered (k : ExceptionalIndex) : k ∈ thirdCandidates (key 2 k) := by
  fin_cases k <;> decide +kernel

/-- The weight and orientation of a reachable edge permutation select a checked triple. -/
theorem certificate_of_keys {i j k : ExceptionalIndex}
    (checked : checkFirst i = true)
    (hweight : key 0 i / 2 + key 1 j / 2 + key 2 k / 2 = 4095)
    (hflip : (key 0 i + key 1 j + key 2 k) % 2 = 0) :
    ∃ t : CertificateIndex, certProjection 0 t = i ∧ certProjection 1 t = j ∧
      certProjection 2 t = k := by
  have hk : key 2 k = thirdKey i j := by unfold thirdKey; omega
  have hm : k ∈ thirdCandidates (thirdKey i j) := hk ▸ thirdCovered k
  have hpair := List.all_eq_true.mp checked j (List.mem_finRange j)
  have h := List.all_eq_true.mp hpair k hm
  simp only [hk, bne_self_eq_false, Bool.false_or] at h
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  exact ⟨t, ht.1.1, ht.1.2, ht.2⟩

end Rubik.Cube.Odd.HTM.DiameterOrbit.Belts
