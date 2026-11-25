module

public import Rubik.Physical72
public meta import Rubik.Physical61Data
public meta import Rubik.ExceptionalBatch
public meta import Rubik.Network
import Rubik.NetworkBitmap
import Rubik.Permnet62Witnesses
import Rubik.TernaryWitness
import Mathlib.Tactic

/-! The 62-stage schedule of Appendix E, including its rotated second triple. -/

@[expose] public section

namespace Rubik.Cube

open Network Filter

/-- Number the two triples consecutively, first U/F/B and then D/R/L. -/
def wireOrder62 : Equiv.Perm (Fin 24) where
  toFun := ![0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19,
    20, 21, 22, 23, 12, 13, 14, 15, 4, 5, 6, 7]
  invFun := ![0, 1, 2, 3, 20, 21, 22, 23, 4, 5, 6, 7,
    16, 17, 18, 19, 8, 9, 10, 11, 12, 13, 14, 15]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

-- Tables E.1 and E.2. The swaps encode the printed cycles in application
-- order, expressed in the consecutive numbering of wireOrder62.
def split62 : List String × List (List (Fin 24 × Fin 24)) :=
  (["2R B2 3U B2 2R' B2 3U' B2",
    "B' D2 F2 2R F2 R' 3D' F2 2R' F2 R 2U' R' 3D R 2U D2 B",
    "B' F' U 2F U' 3L U 2F' U' B2 2U B2 3L' B2 2U' B2 F B",
    "L R U2 F2 2U F2 3R U2 F2 2U' F2 2B' U2 3R' U2 2B R' L'",
    "L F2 2B D' 3L' D F2 2B' 2D F2 D' 3L D F2 2D' L'",
    "B2 D2 D 2R' D' 3B D R2 2R 2U R2 D' 3B' R2 2U' R2 D2 B2",
    "R F B2 2L' D' 3R' D 2L B2 2D' B2 D' 3R D B2 2D F' R'",
    "L' F U' 2L B2 3D B2 2L' R2 2B R2 B2 3D' R2 2B' R2 B2 U F' L",
    "R U L2 2F L2 3D' L2 2F' L2 B 2U' B' 3D B 2U B' U' R'",
    "B D U2 2F U2 3L U2 2F' U2 B 2R' B' 3L' B 2R B' D' B'",
    "L2 B D R F2 2B L' 3U' L F2 2B' 2L F2 L' 3U L F2 2L' R' D' B' L2",
    "L B' D' U2 2B' D' 3L' D 2B F 2R2 F' D' 3L D F 2R2 F' U2 D B L'",
    "L2 B D' F U L 2U L' 3F L 2U' L' D2 2L' D2 3F' D2 2L D2 U' F' D B' L2",
    "L' D 2B2 2L' D' R' 3F' R D 2L 2B2 D' R' 3F R L",
    "L2 R U' B2 2U B2 3L D B2 2U' 2B B2 D' 3L' D 2B' D' U R' L2",
    "L F' U2 B2 2R B2 3U' B2 2R' B2 3U U2 F L'",
    "B' F2 3R U2 2B' U2 3R' U2 2B U2 F2 B",
    "R' F' 2D L2 3B L2 2D' L2 3B' L2 F R",
    "F' U' 3U L2 2B L2 3U' L2 2B' L2 U F",
    "L U2 3L' B2 2U B2 3L B2 2U' B2 U2 L'",
    "U' L2 3B L2 2D L2 3B' L2 2D' U",
    "L2 2D F2 3L' F2 2D' F2 3L F2 L2",
    "L' B2 3B' L2 2D L2 3B L2 2D' L2 B2 L",
    "3U L 2D' L' 3U' L 2D L'",
    "L F 3U' B2 2R' B2 3U B2 2R B2 F' L'",
    "L' B2 2L' B2 3D B2 2L B2 3D' L"],
   [[(1, 11), (1, 21), (5, 17), (5, 13)],
    [(1, 16), (1, 15), (1, 7), (1, 4), (1, 8), (1, 23)],
    [(0, 5), (0, 19), (0, 11), (0, 20), (0, 12), (0, 16)],
    [(0, 23), (0, 14), (0, 19), (22, 6), (22, 16), (22, 8)],
    [(0, 21), (0, 13), (0, 6), (0, 17), (0, 10), (0, 18)],
    [(1, 10), (1, 13), (1, 18), (1, 9), (1, 20), (1, 4)],
    [(2, 5), (2, 11), (2, 10), (2, 22), (2, 15), (2, 17)],
    [(0, 19), (0, 15), (0, 20), (1, 9), (1, 14), (1, 6)],
    [(1, 18), (1, 19), (1, 23), (1, 7), (1, 12), (1, 11)],
    [(0, 12), (0, 15), (0, 4), (0, 19), (0, 9), (0, 21)],
    [(3, 20), (3, 7), (3, 13), (3, 8), (3, 14), (3, 16)],
    [(2, 8), (2, 3), (2, 11), (2, 14), (2, 4), (2, 22)],
    [(2, 11), (2, 14), (2, 8), (2, 16), (2, 6), (2, 20)],
    [(0, 20), (0, 7), (0, 3), (0, 17), (0, 13), (0, 23)],
    [(1, 19), (1, 4), (1, 16), (1, 10), (1, 12), (1, 22)],
    [(3, 9), (3, 17), (20, 13), (20, 6)],
    [(2, 23), (2, 4), (17, 9), (17, 14)],
    [(1, 10), (1, 22), (7, 19), (7, 15)],
    [(1, 6), (1, 21), (17, 14), (17, 9)],
    [(2, 10), (2, 23), (4, 16), (4, 12)],
    [(2, 22), (2, 10), (6, 15), (6, 18)],
    [(0, 18), (0, 10), (20, 6), (20, 12)],
    [(1, 18), (1, 6), (21, 8), (21, 15)],
    [(21, 6), (21, 5)],
    [(1, 20), (1, 4), (17, 9), (17, 13)],
    [(3, 11), (3, 19), (20, 15), (20, 7)]])

def left62 : List String × List (List (Fin 12 × Fin 12)) :=
  (["B2 2R2 B' D' 3L2 D B 2R' B' D' 3L2 D B 2R' B2",
    "F U' 2B2 3R D U 2L D' U' 3R' D U 2L' D' U' 2B2 U F'",
    "B F' 2L D' 3R2 D 2L' F 2L2 F' D' 3R2 D F 2L2 B'",
    "F2 U F 2F2 D 2R2 D' F' 3L2 F D 2R2 D' F' 3L2 2F2 U' F2",
    "F2 U 2R F 2R2 F' D' 3L2 D F 2R2 F' D' 3L2 D 2R' U' F2",
    "F' B' 2B2 3R D U 2L D' U' 3R' D U 2L' D' U' 2B2 B F",
    "B U' 2L' D' B' 3R2 B D 2L' D' B' 3R2 B D 2L2 U B'",
    "F 2R' F' U' 3L U F 2R F' U' 3L' U",
    "F' 3L' U 2R U' 3L U 2R' U' F",
    "F 2R2 F' 3L2 F 2R2 F' 3L2",
    "2L U' 3R' U 2L' U' 3R U",
    "U 2L' U' 3R U 2L U' 3R'",
    "3L U 2R' U' 3L' U 2R U'",
    "F' 3R2 F 2L2 F' 3R2 F 2L2",
    "2L' U' 3R U 2L U' 3R' U",
    "2R' U' 3L U 2R U' 3L' U",
    "F' 3L F 2R2 F' 3L' F 2R2",
    "3R B 2L2 B' 3R' B 2L2 B'"],
   [[(0, 4), (0, 5), (0, 1), (0, 9)],
    [(1, 6), (1, 8), (3, 9), (3, 5)],
    [(2, 4), (2, 3), (7, 8), (7, 11)],
    [(0, 1), (0, 3), (6, 10), (6, 11)],
    [(0, 6), (0, 10), (3, 7), (3, 11)],
    [(0, 4), (0, 9), (2, 10), (2, 7)],
    [(0, 7), (0, 6), (0, 3), (0, 8)],
    [(1, 4), (10, 11)],
    [(0, 6), (0, 5)],
    [(4, 10), (4, 11)],
    [(3, 8), (3, 9)],
    [(2, 6), (2, 7)],
    [(0, 11), (0, 10)],
    [(7, 9), (7, 8)],
    [(3, 6), (3, 7)],
    [(1, 10), (1, 11)],
    [(0, 5), (0, 11)],
    [(2, 8), (2, 7)]])

def right62Swaps : List (List (Fin 12 × Fin 12)) :=
   [[(3, 6), (3, 7), (3, 0), (3, 11)],
    [(0, 4), (0, 10), (2, 11), (2, 7)],
    [(1, 6), (1, 2), (5, 10), (5, 9)],
    [(3, 0), (3, 2), (4, 8), (4, 9)],
    [(3, 4), (3, 8), (2, 5), (2, 9)],
    [(3, 6), (3, 11), (1, 8), (1, 5)],
    [(3, 5), (3, 4), (3, 2), (3, 10)],
    [(0, 6), (8, 9)],
    [(3, 4), (3, 7)],
    [(6, 8), (6, 9)],
    [(2, 10), (2, 11)],
    [(1, 4), (1, 5)],
    [(3, 9), (3, 8)],
    [(5, 11), (5, 10)],
    [(2, 4), (2, 5)],
    [(0, 8), (0, 9)],
    [(3, 7), (3, 9)],
    [(1, 10), (1, 5)]]


def physical62Templates : List StageTemplate :=
  let packedSplit62 := [
    unpackReferenceWord 8 0x5b05ad58c589,
    unpackReferenceWord 18 0x117183467a8352d5359d42545e8,
    unpackReferenceWord 18 0x1025aa5b15865a4b003642009a8,
    unpackReferenceWord 18 0x967292cd2b94a9448f5065120c1,
    unpackReferenceWord 16 0x96f50536950bb94171a4a501,
    unpackReferenceWord 18 0x59756a574a55189545429b455d6,
    unpackReferenceWord 18 0x9e62d614fa56bd61c5ce9ad6083,
    unpackReferenceWord 20 0x6601656e575595295ad64561e40a5,
    unpackReferenceWord 18 0x9e4a06111a2a113b13d53213003,
    unpackReferenceWord 18 0xa29a09131a2d112b12352212144,
    unpackReferenceWord 22 0x4e8a67ad404c9541ee501c252940c5113,
    unpackReferenceWord 22 0x94415299b08536999b08a171a6e4a9a01,
    unpackReferenceWord 24 0x4e81669171d7c97ad796a04e9460400a9113,
    unpackReferenceWord 16 0x433a7a5c1c50f29e9adc165,
    unpackReferenceWord 20 0x4e7029b85c6958aa9614d5865a40d3,
    unpackReferenceWord 14 0x94248c5ad5b0589592981,
    unpackReferenceWord 12 0x11448a4b34ae48f528,
    unpackReferenceWord 12 0xc24f44ef4d04cb9a7,
    unpackReferenceWord 12 0x804ee4f04ca4cc926,
    unpackReferenceWord 12 0x9525aa58d5865b1481,
    unpackReferenceWord 10 0x2f4f44cb4d04e4,
    unpackReferenceWord 10 0x4d4354bd4c542d3,
    unpackReferenceWord 12 0x564ef4d04cb4f45a5,
    unpackReferenceWord 8 0x94b07096f04c,
    unpackReferenceWord 12 0x96658958c5ad5b0081,
    unpackReferenceWord 10 0x755875915ab5a5
  ]
  let packedLeft62 := [
    unpackReferenceWord 15 0x16b4415fa68b4415fa686d6,
    unpackReferenceWord 18 0x980724a6b005ce4a470053dc902,
    unpackReferenceWord 16 0xa190858699990ab161a47984,
    unpackReferenceWord 18 0x52469f9a96c509f9a96c5682014,
    unpackReferenceWord 18 0x524b457e999b0857e999b089014,
    unpackReferenceWord 18 0x84724a6b005ce4a470053dca26,
    unpackReferenceWord 17 0x28019144868a6b144868a6b904,
    unpackReferenceWord 12 0x3192624200d926b42,
    unpackReferenceWord 10 0xa4b40364240c66,
    unpackReferenceWord 8 0x7e66c27e66c2,
    unpackReferenceWord 8 0xf92b033907,
    unpackReferenceWord 8 0xce41c03e4ac0,
    unpackReferenceWord 8 0x90903192d00d,
    unpackReferenceWord 8 0x642866642866,
    unpackReferenceWord 8 0x3390700f92b,
    unpackReferenceWord 8 0x3190900d92d,
    unpackReferenceWord 8 0x6c2c666c2366,
    unpackReferenceWord 8 0xa19133a1910f
  ]
  stageTemplatesOfWords wireOrder62 #[0, 1, 2, 3, 4, 5] packedSplit62 split62.2 ++
  stageTemplatesOfWords (wireOrder62 ∘ Fin.castAdd 12) #[0, 1, 2, 3, 4, 5] packedLeft62 left62.2 ++
  stageTemplatesOfWords (wireOrder62 ∘ Fin.natAdd 12) #[5, 4, 3, 2, 1, 0] packedLeft62 right62Swaps

theorem physical62_length : physical62Templates.length = 62 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem physical62_index_checks (i : Fin physical62Templates.length) :
    let t := physical62Templates[i]
    t.check = true ∧ checkQuiet t.word = true ∧ t.word.length ≤ 40 := by
  fin_cases i <;> decide +kernel

theorem physical62_checks :
    physical62Templates.all StageTemplate.check = true ∧
    physical62Templates.all (fun t => checkQuiet t.word) = true ∧
    physical62Templates.all (fun t => t.word.length ≤ 40) = true :=
  physicalChecks_from_indices physical62_index_checks

def permnet62Swaps : List (List (Fin 24 × Fin 24)) :=
  split62.2 ++ left62.2.map (liftSwaps (Fin.castAdd 12)) ++ right62Swaps.map (liftSwaps (Fin.natAdd 12))

private theorem physical62_swaps : physical62Templates.map StageTemplate.swaps =
    permnet62Swaps.map (liftSwaps wireOrder62) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem permnet62_binary (x : BitVec 24) (hx : x.cpop.toNat = 12) :
    CanSolve (bitNetwork split62.2) (4095 : BitVec 24) x := by
  apply canSolve_of_bitmap_eq ?_ hx
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem permnet62TernaryWitnessMasks :
    keysBitmap (permnet62LeftTernaryWitnesses.toList.flatten.map (fun r => BitVec.ofNat 12 r.1)) =
      weightBitmap 12 4 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem permnet62TernaryWitnessBatch (i : Fin 33) :
    (permnet62LeftTernaryWitnesses[i].all
      (verifyTernaryRow left62.2 (15, 240) 4 70)) = true := by
  fin_cases i <;> decide +kernel

private theorem permnet62_ternary
    (x y : BitVec 12) (hx : x.cpop.toNat = 4) (hy : y.cpop.toNat = 4) (hxy : x &&& y = 0) :
    CanSolve (pairNetwork left62.2) ((15 : BitVec 12), (240 : BitVec 12)) (x, y) :=
  ternaryWitnessGroups_correct left62.2 (15, 240) 4 4 70
    permnet62LeftTernaryWitnesses permnet62TernaryWitnessMasks
    permnet62TernaryWitnessBatch x y hx hy hxy

-- The right schedule relabels wires within each face of the left schedule.
private def right62Order : Equiv.Perm (Fin 12) where
  toFun := ![3, 0, 1, 2, 6, 7, 4, 5, 10, 11, 8, 9]
  invFun := ![1, 2, 3, 0, 6, 7, 4, 5, 10, 11, 8, 9]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def wireSignature (p : Equiv.Perm (Fin 12)) : List (Fin 12) :=
  (List.finRange 12).map p

private theorem wireSignature_injective : Function.Injective wireSignature := by
  intro a b h
  apply Equiv.ext
  intro i
  have hi : i.val < (List.finRange 12).length := by simp
  have he : (List.finRange 12)[i.val]? = some i := by
    rw [List.getElem?_eq_getElem hi, List.getElem_finRange]
    congr
  have hc := congrArg (fun xs : List (Fin 12) => xs[i.val]?) h
  simpa only [wireSignature, List.getElem?_map, he, Option.map_some, Option.some.injEq] using hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem right62_wireSignature :
    (right62Swaps.map wirePermutation).map wireSignature =
      ((left62.2.map (liftSwaps right62Order)).map wirePermutation).map wireSignature := by
  decide +kernel

private theorem colorNetwork_of_wires {n : Nat} {C : Type*}
    (stages : List (List (Fin n × Fin n))) :
    colorNetwork (C := C) stages =
      (stages.map wirePermutation).map (fun p => Equiv.arrowCongr p (Equiv.refl C)) := by
  simp only [colorNetwork, List.map_map]
  apply congrArg (fun f => stages.map f)
  funext word
  apply Equiv.ext
  intro q
  exact colorSwap_word word q

private theorem right62_colorNetwork {C : Type*} :
    colorNetwork (C := C) right62Swaps =
      colorNetwork (left62.2.map (liftSwaps right62Order)) := by
  simp only [colorNetwork_of_wires, wireSignature_injective.list_map right62_wireSignature]

private theorem right62_sorts_of_left
    (hleft : ∀ q, Reorders (tripleTarget 5 3 1) q →
      CanSolve (colorNetwork left62.2) (tripleTarget 5 3 1) q)
    (q : Fin 12 → Color) (hq : Reorders (tripleTarget 5 3 1) q) :
    CanSolve (colorNetwork right62Swaps) (tripleTarget 5 3 1) q := by
  have hqr : Reorders (tripleTarget 5 3 1) (q ∘ right62Order) := by
    obtain ⟨p, rfl⟩ := hq
    exact ⟨right62Order.trans p, rfl⟩
  have h := (hleft _ hqr).relabelWires right62Order
  have ht : tripleTarget 5 3 1 ∘ right62Order.symm = tripleTarget 5 3 1 := by
    funext i
    fin_cases i <;> rfl
  have hq' : (q ∘ right62Order) ∘ right62Order.symm = q := by
    funext i
    exact congrArg q (right62Order.apply_symm_apply i)
  rw [← right62_colorNetwork, ht, hq'] at h
  exact h

def permnet62Target : Fin 24 → Color :=
  Fin.addCases (motive := fun _ => Color) (tripleTarget 0 2 4) (tripleTarget 5 3 1)

private theorem permnet62_sorts (q : Fin 24 → Color) (hq : Reorders permnet62Target q) :
    CanSolve (colorNetwork permnet62Swaps) permnet62Target q := by
  let flag := fun c : Color => decide (c.val % 2 = 0)
  have hl : ∀ i : Fin 12, flag (tripleTarget 0 2 4 i) = true := by
    intro i
    fin_cases i <;> decide
  have hr : ∀ i : Fin 12, flag (tripleTarget 5 3 1 i) = false := by
    intro i
    fin_cases i <;> decide
  have hb : ∀ x : BitVec 24,
      x.cpop.toNat = (pack (flag ∘ permnet62Target)).cpop.toNat →
      CanSolve (bitNetwork split62.2) (pack (flag ∘ permnet62Target)) x := by
    unfold permnet62Target
    rw [(pack_partition _ _ flag hl hr).trans (by decide : _ = (4095 : BitVec 24))]
    exact permnet62_binary
  have append (a b : List (List (Fin 24 × Fin 24))) :
      colorNetwork (C := Color) (a ++ b) = colorNetwork a ++ colorNetwork b := List.map_append
  rw [permnet62Swaps, append, append, colorNetwork_onLeft, colorNetwork_onRight]
  exact sort_of_split _ _ flag hl hr split62.2 _ _ hb
    (tripleNetwork_correct _ permnet62_ternary 0 2 4
      (by decide) (by decide) (by decide))
    (right62_sorts_of_left (tripleNetwork_correct _ permnet62_ternary 5 3 1
      (by decide) (by decide) (by decide))) q hq

theorem physical62_sorts (q : Fin 24 → Color) (hq : Reorders orbitTarget q) :
    CanSolve (colorNetwork (physical62Templates.map StageTemplate.swaps)) orbitTarget q := by
  have ht : orbitTarget ∘ wireOrder62 = permnet62Target := by
    funext i
    fin_cases i <;> rfl
  have hq' : Reorders permnet62Target (q ∘ wireOrder62) := by
    obtain ⟨p, rfl⟩ := hq
    refine ⟨wireOrder62.trans (p.trans wireOrder62.symm), ?_⟩
    rw [← ht]
    funext i
    exact congrArg orbitTarget (wireOrder62.apply_symm_apply (p (wireOrder62 i))).symm
  have h := (permnet62_sorts _ hq').relabelWires wireOrder62
  have hc (f : Fin 24 → Color) : (f ∘ wireOrder62) ∘ wireOrder62.symm = f :=
    funext fun i => congrArg f (wireOrder62.apply_symm_apply i)
  rw [← ht, hc, hc] at h
  rw [physical62_swaps]
  exact h

def certified62 : CertifiedSchedule where
  templates := physical62Templates
  geometry := physical62_checks.1
  quiet := physical62_checks.2.1
  lengths := physical62_checks.2.2
  sorts := physical62_sorts

/-- The 62-stage network solves the whole even cube with leading constant 31. -/
theorem even_cube_upper_permnet62 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (31 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  have h := certified62.upper ε hε
  have hlen : certified62.templates.length = 62 := physical62_length
  rw [hlen, show ((62 : ℕ) : ℝ) / 2 = 31 by norm_num] at h
  exact h

end Rubik.Cube
