module

public import Rubik.OddHTMWordCertificate
import Mathlib.Tactic

/-! A fixed-width representation of offline word certificates. Large lists
of certificates can be split at any boundary and proved independently. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

structure PackedWord where
  stickerImages : Nat
  turnCount : Nat
  turnCodes : Nat

@[inline] def imageAt (code : Nat) (i : Fin 54) : Fin 54 :=
  Fin.ofNat 54 (code / 64 ^ i.val % 64)

@[inline] def PackedWord.image (data : PackedWord) : Fin 54 → Fin 54 :=
  imageAt data.stickerImages

def PackedWord.images (data : PackedWord) : Images := Vector.ofFn data.image

def decodeWord : Nat → Nat → List (Fin 18)
  | 0, _ => []
  | n + 1, code => Fin.ofNat 18 (code % 32) :: decodeWord n (code / 32)

theorem decodeWord_length (n code : Nat) : (decodeWord n code).length = n := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih => simp only [decodeWord, List.length_cons, ih]

def PackedWord.word (data : PackedWord) : List (Fin 18) :=
  decodeWord data.turnCount data.turnCodes

/- The move table is packed for constant-size arithmetic access in the kernel. -/
def moveCodes : Vector Nat 18 := #v[
  0xb2daf4d73964a6aa31cb08e29e6bee8607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,
  0xaa9a2db2b9e6cb1c35d33bee8e29648607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,
  0xc72c29aa88e2d35cecb6b964bee9e68607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,
  0xd74cf2c70beeb6caeaa689e69648e28576167e07903d455371d6ce35245a64c2ca2481c61440c2040,
  0xd74cf2c70beeb6caeaa689e69648e285551361759245d71b81f79a64e3503cc2ca2481c61440c2040,
  0xd74cf2c70beeb6caeaa689e69648e285c75b5154ce35f81e5d85903da65244c2ca2481c61440c2040,
  0xc31c9b71d209b6caeaa689e69648e2873d3579f80a2d85d65544d24503ce34cbaf65a1c61440c2040,
  0x75c6e07de699b6caeaa689e69648e2872c70d74cefb985d65544d24503ce34c2482ca1c61440c2040,
  0x79f833d3528bb6caeaa689e69648e285b71dc31c882585d65544d24503ce34c65abaf1c61440c2040,
  0xd74cf2c70beea29a935150c49648e28607de75c6da66bb2d5976051903ce34c2ca2481e69d1482040,
  0xd74cf2c70bee5544d85d64919648e28607de75c6da66aa68b6cae79903ce34c2ca2481c40c6142040,
  0xd74cf2c70bee59762bb2d1469648e28607de75c6da653515a29a831103ce34c2ca2481d14a69c2040,
  0x81e7f2c70beed73d2aa689e62ca8e285859775c6da66daec5544d244614e34c40f2481e59040c2040,
  0x6175b2c70bee81f7aaa689e640f8e286db2b75c6da675d335544d246590e34c1852481cb2840c2040,
  0xb6bb32c70bee6165eaa689e61858e2875cf475c6da66079f5544d244b28e34c9642481d03c40c2040,
  0xd74cdd6dcbeeb6caf2c319e69642488607de55351a6585d6aa8a524503c40cc2ca38d1c6163882040,
  0xd74cd5513beeb6cadd71b9e696438d8607deaa9a1a6585d6cb1c124503e388c2ca1031c6149202040,
  0xd74ceaa29beeb6cad54d49e69641038607decb0c5a6585d675b7124503c920c2ca8e21c614e342040
]

@[inline] def packedMoveAt (t : Fin 18) (i : Fin 54) : Fin 54 :=
  imageAt moveCodes[t.val] i

set_option maxRecDepth 8192 in
private theorem packedMove_checked (t : Fin 18) :
    Vector.ofFn (packedMoveAt t) = moveImages t := by
  fin_cases t <;> decide +kernel

theorem packedMoveAt_eq (t : Fin 18) (i : Fin 54) :
    packedMoveAt t i = (moveImages t)[i.val] := by
  have h := congrArg (fun row : Images => row[i.val]) (packedMove_checked t)
  simpa only [Vector.getElem_ofFn, Fin.eta] using h

def applyPackedWord : Nat → Nat → Fin 54 → Fin 54
  | 0, _, i => i
  | n + 1, code, i =>
    applyPackedWord n (code / 32) (packedMoveAt (Fin.ofNat 18 (code % 32)) i)

theorem applyPackedWord_eq (n code : Nat) (i : Fin 54) :
    applyPackedWord n code i = (wordImages (decodeWord n code))[i.val] := by
  induction n generalizing code i with
  | zero => simp only [applyPackedWord, decodeWord, wordImages, identity,
      Vector.getElem_ofFn, Fin.eta, id]
  | succ n ih =>
    simp only [applyPackedWord, decodeWord, packedMoveAt_eq, ih, wordImages, compose,
      Vector.getElem_ofFn]

def PackedWord.check (data : PackedWord) (budget : Nat) : Bool :=
  decide (data.turnCount ≤ budget) &&
    (List.finRange 54).all (fun i => applyPackedWord data.turnCount data.turnCodes (data.image i) == i)

private theorem checkedProduct (data : PackedWord) (budget : Nat)
    (h : data.check budget = true) :
    compose (wordImages data.word) data.images = identity := by
  have hall := (Bool.and_eq_true_iff.mp h).2
  apply Vector.ext
  intro i hi
  let j : Fin 54 := ⟨i, hi⟩
  have hj := beq_iff_eq.mp (List.all_eq_true.mp hall j (List.mem_finRange j))
  simp only [compose, identity, PackedWord.images, Vector.getElem_ofFn, Fin.eta, id]
  change (wordImages data.word)[(data.image j).val] = j
  exact (applyPackedWord_eq data.turnCount data.turnCodes (data.image j)).symm.trans hj

theorem PackedWord.check_sound {data : PackedWord} {budget : Nat}
    (h : data.check budget = true) {p : PositionPerm} (hp : Matches data.images p) :
    SolvedBy budget p := by
  have hlen := (Bool.and_eq_true_iff.mp h).1
  apply solvedBy_of_images hp data.word _ (checkedProduct data budget h)
  simpa only [PackedWord.word, decodeWord_length] using of_decide_eq_true hlen

theorem PackedWord.exists_matches_of_check {data : PackedWord} {budget : Nat}
    (h : data.check budget = true) : ∃ p, Matches data.images p ∧ SolvedBy budget p := by
  have hp := inverse_matches (word_matches data.word) (checkedProduct data budget h)
  exact ⟨_, hp, PackedWord.check_sound h hp⟩

def checkBatch (budget : Nat) (entries : List PackedWord) : Bool :=
  entries.all fun data => data.check budget

theorem checkBatch_append (budget : Nat) (a b : List PackedWord) :
    checkBatch budget (a ++ b) = (checkBatch budget a && checkBatch budget b) := by
  simp only [checkBatch, List.all_append]

theorem checkBatch_sound {budget : Nat} {entries : List PackedWord}
    (h : checkBatch budget entries = true) {data : PackedWord} (hd : data ∈ entries)
    {p : PositionPerm} (hp : Matches data.images p) :
    SolvedBy budget p :=
  PackedWord.check_sound (List.all_eq_true.mp h data hd) hp

end Rubik.Cube.Odd.HTM.WordCertificate
