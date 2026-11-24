module

public import Rubik.NetworkWeightBitmap
public import Rubik.Network
import Init.Data.BitVec.Bitblast
import Mathlib.Tactic

/-! Move packed sets of binary network inputs by swapping the input wires. -/

@[expose] public section

namespace Rubik.Network

private theorem one_shiftLeft (n : Nat) : (1 : Nat) <<< n = 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

/-- The bitmap of inputs in which wire `i` is set. -/
def wireBitmap (width i : Nat) : Nat :=
  match width with
  | 0 => 0
  | n + 1 =>
    let block := 1 <<< n
    if i = n then appendBitmap block 0 ((1 <<< block) - 1)
    else
      let previous := wireBitmap n i
      appendBitmap block previous previous

theorem wireBitmap_testBit {width i : Nat} (hi : i < width) (key : Nat) :
    (wireBitmap width i).testBit key = (decide (key < 2 ^ width) && key.testBit i) := by
  induction width generalizing i key with
  | zero => omega
  | succ width ih =>
    simp only [wireBitmap, one_shiftLeft]
    by_cases hl : key < 2 ^ width
    · have hfull : key < 2 ^ (width + 1) := by rw [pow_succ]; omega
      by_cases he : i = width
      · subst i
        rw [ite_eq_left rfl, appendBitmap_testBit_low _ _ _ _ hl, Nat.testBit_lt_two_pow hl]
        simp
      · have hi' : i < width := by omega
        rw [ite_eq_right he, appendBitmap_testBit_low _ _ _ _ hl, ih hi']
        simp [hl, hfull]
    · have hl' : 2 ^ width ≤ key := Nat.le_of_not_gt hl
      have hfull : key - 2 ^ width < 2 ^ width ↔ key < 2 ^ (width + 1) := by
        rw [pow_succ]
        omega
      by_cases he : i = width
      · subst i
        rw [ite_eq_left rfl, appendBitmap_testBit_high _ _ _ _ hl', Nat.testBit_two_pow_sub_one]
        simp only [hfull]
        by_cases h : key < 2 ^ (width + 1)
        · simp [h, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hl' h]
        · simp [h]
      · have hi' : i < width := by omega
        have heq : 2 ^ width + (key - 2 ^ width) = key := by omega
        have hs := Nat.testBit_two_pow_add_gt hi' (key - 2 ^ width)
        rw [heq] at hs
        rw [ite_eq_right he, appendBitmap_testBit_high _ _ _ _ hl', ih hi', hs]
        simp only [hfull]

private theorem nat_add_eq_or_of_and_eq_zero (a b : Nat) (h : a &&& b = 0) : a + b = a ||| b := by
  let w := a + b
  let x := BitVec.ofNat w a
  let y := BitVec.ofNat w b
  have hw : a + b < 2 ^ w := Nat.lt_two_pow_self
  have ha : a < 2 ^ w := by omega
  have hb : b < 2 ^ w := by omega
  have hx : x.toNat = a := Nat.mod_eq_of_lt ha
  have hy : y.toNat = b := Nat.mod_eq_of_lt hb
  have hzero : x &&& y = 0 := by
    apply BitVec.eq_of_toNat_eq
    change (x &&& y).toNat = 0
    rw [BitVec.toNat_and, hx, hy, h]
  have he := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero x y hzero)
  simpa only [BitVec.toNat_add, BitVec.toNat_or, hx, hy, Nat.mod_eq_of_lt hw] using he

private theorem xor_pow_eq_add (a i : Nat) (h : a.testBit i = false) :
    a ^^^ 2 ^ i = a + 2 ^ i := by
  have hz : a &&& 2 ^ i = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : i = j
    · subst j
      simp [h]
    · simp [hj]
  rw [nat_add_eq_or_of_and_eq_zero _ _ hz]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : i = j
  · subst j
    simp [h]
  · simp [hj]

theorem swapBits_toNat_add {n : Nat} (a b : Fin n) (hab : a < b) (x : BitVec n)
    (ha : x.getLsbD a.val = true) (hb : x.getLsbD b.val = false) :
    (swapBits a b x).toNat = x.toNat + (2 ^ b.val - 2 ^ a.val) := by
  have hne : a.val ≠ b.val := ne_of_lt hab
  let z := x.toNat ^^^ 2 ^ a.val
  have hza : z.testBit a.val = false := by simp [z, BitVec.testBit_toNat, ha]
  have hzb : z.testBit b.val = false := by
    simp only [z, Nat.testBit_xor, Nat.testBit_two_pow, hne, decide_false, Bool.xor_false,
      BitVec.testBit_toNat, hb]
  have hx : z + 2 ^ a.val = x.toNat := by
    rw [← xor_pow_eq_add _ _ hza]
    change (x.toNat ^^^ 2 ^ a.val) ^^^ 2 ^ a.val = x.toNat
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hmask : 2 ^ a.val ||| 2 ^ b.val = 2 ^ a.val ^^^ 2 ^ b.val := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : a.val = j
    · have hk : b.val ≠ j := fun h => hne (hj.trans h.symm)
      simp [hj, hk]
    · simp [hj]
  have hle : 2 ^ a.val ≤ 2 ^ b.val := Nat.pow_le_pow_right (by decide) (le_of_lt hab)
  have hd : x.getLsbD a.val ≠ x.getLsbD b.val := by rw [ha, hb]; decide
  simp only [swapBits, ite_eq_right hd, BitVec.toNat_xor, BitVec.toNat_or,
    BitVec.toNat_twoPow_of_lt a.isLt, BitVec.toNat_twoPow_of_lt b.isLt, hmask, ← Nat.xor_assoc]
  change z ^^^ 2 ^ b.val = x.toNat + (2 ^ b.val - 2 ^ a.val)
  rw [xor_pow_eq_add _ _ hzb]
  omega

theorem swapBits_toNat_sub {n : Nat} (a b : Fin n) (hab : a < b) (x : BitVec n)
    (ha : x.getLsbD a.val = false) (hb : x.getLsbD b.val = true) :
    (swapBits a b x).toNat + (2 ^ b.val - 2 ^ a.val) = x.toNat := by
  have he := swapBits_toNat_add a b hab (swapBits a b x)
    (by simpa only [getLsbD_swapBits, Equiv.swap_apply_left] using hb)
    (by simpa only [getLsbD_swapBits, Equiv.swap_apply_right] using ha)
  rw [swapBits_involutive] at he
  exact he.symm

/-- The bitmap of inputs whose `a` wire is set and whose `b` wire is clear. -/
def onlyWire {n : Nat} (a b : Fin n) : Nat :=
  wireBitmap n a.val &&& (wireBitmap n a.val ^^^ wireBitmap n b.val)

private theorem onlyWire_true {n : Nat} (a b : Fin n) (key : Nat) :
    (onlyWire a b).testBit key = true ↔
      key < 2 ^ n ∧ key.testBit a.val = true ∧ key.testBit b.val = false := by
  simp only [onlyWire, Nat.testBit_and, Nat.testBit_xor, wireBitmap_testBit a.isLt,
    wireBitmap_testBit b.isLt]
  by_cases h : key < 2 ^ n <;>
    cases ha : key.testBit a.val <;> cases hb : key.testBit b.val <;> simp [h]

private theorem shiftUpBitmap_true {n : Nat} (a b : Fin n) (hab : a < b) (data : Nat)
    (x : BitVec n) :
    (((data &&& onlyWire a b) <<< (2 ^ b.val - 2 ^ a.val)).testBit x.toNat = true) ↔
      x.getLsbD a.val = false ∧ x.getLsbD b.val = true ∧
        data.testBit (swapBits a b x).toNat = true := by
  let shift := 2 ^ b.val - 2 ^ a.val
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Bool.and_eq_true,
    decide_eq_true_eq, onlyWire_true]
  constructor
  · rintro ⟨hshift, hdata, hkey, ha, hb⟩
    let y := BitVec.ofNat n (x.toNat - shift)
    have hy : y.toNat = x.toNat - shift := Nat.mod_eq_of_lt hkey
    have hya : y.getLsbD a.val = true := by rwa [← BitVec.testBit_toNat, hy]
    have hyb : y.getLsbD b.val = false := by rwa [← BitVec.testBit_toNat, hy]
    have hxy : swapBits a b y = x := by
      apply BitVec.eq_of_toNat_eq
      rw [swapBits_toNat_add a b hab y hya hyb, hy, Nat.sub_add_cancel hshift]
    have hyx : swapBits a b x = y := by rw [← hxy, swapBits_involutive]
    refine ⟨?_, ?_, by rwa [hyx, hy]⟩
    · rw [← hxy]
      simpa only [getLsbD_swapBits, Equiv.swap_apply_left] using hyb
    · rw [← hxy]
      simpa only [getLsbD_swapBits, Equiv.swap_apply_right] using hya
  · rintro ⟨ha, hb, hd⟩
    let y := swapBits a b x
    have hsum : y.toNat + shift = x.toNat := swapBits_toNat_sub a b hab x ha hb
    have hy : y.toNat = x.toNat - shift := by omega
    have hs : shift ≤ x.toNat := by omega
    change data.testBit y.toNat = true at hd
    refine ⟨hs, hy ▸ hd, hy ▸ y.isLt, ?_, ?_⟩
    · rw [← hy, BitVec.testBit_toNat]
      simpa only [y, getLsbD_swapBits, Equiv.swap_apply_left] using hb
    · rw [← hy, BitVec.testBit_toNat]
      simpa only [y, getLsbD_swapBits, Equiv.swap_apply_right] using ha

private theorem shiftDownBitmap_true {n : Nat} (a b : Fin n) (hab : a < b) (data : Nat)
    (x : BitVec n) :
    (((data &&& onlyWire b a) >>> (2 ^ b.val - 2 ^ a.val)).testBit x.toNat = true) ↔
      x.getLsbD a.val = true ∧ x.getLsbD b.val = false ∧
        data.testBit (swapBits a b x).toNat = true := by
  let shift := 2 ^ b.val - 2 ^ a.val
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Bool.and_eq_true, onlyWire_true]
  constructor
  · rintro ⟨hdata, hkey, hb, ha⟩
    let y := BitVec.ofNat n (shift + x.toNat)
    have hy : y.toNat = shift + x.toNat := Nat.mod_eq_of_lt hkey
    have hya : y.getLsbD a.val = false := by rwa [← BitVec.testBit_toNat, hy]
    have hyb : y.getLsbD b.val = true := by rwa [← BitVec.testBit_toNat, hy]
    have hxy : swapBits a b y = x := by
      have hsum := swapBits_toNat_sub a b hab y hya hyb
      change (swapBits a b y).toNat + shift = y.toNat at hsum
      rw [hy] at hsum
      exact BitVec.eq_of_toNat_eq (by omega)
    have hyx : swapBits a b x = y := by rw [← hxy, swapBits_involutive]
    refine ⟨?_, ?_, by rwa [hyx, hy]⟩
    · rw [← hxy]
      simpa only [getLsbD_swapBits, Equiv.swap_apply_left] using hyb
    · rw [← hxy]
      simpa only [getLsbD_swapBits, Equiv.swap_apply_right] using hya
  · rintro ⟨ha, hb, hd⟩
    let y := swapBits a b x
    have hy : y.toNat = shift + x.toNat := (swapBits_toNat_add a b hab x ha hb).trans (Nat.add_comm _ _)
    change data.testBit y.toNat = true at hd
    refine ⟨hy ▸ hd, hy ▸ y.isLt, ?_, ?_⟩
    · rw [← hy, BitVec.testBit_toNat]
      simpa only [y, getLsbD_swapBits, Equiv.swap_apply_right] using ha
    · rw [← hy, BitVec.testBit_toNat]
      simpa only [y, getLsbD_swapBits, Equiv.swap_apply_left] using hb

def swapBitmapOrdered {n : Nat} (a b : Fin n) (data : Nat) : Nat :=
  let shift := 2 ^ b.val - 2 ^ a.val
  let differs := wireBitmap n a.val ^^^ wireBitmap n b.val
  (data ^^^ (data &&& differs)) |||
    (((data &&& onlyWire a b) <<< shift) ||| ((data &&& onlyWire b a) >>> shift))

theorem swapBitmapOrdered_testBit {n : Nat} (a b : Fin n) (hab : a < b) (data : Nat) (x : BitVec n) :
    (swapBitmapOrdered a b data).testBit x.toNat = data.testBit (swapBits a b x).toNat := by
  apply Bool.eq_iff_iff.mpr
  simp only [swapBitmapOrdered, Nat.testBit_or, Bool.or_eq_true, shiftUpBitmap_true a b hab,
    shiftDownBitmap_true a b hab, Nat.testBit_xor, Nat.testBit_and, wireBitmap_testBit a.isLt,
    wireBitmap_testBit b.isLt, x.isLt, decide_true, Bool.true_and, BitVec.testBit_toNat]
  by_cases he : x.getLsbD a.val = x.getLsbD b.val
  · have hs : swapBits a b x = x := by simp only [swapBits, ite_eq_left he]
    rw [hs]
    cases ha : x.getLsbD a.val <;> cases hb : x.getLsbD b.val <;>
      cases hd : data.testBit x.toNat <;> simp_all
  · cases ha : x.getLsbD a.val <;> cases hb : x.getLsbD b.val <;>
      cases hd : data.testBit x.toNat <;> simp_all

/-- Move the bits of a packed input set along one wire transposition. -/
def swapInputBitmap {n : Nat} (a b : Fin n) (data : Nat) : Nat :=
  if a < b then swapBitmapOrdered a b data
  else if b < a then swapBitmapOrdered b a data
  else data

theorem swapInputBitmap_testBit {n : Nat} (a b : Fin n) (data : Nat) (x : BitVec n) :
    (swapInputBitmap a b data).testBit x.toNat = data.testBit (swapBits a b x).toNat := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [swapInputBitmap, ite_eq_left hab, swapBitmapOrdered_testBit a b hab]
  · simp [swapInputBitmap, swapBits]
  · have hsymm : swapBits b a x = swapBits a b x := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [getLsbD_swapBits b a ⟨i, hi⟩, getLsbD_swapBits a b ⟨i, hi⟩, Equiv.swap_comm b a]
    rw [swapInputBitmap, ite_eq_right (not_lt_of_gt hba), ite_eq_left hba,
      swapBitmapOrdered_testBit b a hba, hsymm]

def stagePreimageBitmap {n : Nat} (stage : List (Fin n × Fin n)) (data : Nat) : Nat :=
  stage.foldr (fun t prior => swapInputBitmap t.1 t.2 prior) data

theorem stagePreimageBitmap_testBit {n : Nat} (stage : List (Fin n × Fin n)) (data : Nat)
    (x : BitVec n) :
    (stagePreimageBitmap stage data).testBit x.toNat =
      data.testBit (Rubik.eval bitSwap stage x).toNat := by
  induction stage generalizing x with
  | nil => rfl
  | cons t rest ih =>
    change (swapInputBitmap t.1 t.2 (stagePreimageBitmap rest data)).testBit x.toNat = _
    rw [swapInputBitmap_testBit, Rubik.eval_cons, Equiv.Perm.mul_apply]
    exact ih _

/-- Mark every input that can be routed to `target` by a subsequence of the stages. -/
def reachableBitmap {n : Nat} : List (List (Fin n × Fin n)) → BitVec n → Nat
  | [], target => 1 <<< target.toNat
  | stage :: rest, target =>
    let tail := reachableBitmap rest target
    tail ||| stagePreimageBitmap stage tail

private theorem canSolve_cons {S : Type*} (stage : Equiv.Perm S) (rest : List (Equiv.Perm S))
    (target x : S) :
    CanSolve (stage :: rest) target x ↔ CanSolve rest target x ∨ CanSolve rest target (stage x) := by
  constructor
  · rintro ⟨steps, hsteps, h⟩
    cases hsteps with
    | cons _ hs => exact Or.inl ⟨steps, hs, h⟩
    | cons_cons _ hs =>
      exact Or.inr ⟨_, hs, by simpa only [Rubik.eval_cons, id_eq, Equiv.Perm.mul_apply] using h⟩
  · rintro (⟨steps, hsteps, h⟩ | ⟨steps, hsteps, h⟩)
    · exact ⟨steps, hsteps.cons stage, h⟩
    · exact ⟨stage :: steps, hsteps.cons_cons stage,
        by simpa only [Rubik.eval_cons, id_eq, Equiv.Perm.mul_apply] using h⟩

theorem reachableBitmap_testBit {n : Nat} (stages : List (List (Fin n × Fin n)))
    (target x : BitVec n) :
    (reachableBitmap stages target).testBit x.toNat = true ↔ CanSolve (bitNetwork stages) target x := by
  induction stages generalizing x with
  | nil =>
    simp only [reachableBitmap, one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq,
      bitNetwork, List.map_nil, CanSolve, List.sublist_nil, exists_eq_left, Rubik.eval_nil,
      Equiv.Perm.one_apply]
    exact ⟨fun h => (BitVec.eq_of_toNat_eq h).symm, fun h => congrArg BitVec.toNat h.symm⟩
  | cons stage rest ih =>
    simp only [reachableBitmap, Nat.testBit_or, Bool.or_eq_true, stagePreimageBitmap_testBit,
      ih, bitNetwork, List.map_cons, canSolve_cons]

theorem canSolve_of_bitmap_eq {n : Nat} {stages : List (List (Fin n × Fin n))}
    {target : BitVec n} {weight : Nat} (h : reachableBitmap stages target = weightBitmap n weight)
    {x : BitVec n} (hx : x.cpop.toNat = weight) : CanSolve (bitNetwork stages) target x := by
  apply (reachableBitmap_testBit stages target x).mp
  rw [h, weightBitmap_testBit, decide_eq_true_eq]
  exact hx

end Rubik.Network
