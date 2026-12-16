module

public import Rubik.FlatJointRouting
public import Rubik.JointCoverMoments
public import Rubik.NetworkColor
import all Rubik.FlatJointRouting
import Rubik.PackedDigits
import Mathlib.Tactic

/-! From the orbit checks to fixed palettes for whole blocks of rows. -/

@[expose] public section

namespace Rubik.Flat.JointRouting

open Finset
open JointCover (Pattern)

def bitCode (u : Pattern) : Fin 131072 := (Network.pack u).toFin

@[simp] theorem bitCode_bit (u : Pattern) (k : JointCover.Pass) :
    (bitCode u).val.testBit k.val = u k :=
  Network.getLsbD_pack u k

open PackedDigits

set_option exponentiation.threshold 272
set_option maxRecDepth 4096

private abbrev Bits (n : ℕ) := Fin n → Bool

/-- Place the masks with an independent first pass before those with a
shared first pass. This is the order used by the two halves of `join`. -/
private def masks : (n : ℕ) → List (Bits n)
  | 0 => [fun _ => false]
  | n + 1 => (masks n).map (Fin.cons false) ++ (masks n).map (Fin.cons true)

@[simp] private theorem masks_length (n : ℕ) : (masks n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [masks, ih, pow_succ, Nat.mul_two]

private theorem mem_masks {n : ℕ} (s : Bits n) : s ∈ masks n := by
  induction n with
  | zero => simp [masks, Subsingleton.elim s (fun _ => false)]
  | succ n ih =>
    have h : Fin.cons (s 0) (Fin.tail s) = s := Fin.cons_self_tail s
    rw [masks, List.mem_append]
    cases e : s 0 <;> rw [e] at h
    · exact .inl (List.mem_map.mpr ⟨_, ih (Fin.tail s), h⟩)
    · exact .inr (List.mem_map.mpr ⟨_, ih (Fin.tail s), h⟩)

private def pack {n : ℕ} (f : Bits n → ℕ) := encode 272 ((masks n).map f)

private theorem pack_add {n : ℕ} (f g : Bits n → ℕ) :
    pack (fun s => f s + g s) = pack f + pack g := by
  unfold pack
  rw [← encode_add _ _ _ (by simp)]
  congr 1
  generalize masks n = l
  induction l <;> simp_all

private theorem pack_mul {n : ℕ} (c : ℕ) (f : Bits n → ℕ) :
    pack (fun s => c * f s) = c * pack f := by
  simp [pack, ← encode_mul, Function.comp_def]

private theorem pack_step {n : ℕ} (f : Bits (n+1) → ℕ) :
    pack f = join n (pack fun s => f (Fin.cons false s)) (pack fun s => f (Fin.cons true s)) := by
  have app (a b : List ℕ) : encode 272 (a ++ b) =
      encode 272 a + 2 ^ (272 * a.length) * encode 272 b := by
    induction a with
    | nil => simp [encode]
    | cons x a ih => simp only [List.cons_append, encode, ih, List.length_cons, Nat.mul_succ, pow_add]; ring
  simp only [pack, masks, List.map_append, List.map_map, Function.comp_def, app,
    List.length_map, masks_length, join, Nat.shiftLeft_eq, Nat.mul_comm (encode 272 _)]

private def play (p : Bool) : (l : List Pass) → Bits l.length → Orbit → Orbit
  | [], _, q => q
  | i :: l, u, q => play p l (Fin.tail u) (i.apply p (u 0) q)

private def agreesOn {n : ℕ} (s u v : Bits n) : Prop :=
  ∀ k, s k = true → u k = v k

private def weight {n : ℕ} (s : Bits n) := (univ.filter fun i => s i).card

private theorem weight_cons {n : ℕ} (b : Bool) (s : Bits n) :
    weight (Fin.cons b s) = b.toNat + weight s := by
  simp only [weight, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  cases b <;> simp

private theorem agrees_cons {n : ℕ} (a b c : Bool) (s u v : Bits n) :
    agreesOn (Fin.cons a s) (Fin.cons b u) (Fin.cons c v) ↔
      (a = true → b = c) ∧ agreesOn s u v := by
  simp [agreesOn, Fin.forall_fin_succ]

open Classical in
private noncomputable def pairs (p : Bool) (l : List Pass) (x y : Orbit) (s : Bits l.length) :=
  2 ^ weight s * ∑ u, ∑ v, if play p l u x = solved ∧ play p l v y = solved ∧
    agreesOn s u v then 1 else (0 : ℕ)

private theorem sum_bits {n : ℕ} (f : Bits (n+1) → ℕ) :
    ∑ u, f u = (∑ v, f (Fin.cons false v)) + ∑ v, f (Fin.cons true v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type]
  simp [Fin.consEquiv_apply, add_comm]

private theorem cache_eq {α : Type} (f : Orbit → α) : cache f = f := by
  funext ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Splitting each of the two routes at its first bit gives four continuations
for an independent pass and two for a shared pass. -/
private theorem moments_eq (p : Bool) (l : List Pass) (x y : Orbit) :
    moments p l x y = pack (pairs p l x y) := by
  classical
  induction l generalizing x y with
  | nil =>
    simp [moments, pack, masks, pairs, weight, play, agreesOn, encode, beq_iff_eq]
  | cons i l ih =>
    rw [moments, cache_eq, cache_eq, pack_step]
    simp only [ih, ← pack_add, ← pack_mul]
    congr 1 <;> apply congrArg pack <;> funext s
    all_goals
      simp only [pairs, List.length_cons, sum_bits, play, Fin.tail_cons, Fin.cons_zero,
        agrees_cons, weight_cons]
      simp [Bool.toNat, sum_add_distrib]; ring

private theorem weight_le {n : ℕ} (s : Bits n) : weight s ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

private def cap {n : ℕ} (s : Bits n) := 5263 ^ (n - weight s) * 5848 ^ weight s

private theorem caps_eq (n : ℕ) : caps n = pack (@cap n) := by
  induction n with
  | zero => simp [caps, pack, masks, cap, weight, encode]
  | succ n ih =>
    rw [caps, ih, pack_step, ← pack_mul, ← pack_mul]
    congr 1 <;> apply congrArg pack <;> funext s
    all_goals
      have := weight_le s
      simp [cap, weight_cons, Nat.succ_sub this, pow_succ, pow_add, Bool.toNat,
        show n + 1 - (1 + weight s) = n - weight s by omega]
      ring

private theorem pack_le {n : ℕ} {f g : Bits n → ℕ} (hf : ∀ s, f s < 2^271) (hg : ∀ s, g s < 2^271)
    (h : compareFields 271 (2 ^ n) (pack f) (pack g) = Network.spreadRows 272 (2 ^ n) (2^271))
    (s : Bits n) : g s ≤ f s := by
  obtain ⟨i,hi,hs⟩ := List.mem_iff_getElem.mp (mem_masks s)
  subst s
  have hi' : i < (2 ^ n) := by simpa using hi
  have hh := compareFields_testBit 271 ((masks n).map f) ((masks n).map g) (by simp)
    (by simpa using fun a (_ : a ∈ masks n) => hf a)
    (by simpa using fun a (_ : a ∈ masks n) => hg a) i (by simpa using hi)
  simp only [List.length_map, masks_length, List.getElem_map] at hh
  have ht := congrArg (fun t : ℕ => t.testBit (272 * i + 271)) h
  simp only [Network.spreadRows_testBit 272 (2 ^ n) (2^271) i 271 hi' (by decide), Nat.testBit_two_pow,
    decide_true] at ht
  exact of_decide_eq_true (hh.symm.trans ht)

private theorem pack_low {n : ℕ} (f : Bits n → ℕ) :
    pack f % 2 ^ 272 = f (fun _ => false) % 2 ^ 272 := by
  induction n with
  | zero => simp [pack, masks, encode]
  | succ n ih =>
    rw [pack_step, join, Nat.shiftLeft_eq, pow_mul]
    have h : 2^272 ∣ (2^272 : ℕ) ^ (2^n) := dvd_pow_self _ (by positivity)
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h _), add_zero,
      Nat.mod_mod, ih]
    congr 2
    funext i
    cases i using Fin.cases <;> simp

def good (p : Bool) (q : Orbit) : Finset Pattern :=
  univ.filter fun u => run p (bitCode u) q = solved

private theorem play_zip (p : Bool) (l : List Pass) (q : Orbit) (u : Bits l.length)
    (k a : ℕ) (hu : ∀ i, a.testBit (k + i.val) = u i) :
    play p l u q = (l.zipIdx k).foldl (fun q (r,i) => r.apply p (a.testBit i) q) q := by
  induction l generalizing q k with
  | nil => rfl
  | cons r l ih =>
    rw [play, List.zipIdx_cons, List.foldl_cons, ih _ _ (k+1)]
    · rw [← show a.testBit k = u 0 by simpa using hu 0]
    · intro i
      simpa [Fin.tail, Nat.add_assoc, Nat.add_comm 1] using hu i.succ

private def overlap (g : Finset Pattern) (s : Bits 17) :=
  2 ^ weight s * (JointCover.agreeing (univ.filter fun i => s i) g).card

private theorem moments_good (p : Bool) (q : Orbit) :
    moments p (schedule p) q q = pack (overlap (good p q)) := by
  classical
  rw [moments_eq]
  have aux (l : List Pass) (u : Bits l.length) :
      play p l u q = (l.zipIdx).foldl
        (fun q (r,i) => r.apply p ((Network.pack u).toNat.testBit i) q) q :=
    play_zip p l _ u 0 _ (by intro i; rw [zero_add]; exact Network.getLsbD_pack u i)
  have eq (g : Finset Pattern) (s : Bits 17) :
      (JointCover.agreeing (univ.filter fun i => s i) g).card =
        ∑ u, ∑ v, if u ∈ g ∧ v ∈ g ∧ agreesOn s u v then 1 else (0 : ℕ) := by
    have he : JointCover.agreeing (univ.filter fun i => s i) g =
        univ.filter (fun uv : Pattern × Pattern => uv.1 ∈ g ∧ uv.2 ∈ g ∧ agreesOn s uv.1 uv.2) := by
      ext z; rw [mem_filter]; simp [JointCover.agreeing, agreesOn, and_assoc]
    rw [he, card_filter, Fintype.sum_prod_type]
  have ho (s : Bits 17) : overlap (good p q) s = 2 ^ weight s *
      ∑ u, ∑ v, if run p (bitCode u) q = solved ∧ run p (bitCode v) q = solved ∧
         agreesOn s u v then 1 else (0 : ℕ) := by
    rw [overlap, eq]
    simp only [good, mem_filter, mem_univ, true_and]
  cases p <;> apply congrArg pack <;> funext s
  all_goals
    refine Eq.trans ?_ (ho s).symm
    simp only [pairs, aux]
    rfl

private theorem square_le (g : Finset Pattern) : g.card ^ 2 ≤ 131072 ^ 2 := by
  apply Nat.pow_le_pow_left
  simpa [Pattern, JointCover.Pass, Fintype.card_pi] using card_le_univ g

/-- The first field counts all ordered pairs. The remaining fields have
enough space even before using any facts about the schedule. -/
private theorem checked (p : Bool) (q : Orbit) (hq : valid q = true) :
    let g := good p q
    0 < g.card ^ 2 ∧ ∀ s, 5263 ^ 17 * overlap g s ≤ g.card ^ 2 * cap s := by
  let g := good p q
  have h := check_valid p q hq
  simp only [check, moments_good, pack_low, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hzero : overlap g (fun _ => false) = g.card ^ 2 := by
    simp [overlap, weight, JointCover.agreeing, pow_two]
  have hs := square_le g
  rw [hzero, Nat.mod_eq_of_lt (hs.trans_lt (by decide)), caps_eq, ← pack_mul, ← pack_mul] at h
  refine ⟨h.1, pack_le ?_ ?_ h.2⟩
  · intro s
    have hc : cap s ≤ 5848 ^ 17 := by
      unfold cap
      calc
        _ ≤ 5848 ^ (17 - weight s) * 5848 ^ weight s := by gcongr; norm_num
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel (weight_le s)]
    exact (Nat.mul_le_mul hs hc).trans_lt (by decide +kernel)
  · intro s
    have ho : overlap g s ≤ 2 ^ 17 * 131072 ^ 2 := by
      apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (weight_le s))
      exact (card_filter_le _ _).trans (by rw [card_product, ← sq]; exact hs)
    exact (Nat.mul_le_mul_left _ ho).trans_lt (by decide +kernel)

def rate : ℚ := 5848 / 5263

theorem good_nonempty (p : Bool) (q : Orbit) (hq : valid q = true) : (good p q).Nonempty := by
  have h := (checked p q hq).1
  exact card_pos.mp (Nat.pos_of_ne_zero fun he => by simp [he] at h)

/-- Sharing any k passes inflates the second moment by at most (5848/5263)^k. -/
theorem rate_bound (p : Bool) (q : Orbit) (hq : valid q = true) (s : Finset JointCover.Pass) :
    ((JointCover.agreeing s (good p q)).card : ℚ) * 2 ^ s.card ≤
      ((good p q).card : ℚ) ^ 2 * rate ^ s.card := by
  let mask : Bits 17 := fun i => decide (i ∈ s)
  have he : (univ.filter fun i => mask i) = s := by ext; simp [mask]
  have hw : weight mask = s.card := congrArg card he
  have h := (checked p q hq).2 mask
  have hs : s.card ≤ 17 := hw ▸ weight_le mask
  rw [overlap, he, cap, hw, show (5263 : ℕ) ^ 17 =
    5263 ^ (17 - s.card) * 5263 ^ s.card by rw [← pow_add, Nat.sub_add_cancel hs],
    Nat.mul_assoc, ← Nat.mul_assoc _ _ (5848 ^ s.card), Nat.mul_comm _ (5263 ^ _),
    Nat.mul_assoc] at h
  have hh := Nat.le_of_mul_le_mul_left h (by positivity)
  rw [rate, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm _ (5263 ^ _),
    mul_comm _ (2 ^ _)]
  exact_mod_cast hh

end Rubik.Flat.JointRouting
