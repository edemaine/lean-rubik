module

public import Rubik.PackedBitRows
import Mathlib.Tactic

/-! Compare fixed-width natural-number fields in parallel with a guard bit
in each field. The guard prevents borrowing between consecutive fields. -/

@[expose] public section

namespace Rubik.PackedDigits

def encode (width : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ width * encode width xs

def digit (width index data : Nat) : Nat :=
  data / 2 ^ (width * index) % 2 ^ width

theorem digit_zero (width index : Nat) : digit width index 0 = 0 := by
  simp [digit]

theorem digit_encode (width : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x < 2 ^ width)
    (i : Nat) : digit width i (encode width xs) = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => simp [encode, digit_zero]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    cases i with
    | zero => simp [digit, encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ i =>
      simp only [List.getElem?_cons_succ]
      rw [show digit width (i + 1) (encode width (x :: xs)) =
        digit width i (encode width (x :: xs) / 2 ^ width) by
          simp [digit, Nat.mul_succ, pow_add, Nat.div_div_eq_div_mul, Nat.mul_comm]]
      rw [encode, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) i

theorem encode_add (width : Nat) (xs ys : List Nat) (hlen : xs.length = ys.length) :
    encode width (xs.zipWith Nat.add ys) = encode width xs + encode width ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [encode]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, encode, ih ys hlen]
      change x + y + 2 ^ width * (encode width xs + encode width ys) = _
      ring

theorem encode_mono (width : Nat) (xs ys : List Nat)
    (h : ∀ x y, (x, y) ∈ xs.zip ys → x ≤ y)
    (hlen : xs.length = ys.length) :
    encode width xs ≤ encode width ys := by
  induction xs generalizing ys with
  | nil => simp [encode]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [encode]
      exact Nat.add_le_add (h x y List.mem_cons_self)
        (Nat.mul_le_mul_left _ (ih ys (fun a b hab => h a b (List.mem_cons_of_mem _ hab))
          (Nat.succ.inj hlen)))

theorem encode_sub (width : Nat) (xs ys : List Nat) (hlen : xs.length = ys.length)
    (h : ∀ x y, (x, y) ∈ xs.zip ys → y ≤ x) :
    encode width (xs.zipWith Nat.sub ys) = encode width xs - encode width ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [encode]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hv := h x y List.mem_cons_self
      have hs (a b : Nat) (hab : (a, b) ∈ xs.zip ys) : b ≤ a :=
        h a b (List.mem_cons_of_mem _ hab)
      have ht := ih ys hlen hs
      have hm : ∀ a b, (a, b) ∈ ys.zip xs → a ≤ b := by
        intro a b hab
        apply hs
        rw [← List.zip_swap]
        exact List.mem_map.mpr ⟨(a, b), hab, rfl⟩
      have hle := Nat.mul_le_mul_left (2 ^ width) (encode_mono width ys xs hm hlen.symm)
      simp only [List.zipWith_cons_cons, encode, ht, Nat.mul_sub_left_distrib]
      change x - y + _ = _
      omega

theorem encode_eq_packRows (width : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x < 2 ^ width) :
    encode width xs = Network.packRows width xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have he := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change x + 2 ^ width * encode width xs =
      x % 2 ^ width ||| (Network.packRows width xs <<< width)
    rw [he, Nat.mod_eq_of_lt hx, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx,
      Nat.shiftLeft_eq]
    ac_rfl

theorem digit_testBit (width i data j : Nat) (hj : j < width) :
    (digit width i data).testBit j = data.testBit (width * i + j) := by
  rw [digit, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
    ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

/-- A set guard bit marks a lane where the left digit is at least the right digit. -/
def compareFields (bits lanes x y : Nat) : Nat :=
  let guard := Network.spreadRows (bits + 1) lanes (2 ^ bits)
  ((x + guard) - y) &&& guard

private theorem zip_add_guard (bits : Nat) (xs : List Nat) :
    xs.zipWith Nat.add (List.replicate xs.length (2 ^ bits)) =
      xs.map fun x => x + 2 ^ bits := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, ih]

theorem compareFields_testBit (bits : Nat) (xs ys : List Nat)
    (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x < 2 ^ bits) (hy : ∀ y ∈ ys, y < 2 ^ bits)
    (i : Nat) (hi : i < xs.length) :
    (compareFields bits xs.length (encode (bits + 1) xs) (encode (bits + 1) ys)).testBit
      ((bits + 1) * i + bits) =
      decide (ys[i]'(hlen ▸ hi) ≤ xs[i]) := by
  let zs := xs.map fun x => x + 2 ^ bits
  have hguard : Network.spreadRows (bits + 1) xs.length (2 ^ bits) =
      encode (bits + 1) (List.replicate xs.length (2 ^ bits)) := by
    rw [Network.spreadRows_eq (by omega), encode_eq_packRows]
    intro x hx
    rw [List.eq_of_mem_replicate hx, pow_succ]
    have := Nat.two_pow_pos bits
    omega
  have hadd : encode (bits + 1) xs + Network.spreadRows (bits + 1) xs.length (2 ^ bits) =
      encode (bits + 1) zs := by
    rw [hguard, ← encode_add _ _ _ (by simp), zip_add_guard]
  have hzlen : zs.length = ys.length := by simp [zs, hlen]
  have hz : ∀ z y, (z, y) ∈ zs.zip ys → y ≤ z := by
    intro z y h
    obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp h
    have hy' : j < ys.length := by
      simpa [List.zip, hzlen] using hj
    have he : (zs[j]'(by simpa [List.zip, hzlen] using hj), ys[j]) = (z, y) := by
      simpa only [List.zip, List.getElem_zipWith] using hj'
    have hyj := hy ys[j] (List.getElem_mem hy')
    injection he with hz' hy''
    subst z
    subst y
    simp only [zs, List.getElem_map]
    omega
  have hbound (z : Nat) (h : z ∈ zs.zipWith Nat.sub ys) : z < 2 ^ (bits + 1) := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
    have hj' : j < xs.length := by
      simpa [zs, hlen] using hj
    simp only [List.getElem_zipWith, zs, List.getElem_map, pow_succ]
    have hxj := hx xs[j] (List.getElem_mem hj')
    change xs[j] + 2 ^ bits - ys[j] < 2 ^ bits * 2
    omega
  unfold compareFields
  rw [Nat.testBit_and, hadd, ← encode_sub _ _ _ hzlen hz,
    ← digit_testBit _ _ _ _ (by omega), digit_encode _ _ hbound,
    Network.spreadRows_testBit _ _ _ _ _ hi (by omega),
    List.getElem?_zipWith, List.getElem?_eq_getElem (show i < zs.length by simpa [zs]),
    List.getElem?_eq_getElem (hlen ▸ hi)]
  simp only [Option.getD_some, zs, List.getElem_map,
    Nat.testBit_eq_decide_div_mod_eq]
  have hxj := hx xs[i] (List.getElem_mem hi)
  have hyi := hy ys[i] (List.getElem_mem (hlen ▸ hi))
  have hp := Nat.two_pow_pos bits
  simp only [Nat.div_self hp, Nat.one_mod, decide_true, Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change (xs[i] + 2 ^ bits - ys[i]) / 2 ^ bits % 2 = 1 ↔ _
  have hsmall : (xs[i] + 2 ^ bits - ys[i]) / 2 ^ bits < 2 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    omega
  rw [Nat.mod_eq_of_lt hsmall]
  have hpos : 1 ≤ (xs[i] + 2 ^ bits - ys[i]) / 2 ^ bits ↔ ys[i] ≤ xs[i] := by
    rw [Nat.le_div_iff_mul_le hp, Nat.one_mul]
    omega
  omega

theorem encode_mul (width scale : Nat) (xs : List Nat) :
    encode width (xs.map (scale * ·)) = scale * encode width xs := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    simp only [List.map_cons, encode, ih]
    ring

/-- The sum of the digits can be extracted by a single residue when it fits. -/
theorem encode_residue (width : Nat) (xs : List Nat) :
    encode width xs % (2 ^ width - 1) = xs.sum % (2 ^ width - 1) := by
  have hbase : (2 ^ width : Nat) ≡ 1 [MOD 2 ^ width - 1] := by
    exact ((Nat.modEq_iff_dvd' (show 1 ≤ (2 : Nat) ^ width from Nat.one_le_pow width 2 (by decide))).mpr (dvd_refl _)).symm
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x + 2 ^ width * encode width xs ≡ x + xs.sum [MOD 2 ^ width - 1]
    have h : encode width xs ≡ xs.sum [MOD 2 ^ width - 1] := ih
    simpa only [one_mul] using (Nat.ModEq.refl x).add (hbase.mul h)

end Rubik.PackedDigits
