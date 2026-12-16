module

public import Rubik.BinaryMaskCover
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Finite second moments for independently sampled codebooks, one per pass. -/

@[expose] public section

namespace Rubik.JointCover

open Finset Classical

/-- A positive second moment and a bound on its ratio to the square of
the first moment guarantee that a fraction of the samples have a hit. -/
private theorem hit_card_of_second_moment {A : Type*} (s : Finset A) (z : A → ℕ)
    {M : ℕ} (hp : 0 < ∑ a ∈ s, z a ^ 2)
    (h : s.card * (∑ a ∈ s, z a ^ 2) ≤ M * (∑ a ∈ s, z a) ^ 2) :
    s.card ≤ M * (s.filter fun a => 0 < z a).card := by
  let hit := s.filter fun a => 0 < z a
  have hsum : ∑ a ∈ hit, z a = ∑ a ∈ s, z a :=
    sum_subset (filter_subset _ _) (fun a ha hz => by
      have hn : ¬ 0 < z a := fun h => hz (mem_filter.mpr ⟨ha, h⟩)
      omega)
  have hsq := sum_mul_sq_le_sq_mul_sq hit (fun _ => (1 : ℕ)) z
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hsum] at hsq
  have hsub : (∑ a ∈ hit, z a ^ 2) ≤ ∑ a ∈ s, z a ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ ≤ M * (∑ a ∈ s, z a) ^ 2 := h
    _ ≤ M * (hit.card * ∑ a ∈ hit, z a ^ 2) := Nat.mul_le_mul_left _ hsq
    _ ≤ M * (hit.card * ∑ a ∈ s, z a ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsub)
    _ = _ := by rw [Nat.mul_assoc]

/-- Cover finitely many requests when a sample can offer several routes.
A bound on the second moment of the number of successful routes controls
the number of samples needed in the cover. -/
private theorem exists_second_moment_cover {A E : Type*} [DecidableEq A] (s : Finset A)
    (hs : s.Nonempty) (requests : Finset E) (routes : A → E → ℕ)
    {M r : ℕ} (hM : 0 < M) (hcard : requests.card ≤ 2 ^ r)
    (hpos : ∀ e ∈ requests, 0 < ∑ a ∈ s, routes a e ^ 2)
    (h : ∀ e ∈ requests, s.card * (∑ a ∈ s, routes a e ^ 2) ≤
      M * (∑ a ∈ s, routes a e) ^ 2) :
    ∃ samples ⊆ s, samples.card ≤ M * (r + 1) ∧
      ∀ e ∈ requests, ∃ a ∈ samples, 0 < routes a e :=
  BinaryMaskCover.exists_finite_cover s hs requests (fun a e => 0 < routes a e) hM hcard fun e he =>
    hit_card_of_second_moment s (fun a => routes a e) (hpos e he) (h e he)

private noncomputable def count {A : Type*} [Fintype A] (p : A → Prop) : ℕ := by
  classical exact (univ.filter p).card

private noncomputable def mass {A : Type*} [Fintype A] (p : A → Prop) : ℚ :=
  (count p : ℚ) / Fintype.card A

private theorem count_filter {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    count p = (univ.filter p).card := by
  unfold count
  congr 1
  ext a
  simp

private theorem mass_eq {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    mass p = (∑ a : A, if p a then (1 : ℚ) else 0) / Fintype.card A := by
  rw [mass, count_filter, card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem mass_pi {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] (p : I → A → Prop) :
    mass (fun f : I → A => ∀ i, p i (f i)) = ∏ i, mass (p i) := by
  classical
  have he : (univ.filter fun f : I → A => ∀ i, p i (f i)) =
      Fintype.piFinset (fun i => univ.filter (p i)) := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [mass, count_filter, he, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [mass, count_filter]

private theorem mass_fibers {A D : Type*} [Fintype A] [Fintype D]
    (f : A → D) (s : Finset D) :
    mass (fun a => f a ∈ s) = ∑ d ∈ s, mass (fun a => f a = d) := by
  classical
  have he := card_eq_sum_card_fiberwise (s := univ.filter fun a => f a ∈ s)
    (t := s) (f := f) (fun a ha => (mem_filter.mp ha).2)
  have hfilter (d : D) (hd : d ∈ s) :
      ((univ.filter fun a => f a ∈ s).filter fun a => f a = d) =
        univ.filter (fun a => f a = d) := by
    ext a
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hd, h⟩⟩
  simp only [mass, count_filter, ← sum_div]
  congr 1
  rw [← Nat.cast_sum]
  exact_mod_cast he.trans (sum_congr rfl (fun d hd => congrArg card (hfilter d hd)))

private theorem slot_mass {L : Type*} [Fintype L] [DecidableEq L] (a b : L) (x y : Bool) :
    mass (fun f : L → Bool => f a = x ∧ f b = y) =
      if a = b then if x = y then 1 / 2 else 0 else 1 / 4 := by
  classical
  let s : L → Finset Bool := fun i => if i = a then {x} else univ
  have hs : Fintype.piFinset s = univ.filter fun f : L → Bool => f a = x := by
    ext f
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and, s]
    refine ⟨fun h => by simpa using h a, ?_⟩
    intro h i
    by_cases hi : i = a <;> simp [hi, h]
  have he : (univ.filter fun f : L → Bool => f a = x ∧ f b = y) =
      (Fintype.piFinset s).filter fun f => f b = y := by simp [hs, filter_filter]
  have hcard : Fintype.card (L → Bool) = 2 ^ Fintype.card L := by simp
  rw [mass, count_filter, he, hcard, Nat.cast_pow, Nat.cast_ofNat]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    by_cases hxy : x = y
    · subst y
      rw [ite_eq_left rfl]
      have hm : x ∈ s a := by simp [s]
      rw [Fintype.card_filter_piFinset_eq_of_mem s a hm]
      have hh : (∏ i ∈ (univ : Finset L).erase a, (s i).card) =
          2 ^ (Fintype.card L - 1) := by
        rw [← card_univ (α := L), ← card_erase_of_mem (mem_univ a), ← prod_const]
        exact prod_congr rfl (fun i hi => by simp [s, (mem_erase.mp hi).1])
      rw [hh]
      have hL : 1 ≤ Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
      conv_rhs => rw [show (1 : ℚ) / 2 = (1 : ℚ) / 2 ^ 1 by norm_num]
      rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by positivity) (by positivity), ← pow_add, one_mul,
        Nat.sub_add_cancel hL]
    · rw [ite_eq_right hxy]
      have hy : y ∉ s a := by simp [s, Ne.symm hxy]
      have hz : (Fintype.piFinset s).filter (fun f => f a = y) = ∅ := by
        ext f
        simp only [mem_filter, Fintype.mem_piFinset, notMem_empty, iff_false]
        rintro ⟨hf, heq⟩
        exact hy (heq ▸ hf a)
      rw [hz]
      simp
  · rw [ite_eq_right hab, Fintype.card_filter_piFinset_eq_of_mem s b (by simp [s, Ne.symm hab])]
    have hn : a ∈ (univ : Finset L).erase b := mem_erase.mpr ⟨hab, mem_univ _⟩
    have hf : (∏ i ∈ (univ : Finset L).erase b, (s i).card) = 2 ^ (Fintype.card L - 2) := by
      rw [← prod_erase_mul _ _ hn, show (s a).card = 1 by simp [s], mul_one]
      have hh : (((univ : Finset L).erase b).erase a).card = Fintype.card L - 2 := by
        rw [card_erase_of_mem hn, card_erase_of_mem (mem_univ b), card_univ]
        omega
      rw [← hh, ← prod_const]
      exact prod_congr rfl (fun i hi => by simp [s, (mem_erase.mp hi).1])
    rw [hf]
    have hL : 2 ≤ Fintype.card L := by
      have := card_le_univ ({a, b} : Finset L)
      simpa [hab] using this
    conv_rhs => rw [show (1 : ℚ) / 4 = (1 : ℚ) / 2 ^ 2 by norm_num]
    rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by positivity) (by positivity), ← pow_add, one_mul,
      Nat.sub_add_cancel hL]

abbrev Pass := Fin 21
abbrev Pattern := Pass → Bool
abbrev Pick (l : ℕ) := Pass → Fin l
abbrev Books (I : Type*) (l : ℕ) := I → Pass → Fin l → Bool

def shared {l : ℕ} (x y : Pick l) : Finset Pass :=
  univ.filter fun k => x k = y k

def agreeing (s : Finset Pass) (g : Finset Pattern) : Finset (Pattern × Pattern) :=
  (g ×ˢ g).filter fun uv => ∀ k ∈ s, uv.1 k = uv.2 k

def value {l : ℕ} (b : Pass → Fin l → Bool) (x : Pick l) : Pattern :=
  fun k => b k (x k)

private theorem pattern_pair_mass {l : ℕ} (x y : Pick l) (u v : Pattern) :
    mass (fun b : Pass → Fin l → Bool => value b x = u ∧ value b y = v) =
      if ∀ k ∈ shared x y, u k = v k then (2 : ℚ) ^ (shared x y).card / 4 ^ 21 else 0 := by
  have he : (fun b : Pass → Fin l → Bool => value b x = u ∧ value b y = v) =
      fun b => ∀ k, b k (x k) = u k ∧ b k (y k) = v k := by
    funext b
    simp only [funext_iff, value, forall_and]
  rw [he, mass_pi (fun k (f : Fin l → Bool) => f (x k) = u k ∧ f (y k) = v k)]
  simp_rw [slot_mass]
  by_cases h : ∀ k ∈ shared x y, u k = v k
  · rw [ite_eq_left h]
    have hq (k : Pass) :
        (if x k = y k then if u k = v k then (1 : ℚ) / 2 else 0 else 1 / 4) =
          (if k ∈ shared x y then (2 : ℚ) else 1) / 4 := by
      by_cases hk : x k = y k
      · have hk' : k ∈ shared x y := by simp [shared, hk]
        simp [hk, hk', h k hk']
        norm_num
      · simp [shared, hk]
    simp_rw [hq, prod_div_distrib, prod_ite_mem_eq, prod_const, card_univ, Fintype.card_fin]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨k, hk, huv⟩ := h
    apply prod_eq_zero (mem_univ k)
    have hxy : x k = y k := (mem_filter.mp hk).2
    simp [hxy, huv]

private theorem pattern_mass {l : ℕ} (x : Pick l) (u : Pattern) :
    mass (fun b : Pass → Fin l → Bool => value b x = u) = 1 / 2097152 := by
  have h := pattern_pair_mass x x u u
  norm_num [shared] at h ⊢
  exact h

private theorem row_mass {l : ℕ} (g : Finset Pattern) (x : Pick l) :
    mass (fun b : Pass → Fin l → Bool => value b x ∈ g) = g.card / 2097152 := by
  rw [mass_fibers (fun b : Pass → Fin l → Bool => value b x) g]
  simp_rw [pattern_mass, sum_const, nsmul_eq_mul, mul_one_div]

private theorem row_pair_mass {l : ℕ} (g : Finset Pattern) (x y : Pick l) :
    mass (fun b : Pass → Fin l → Bool => value b x ∈ g ∧ value b y ∈ g) =
      (agreeing (shared x y) g).card * ((2 : ℚ) ^ (shared x y).card / 4 ^ 21) := by
  have h := mass_fibers (fun b : Pass → Fin l → Bool => (value b x, value b y)) (g ×ˢ g)
  simp only [mem_product] at h
  rw [h]
  simp_rw [Prod.ext_iff, pattern_pair_mass, ← sum_filter, sum_const, nsmul_eq_mul, agreeing]

def hits {I : Type*} {l : ℕ} (g : I → Finset Pattern) (b : Books I l) (x : Pick l) : Prop :=
  ∀ i, value (b i) x ∈ g i

private noncomputable def pHit {I : Type*} [Fintype I] (g : I → Finset Pattern) : ℚ :=
  ∏ i, ((g i).card : ℚ) / 2097152

private theorem hit_mass {I : Type*} [Fintype I] [DecidableEq I] {l : ℕ}
    (g : I → Finset Pattern) (x : Pick l) :
    mass (fun b : Books I l => hits g b x) = pHit g := by
  unfold hits pHit
  rw [mass_pi (fun i b => value b x ∈ g i)]
  simp_rw [row_mass]

private theorem hit_pair_mass {I : Type*} [Fintype I] [DecidableEq I] {l : ℕ}
    (g : I → Finset Pattern) (r : ℚ)
    (h : ∀ i (s : Finset Pass), ((agreeing s (g i)).card : ℚ) * 2 ^ s.card ≤
      ((g i).card : ℚ) ^ 2 * r ^ s.card) (x y : Pick l) :
    mass (fun b : Books I l => hits g b x ∧ hits g b y) ≤
      pHit g ^ 2 * (r ^ Fintype.card I) ^ (shared x y).card := by
  let s := shared x y
  simp only [hits, ← forall_and]
  rw [mass_pi (fun i b => value b x ∈ g i ∧ value b y ∈ g i)]
  simp_rw [row_pair_mass]
  have hs (i : I) : ((agreeing s (g i)).card : ℚ) * (2 ^ s.card / 4 ^ 21) ≤
      (((g i).card : ℚ) / 2097152) ^ 2 * r ^ s.card := by
    calc
      _ = (((agreeing s (g i)).card : ℚ) * 2 ^ s.card) / 4 ^ 21 := by ring
      _ ≤ (((g i).card : ℚ) ^ 2 * r ^ s.card) / 4 ^ 21 :=
        div_le_div_of_nonneg_right (h i s) (by positivity)
      _ = _ := by ring
  change (∏ i, ((agreeing s (g i)).card : ℚ) * (2 ^ s.card / 4 ^ 21)) ≤ _
  calc
    _ ≤ ∏ i, (((g i).card : ℚ) / 2097152) ^ 2 * r ^ s.card := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hs i)
    _ = _ := by
      rw [prod_mul_distrib, prod_pow, prod_const, card_univ, ← pow_mul, Nat.mul_comm, pow_mul,
        pHit]

private theorem pick_mass {l : ℕ} (x : Pick l) (s : Finset Pass) :
    (univ.filter (fun y : Pick l => shared x y = s)).card ≤ l ^ (21 - s.card) := by
  have hsub : (univ.filter (fun y : Pick l => shared x y = s)) ⊆
      Fintype.piFinset (fun k : Pass => if k ∈ s then {x k} else univ) := by
    intro y hy
    have he := (mem_filter.mp hy).2
    apply Fintype.mem_piFinset.mpr
    intro k
    by_cases hs : k ∈ s
    · have hk : x k = y k := (mem_filter.mp (he ▸ hs : k ∈ shared x y)).2
      simp [hs, hk]
    · simp [hs]
  apply (card_le_card hsub).trans_eq
  rw [Fintype.card_piFinset]
  calc
    _ = ∏ k : Pass, if k ∈ s then 1 else l := by
      apply prod_congr rfl
      intro k _
      by_cases hk : k ∈ s <;> simp [hk]
    _ = ∏ _ ∈ univ \ s, l := by simp [prod_ite, filter_notMem_eq_sdiff]
    _ = _ := by simp [card_sdiff_of_subset (subset_univ s)]

private theorem weighted_picks {l : ℕ} {R : ℚ} (hR : 0 ≤ R)
    (hlR : 2097152 * R ≤ l) (x : Pick l) : ∑ y : Pick l, R ^ (shared x y).card ≤ 2 * (l : ℚ) ^ 21 := by
  have hgroup (s : Finset Pass) :
      (∑ y ∈ univ.filter (fun y : Pick l => shared x y = s), R ^ (shared x y).card) ≤
        if s = ∅ then (l : ℚ) ^ 21 else (l : ℚ) ^ 21 / 2097152 := by
    calc
      _ = ((univ.filter (fun y : Pick l => shared x y = s)).card : ℚ) * R ^ s.card := by
        trans ∑ _y ∈ univ.filter (fun y : Pick l => shared x y = s), R ^ s.card
        · exact sum_congr rfl (fun _ hy => by rw [(mem_filter.mp hy).2])
        · simp [nsmul_eq_mul]
      _ ≤ (l : ℚ) ^ (21 - s.card) * R ^ s.card := by
        gcongr
        exact_mod_cast pick_mass x s
      _ ≤ _ := by
        have hs : s.card ≤ 21 := (card_le_univ s).trans_eq (Fintype.card_fin 21)
        by_cases hz : s = ∅
        · simp [hz]
        · rw [ite_eq_right hz]
          have hsl : 1 ≤ s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
          have hdiv : R ≤ (l : ℚ) / 2097152 := (le_div_iff₀ (by norm_num)).mpr (by
            rwa [mul_comm])
          calc
            _ ≤ (l : ℚ) ^ (21 - s.card) * ((l : ℚ) / 2097152) ^ s.card := by gcongr
            _ = (l : ℚ) ^ 21 / 2097152 ^ s.card := by
              rw [div_pow, ← mul_div_assoc, ← pow_add, Nat.sub_add_cancel hs]
            _ ≤ _ := by
              gcongr
              exact le_self_pow₀ (by norm_num) (by omega)
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Pick l)))
    (t := (univ : Finset (Finset Pass))) (g := shared x) (fun _ _ => mem_univ _)]
  refine (sum_le_sum (fun s _ => hgroup s)).trans ?_
  rw [← sum_erase_add _ _ (mem_univ (∅ : Finset Pass))]
  have hconst : (∑ s ∈ (univ : Finset (Finset Pass)).erase ∅,
      if s = ∅ then (l : ℚ) ^ 21 else (l : ℚ) ^ 21 / 2097152) = 2097151 * ((l : ℚ) ^ 21 / 2097152) := by
    have he : ((univ : Finset (Finset Pass)).erase ∅).card = 2097151 := by
      norm_num [card_erase_of_mem (mem_univ _), Fintype.card_finset]
    calc
      _ = ∑ _s ∈ (univ : Finset (Finset Pass)).erase ∅, (l : ℚ) ^ 21 / 2097152 :=
        sum_congr rfl (fun s hs => ite_eq_right (mem_erase.mp hs).1)
      _ = _ := by simp [he, nsmul_eq_mul]
  rw [hconst, ite_eq_left rfl]
  nlinarith only [pow_nonneg (show (0 : ℚ) ≤ l by positivity) 21]

private noncomputable def hitsCount {I : Type*} [Fintype I] {l : ℕ}
    (g : I → Finset Pattern) (b : Books I l) : ℕ :=
  count (hits g b)

private theorem first_moment {I : Type*} [Fintype I] [DecidableEq I] {l : ℕ}
    (g : I → Finset Pattern) :
    (∑ b : Books I l, (hitsCount g b : ℚ)) / Fintype.card (Books I l) = (l : ℚ) ^ 21 * pHit g := by
  simp_rw [hitsCount, count_filter, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm, sum_div]
  simp_rw [← mass_eq, hit_mass]
  simp [nsmul_eq_mul, Fintype.card_pi, Nat.cast_pow]

private theorem second_moment {I : Type*} [Fintype I] [DecidableEq I] {l : ℕ}
    (g : I → Finset Pattern) {r : ℚ} (hr : 0 ≤ r) (hl : 2097152 * r ^ Fintype.card I ≤ l)
    (h : ∀ i (s : Finset Pass), ((agreeing s (g i)).card : ℚ) * 2 ^ s.card ≤
      ((g i).card : ℚ) ^ 2 * r ^ s.card) :
    (∑ b : Books I l, (hitsCount g b : ℚ) ^ 2) / Fintype.card (Books I l) ≤
      2 * ((l : ℚ) ^ 21 * pHit g) ^ 2 := by
  have hsq (b : Books I l) : (hitsCount g b : ℚ) ^ 2 =
      ∑ xy : Pick l × Pick l, if hits g b xy.1 ∧ hits g b xy.2 then (1 : ℚ) else 0 := by
    rw [hitsCount, count_filter, ← Nat.cast_pow, pow_two, ← card_product]
    have he : (univ.filter (hits g b)) ×ˢ (univ.filter (hits g b)) =
        univ.filter (fun xy : Pick l × Pick l => hits g b xy.1 ∧ hits g b xy.2) := by
      ext xy
      simp
    rw [he, card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [hsq]
  rw [sum_comm, sum_div]
  simp_rw [← mass_eq]
  calc
    _ ≤ ∑ xy : Pick l × Pick l, pHit g ^ 2 * (r ^ Fintype.card I) ^ (shared xy.1 xy.2).card :=
      sum_le_sum fun xy _ => hit_pair_mass g r h xy.1 xy.2
    _ = pHit g ^ 2 * ∑ x : Pick l, ∑ y : Pick l, (r ^ Fintype.card I) ^ (shared x y).card := by
      rw [Fintype.sum_prod_type, mul_sum]
      simp_rw [mul_sum]
    _ ≤ pHit g ^ 2 * ∑ _x : Pick l, (2 * (l : ℚ) ^ 21) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => weighted_picks (pow_nonneg hr _) hl x)
        (sq_nonneg _)
    _ = _ := by simp [nsmul_eq_mul, Fintype.card_pi, Nat.cast_pow]; ring

/-- A single palette per pass covers every request. The common choice of
sample and the independent indices into its palettes determine a joint route. -/
theorem exists_palettes {I E : Type*} [Fintype I] [DecidableEq I] (requests : Finset E)
    (g : E → I → Finset Pattern) {l b : ℕ} (hl : 0 < l) (hb : requests.card ≤ 2 ^ b)
    {r : ℚ} (hr : 0 ≤ r) (hlr : 2097152 * r ^ Fintype.card I ≤ l)
    (hg : ∀ e ∈ requests, ∀ i, (g e i).Nonempty)
    (h : ∀ e ∈ requests, ∀ i (s : Finset Pass), ((agreeing s (g e i)).card : ℚ) * 2 ^ s.card ≤
      ((g e i).card : ℚ) ^ 2 * r ^ s.card) :
    ∃ palettes : Pass → Finset (I → Bool), (∀ k, (palettes k).card ≤ 2 * (b + 1) * l) ∧
      ∀ e ∈ requests, ∃ route : I → Pattern, (∀ i, route i ∈ g e i) ∧
        ∀ k, (fun i => route i k) ∈ palettes k := by
  have hm (e : E) (he : e ∈ requests) :
      Fintype.card (Books I l) * (∑ a : Books I l, hitsCount (g e) a ^ 2) ≤
        2 * (∑ a : Books I l, hitsCount (g e) a) ^ 2 := by
    have hs := second_moment (g e) hr hlr (h e he)
    rw [← first_moment (g e), div_pow] at hs
    have hd : (0 : ℚ) < Fintype.card (Books I l) := by exact_mod_cast Fintype.card_pos
    have hh : (Fintype.card (Books I l) : ℚ) * (∑ a : Books I l, (hitsCount (g e) a : ℚ) ^ 2) ≤
        2 * (∑ a : Books I l, (hitsCount (g e) a : ℚ)) ^ 2 := by
      calc
        _ = ((∑ a : Books I l, (hitsCount (g e) a : ℚ) ^ 2) / Fintype.card (Books I l)) *
              (Fintype.card (Books I l) : ℚ) ^ 2 := by field_simp
        _ ≤ _ := (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (by field_simp)
    exact_mod_cast hh
  have hpos (e : E) (he : e ∈ requests) :
      0 < ∑ a : Books I l, hitsCount (g e) a ^ 2 := by
    have hp : 0 < pHit (g e) := Finset.prod_pos fun i _ =>
      div_pos (by exact_mod_cast (hg e he i).card_pos) (by norm_num)
    have hs : 0 < ∑ a : Books I l, (hitsCount (g e) a : ℚ) := by
      have hh := first_moment (l := l) (g e)
      have hprod : 0 < (l : ℚ) ^ 21 * pHit (g e) := by positivity
      rw [← hh] at hprod
      exact (div_pos_iff.mp hprod).elim And.left (fun h => (not_lt_of_ge (by positivity) h.2).elim)
    have hne : ∃ a : Books I l, 0 < hitsCount (g e) a := by
      by_contra! hz
      simp [fun a => Nat.eq_zero_of_le_zero (hz a)] at hs
    obtain ⟨a, ha⟩ := hne
    exact (Nat.pow_pos (n := 2) ha).trans_le (single_le_sum (f := fun a => hitsCount (g e) a ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ a))
  obtain ⟨samples, _, hsize, hcover⟩ := exists_second_moment_cover
    (univ : Finset (Books I l)) univ_nonempty requests (fun a e => hitsCount (g e) a)
    (M := 2) (by decide) hb (fun e he => hpos e he) (fun e he => hm e he)
  let palettes (k : Pass) := samples.biUnion fun a =>
    (univ : Finset (Fin l)).image (fun j i => a i k j)
  refine ⟨palettes, ?_, ?_⟩
  · intro k
    refine (card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ _a ∈ samples, l := sum_le_sum fun _ _ => card_image_le.trans_eq (by simp)
      _ ≤ _ := by simpa [nsmul_eq_mul] using Nat.mul_le_mul_right l hsize
  · intro e he
    obtain ⟨a, has, ha⟩ := hcover e he
    rw [hitsCount, count_filter, card_pos] at ha
    obtain ⟨j, hj⟩ := ha
    exact ⟨fun i => value (a i) j, (mem_filter.mp hj).2, fun k =>
      mem_biUnion.mpr ⟨a, has, mem_image_of_mem _ (mem_univ (j k))⟩⟩

end Rubik.JointCover
