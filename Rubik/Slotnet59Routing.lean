module

public import Rubik.Slotnet59First
import Mathlib.Tactic

/-! Combine the three certified pair networks with the ternary split. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open Network TwoOptionNetwork

private theorem routes_append {S : Type*} (first last : List (Bool → Equiv.Perm S))
    {input mid output : S} (hfirst : Routes first input mid) (hlast : Routes last mid output) :
    Routes (first ++ last) input output := by
  induction first generalizing input with
  | nil => simpa [Routes] using hfirst ▸ hlast
  | cons t ts ih =>
    obtain ⟨b, hb⟩ := hfirst
    exact ⟨b, ih hb⟩

private theorem color_routes_perm {C : Type*} (ts : List OneTurnStage)
    (fixed : Fin 24 → Prop)
    (hfixed : ∀ t ∈ ts, ∀ b i, fixed i → t.wirePerm b i = i)
    {input output : Fin 24 → C} (h : Routes (ts.map colorOption) input output) :
    ∃ p : Equiv.Perm (Fin 24), output = input ∘ p ∧ ∀ i, fixed i → p i = i := by
  induction ts generalizing input with
  | nil =>
    change input = output at h
    subst output
    exact ⟨1, rfl, fun _ _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨b, hb⟩ := h
    obtain ⟨v, hv, hfix⟩ := ih (fun u hu => hfixed u (List.mem_cons_of_mem _ hu)) hb
    refine ⟨v.trans (t.wirePerm b).symm, ?_, ?_⟩
    · rw [hv, colorOption_action]
      rfl
    · intro i hi
      change (t.wirePerm b).symm (v i) = i
      rw [hfix i hi, Equiv.symm_apply_eq, hfixed t List.mem_cons_self b i hi]

private theorem color_routes_reorders {C : Type*} (ts : List OneTurnStage)
    {input output : Fin 24 → C} (h : Routes (ts.map colorOption) input output) :
    Reorders input output := by
  obtain ⟨p, hp, _⟩ := color_routes_perm ts (fun _ => False) (fun _ _ _ _ h => h.elim) h
  exact ⟨p, hp⟩

private def firstColor (g : Fin 3) (c : Color) : Bool := c.val == 2 * g.val

private theorem groupMask_bit (g : Fin 3) (pattern : BitVec 8) (i : Fin 24) :
    (groupMask g pattern).getLsbD i.val =
      ((i.val / 8 == g.val) && pattern.getLsbD (i.val % 8)) := by
  rw [groupMask, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft]
  simp only [i.isLt, decide_true, Bool.true_and]
  by_cases h : i.val / 8 = g.val
  · have hle : 8 * g.val ≤ i.val := by omega
    have hmod : i.val - 8 * g.val = i.val % 8 := by omega
    simp [h, hle, hmod, BitVec.getLsbD]
  · have hfalse : (i.val / 8 == g.val) = false :=
      Bool.eq_false_of_not_eq_true (fun he => h (beq_iff_eq.mp he))
    rw [hfalse, Bool.false_and]
    by_cases hlt : 8 * g.val ≤ i.val
    · have ht : 8 ≤ i.val - 8 * g.val := by omega
      have hb := BitVec.getLsbD_of_ge pattern (i.val - 8 * g.val) ht
      simpa [hlt, BitVec.getLsbD] using hb
    · simp [hlt]

private theorem grouped (q : Fin 24 → Color) (h : groupChoices q = groupTarget) (i : Fin 24) :
    (q i).val / 2 = i.val / 8 := by
  have hx := congrArg (fun p : BitVec 24 × BitVec 24 => p.1.getLsbD i.val) h
  have hy := congrArg (fun p : BitVec 24 × BitVec 24 => p.2.getLsbD i.val) h
  change (pack (firstMask ∘ q)).getLsbD i.val = (groupMask 0 255).getLsbD i.val at hx
  change (pack (secondMask ∘ q)).getLsbD i.val = (groupMask 1 255).getLsbD i.val at hy
  rw [getLsbD_pack, groupMask_bit] at hx hy
  have hones : (255 : BitVec 8).getLsbD (i.val % 8) = true := by
    change (BitVec.allOnes 8).getLsbD (i.val % 8) = true
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true (by omega)
  simp only [hones, Bool.and_true, Function.comp_apply, firstMask, secondMask] at hx hy
  have hi := i.isLt
  have hc := (q i).isLt
  by_cases h₀ : i.val / 8 = 0
  · simpa [h₀] using hx
  · by_cases h₁ : i.val / 8 = 1
    · simpa [h₁] using hy
    · have he₀ : (q i).val / 2 ≠ 0 := by simpa [h₀] using hx
      have he₁ : (q i).val / 2 ≠ 1 := by simpa [h₁] using hy
      omega

private def groupOffset (g : Fin 3) (j : Fin 8) : Fin 24 :=
  ⟨8 * g.val + j.val, by have := g.isLt; have := j.isLt; omega⟩

private theorem pack_firstColor (g : Fin 3) (q : Fin 24 → Color)
    (hg : ∀ i, (q i).val / 2 = i.val / 8) :
    pack (firstColor g ∘ q) = groupMask g (pack (firstColor g ∘ q ∘ groupOffset g)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 24 := ⟨i, hi⟩
  change (pack (firstColor g ∘ q)).getLsbD j.val =
    (groupMask g (pack (firstColor g ∘ q ∘ groupOffset g))).getLsbD j.val
  rw [getLsbD_pack, groupMask_bit]
  by_cases h : j.val / 8 = g.val
  · have he : groupOffset g ⟨j.val % 8, by omega⟩ = j := Fin.ext (by
      change 8 * g.val + j.val % 8 = j.val
      omega)
    rw [getLsbD_pack (i := ⟨j.val % 8, by omega⟩)]
    simp only [Function.comp_apply, he, h, beq_self_eq_true, Bool.true_and]
  · have hne : (q j).val ≠ 2 * g.val := by have hj := hg j; omega
    have hfalse : (j.val / 8 == g.val) = false :=
      Bool.eq_false_of_not_eq_true (fun he => h (beq_iff_eq.mp he))
    rw [hfalse, Bool.false_and]
    exact Bool.eq_false_of_not_eq_true (fun he => hne (beq_iff_eq.mp he))

private theorem groupMask_cpop (g : Fin 3) (x : BitVec 8) :
    (groupMask g x).cpop.toNat = x.cpop.toNat := by
  have h : groupMask g x =
      ((0 : BitVec (16 - 8 * g.val)) ++ x ++ (0 : BitVec (8 * g.val))).cast (by
        have := g.isLt
        omega) := by
    fin_cases g <;> apply BitVec.eq_of_toNat_eq <;> simp [groupMask, BitVec.toNat_append] <;>
      have hx := x.isLt <;> norm_num [Nat.shiftLeft_eq] at * <;> omega
  rw [h]
  simp [BitVec.toNat_cpop_append]

private theorem orbitTarget_val (i : Fin 24) : (orbitTarget i).val = i.val / 4 := by
  fin_cases i <;> decide

private theorem firstColor_count (g : Fin 3) :
    (pack (firstColor g ∘ orbitTarget)).cpop.toNat = 4 := by
  fin_cases g <;> decide +kernel

/-- Complete one pair of colors, keeping other groups in their previous state. -/
private theorem finish_group (g : Fin 3) (q : Fin 24 → Color)
    (hr : Reorders orbitTarget q) (hg : ∀ i, (q i).val / 2 = i.val / 8) :
    ∃ r, Routes ((pairStages g).map colorOption) q r ∧
      (∀ i, (r i).val / 2 = i.val / 8) ∧
      ∀ i, r i = if i.val / 8 = g.val then orbitTarget i else q i := by
  let x := pack (firstColor g ∘ q ∘ groupOffset g)
  have hx : pack (firstColor g ∘ q) = groupMask g x := pack_firstColor g q hg
  have hcount := (hr.cpop_pack (firstColor g)).trans (firstColor_count g)
  rw [hx, groupMask_cpop] at hcount
  obtain ⟨r, hroutes, hresult⟩ := pair_routes_coloring g (firstColor g) q x hcount hx
  have hother (i : Fin 24) (hi : i.val / 8 ≠ g.val) : r i = q i :=
    pair_routes_fixes g hroutes (by simpa [inGroup] using hi)
  obtain ⟨v, hv, hfix⟩ := color_routes_perm (pairStages g) (fun i => i.val / 8 ≠ g.val)
    (fun t ht b i hi => pair_stage_fixes g ht b (by simpa [inGroup] using hi)) hroutes
  have hgroup (i : Fin 24) : (r i).val / 2 = i.val / 8 := by
    by_cases hi : i.val / 8 = g.val
    · have hvi : (v i).val / 8 = g.val := by
        by_contra hbad
        have he := v.injective (hfix (v i) hbad)
        exact hbad (he.symm ▸ hi)
      rw [hv, Function.comp_apply, hg, hvi, hi]
    · rw [hother i hi, hg]
  refine ⟨r, hroutes, hgroup, fun i => ?_⟩
  by_cases hi : i.val / 8 = g.val
  · rw [ite_eq_left hi]
    have hb := congrArg (fun a : BitVec 24 => a.getLsbD i.val) hresult
    rw [getLsbD_pack, groupMask_bit] at hb
    have hbit : (15 : BitVec 8).getLsbD (i.val % 8) = decide (i.val % 8 < 4) := by
      have ht : i.val % 8 < 8 := by omega
      interval_cases (i.val % 8) <;> decide
    simp only [hi, beq_self_eq_true, Bool.true_and, hbit, Function.comp_apply, firstColor] at hb
    apply Fin.ext
    rw [orbitTarget_val]
    have hq := hgroup i
    by_cases hmod : i.val % 8 < 4
    · have hval : (r i).val = 2 * g.val := by simpa [hmod] using hb
      omega
    · have hval : (r i).val ≠ 2 * g.val := by simpa [hmod] using hb
      omega
  · rw [ite_eq_right hi, hother i hi]

/-- The 38-stage ternary coverage certificate suffices for the complete orbit sorter. -/
theorem sorts (cover : FirstCover) (q : Fin 24 → Color) (hq : Reorders orbitTarget q) :
    Routes (stages.map colorOption) q orbitTarget := by
  obtain ⟨a, ha, hag⟩ := first_routes_coloring cover q hq
  have hra := hq.trans (color_routes_reorders _ ha)
  obtain ⟨b, hb, hbg, hbf⟩ := finish_group 0 a hra (grouped a hag)
  have hrb := hra.trans (color_routes_reorders _ hb)
  obtain ⟨c, hc, hcg, hcf⟩ := finish_group 1 b hrb hbg
  have hrc := hrb.trans (color_routes_reorders _ hc)
  obtain ⟨d, hd, _, hdf⟩ := finish_group 2 c hrc hcg
  have hd' : d = orbitTarget := by
    funext i
    rw [hdf, hcf, hbf]
    have hi : i.val / 8 < 3 := by have := i.isLt; omega
    interval_cases (i.val / 8) <;> simp
  have hstages : stages = firstStages ++ pairStages 0 ++ pairStages 1 ++ pairStages 2 := by
    rfl
  rw [hstages, List.map_append, List.map_append, List.map_append, ← hd']
  exact routes_append _ _ (routes_append _ _ (routes_append _ _ ha hb) hc) hd

end Rubik.Cube.Slotnet59
