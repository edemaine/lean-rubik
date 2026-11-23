module

public import Rubik.CenterGreedy
import Mathlib.Tactic

/-! The 4,000-cycle single-pass universal schedule (§4.3). -/

@[expose] public section

namespace Rubik.Cube

open Network
open scoped List

def centerTriplesAt (a : Fin 24) : List CenterTriple := do
  let b ← List.finRange 24
  let c ← List.finRange 24
  let t := (a, b, c)
  if usableTriple t then [t] else []

def triplePermutation (t : CenterTriple) : Equiv.Perm (Fin 24) := cycle t.1 t.2.1 t.2.2

def centerGreedySchedule : List (Equiv.Perm (Fin 24)) :=
  usableCenterTriples.map triplePermutation

theorem centerGreedySchedule_length : centerGreedySchedule.length = 4000 := by
  rw [centerGreedySchedule, List.length_map, usableCenterTriples_length]

private theorem centerTriplesAt_mem {a b c : Fin 24} (hab : a < b) (hac : a < c)
    (hbc : b ≠ c) (hf : orbitTarget a ≠ orbitTarget b) : (a, b, c) ∈ centerTriplesAt a := by
  have hfaces : a.val / 4 ≠ b.val / 4 := by
    intro he
    exact hf (Fin.ext (by simpa only [orbitTarget_val] using he))
  have ht : usableTriple (a, b, c) = true := by simp [usableTriple, hab, hac, hbc, hfaces]
  simp only [centerTriplesAt, List.bind_eq_flatMap, List.mem_flatMap]
  exact ⟨b, List.mem_finRange b, c, List.mem_finRange c, by simp [ht]⟩

private theorem index_on_later_face {a c d : Fin 24} (hac : a < c)
    (hdiff : orbitTarget a ≠ orbitTarget c) (hd : orbitTarget d = orbitTarget c) : a < d := by
  have hne : a.val / 4 ≠ c.val / 4 := by
    intro h
    exact hdiff (Fin.ext (by simpa only [orbitTarget_val] using h))
  have he : d.val / 4 = c.val / 4 := by
    simpa only [orbitTarget_val] using congrArg Fin.val hd
  change a.val < c.val at hac
  change a.val < d.val
  omega

private def nextOnFace (c : Fin 24) : Fin 24 :=
  ⟨4 * (c.val / 4) + (c.val + 1) % 4, by have := c.isLt; omega⟩

private theorem nextOnFace_ne (c : Fin 24) : nextOnFace c ≠ c := by
  intro he
  have hv := congrArg Fin.val he
  dsimp [nextOnFace] at hv
  omega

private theorem nextOnFace_color (c : Fin 24) : orbitTarget (nextOnFace c) = orbitTarget c := by
  apply Fin.ext
  simp only [orbitTarget_val, nextOnFace]
  omega

private def suffix (n : ℕ) : List (Equiv.Perm (Fin 24)) :=
  (((List.finRange 24).drop n).flatMap centerTriplesAt).map triplePermutation

private theorem suffix_cons {n : ℕ} (hn : n < 24) :
    suffix n = (centerTriplesAt ⟨n, hn⟩).map triplePermutation ++ suffix (n + 1) := by
  unfold suffix
  conv_lhs => rw [List.drop_eq_getElem_cons (by simpa using hn)]
  simp

/-- Every balanced orbit can be solved by a subsequence of the 4,000 cycles
ordered by their least wire. The moves used are bounded by half the number
of incorrectly colored stickers. -/
theorem centerGreedySchedule_sorts (q : Fin 24 → Color) (hq : Balanced orbitTarget q) :
    ∃ word : List (Equiv.Perm (Fin 24)), word <+ centerGreedySchedule ∧
      permute (eval id word) q = orbitTarget ∧ 2 * word.length ≤ (wrong orbitTarget q).card := by
  have solve (n fuel : ℕ) (hfuel : 24 - n ≤ fuel) (q : Fin 24 → Color)
      (hb : Balanced orbitTarget q) (hprev : ∀ k : Fin 24, k.val < n → q k = orbitTarget k) :
      ∃ word : List (Equiv.Perm (Fin 24)), word <+ suffix n ∧
        permute (eval id word) q = orbitTarget ∧ 2 * word.length ≤ (wrong orbitTarget q).card := by
    induction fuel generalizing n q with
    | zero =>
      refine ⟨[], List.nil_sublist _, ?_, by simp⟩
      funext k
      exact hprev k (by have := k.isLt; omega)
    | succ fuel ih =>
      by_cases hn : n < 24
      · let a : Fin 24 := ⟨n, hn⟩
        have hnext : 24 - (n + 1) ≤ fuel := by omega
        by_cases ha : q a = orbitTarget a
        · have hfixed (k : Fin 24) (hk : k.val < n + 1) : q k = orbitTarget k := by
            by_cases hlt : k.val < n
            · exact hprev k hlt
            · have hka : k = a := Fin.ext (by dsimp [a]; omega)
              simpa only [hka] using ha
          obtain ⟨word, hw, hsolve, hlen⟩ := ih (n + 1) hnext q hb hfixed
          rw [suffix_cons hn]
          exact ⟨word, hw.trans (List.sublist_append_right _ _), hsolve, hlen⟩
        · let allowed (p : Equiv.Perm (Fin 24)) := ∃ b c, a < b ∧ a < c ∧ b ≠ c ∧
            orbitTarget a ≠ orbitTarget b ∧ p = cycle a b c
          have hgreater (b : Fin 24) (hab : orbitTarget a ≠ orbitTarget b)
              (hbad : q b ≠ orbitTarget b) : a < b := by
            have hne : a.val ≠ b.val := fun h => hab (congrArg orbitTarget (Fin.ext h))
            have hno : ¬ b.val < n := fun h => hbad (hprev b h)
            change n < b.val
            change n ≠ b.val at hne
            omega
          have hhelper (c : Fin 24) (hface : orbitTarget a ≠ orbitTarget c)
              (hbad : q c ≠ orbitTarget c) :
              ∃ d, d ≠ c ∧ orbitTarget d = orbitTarget c ∧ allowed (cycle a d c) := by
            let d := nextOnFace c
            have hdc := nextOnFace_color c
            have hne := nextOnFace_ne c
            have hac := hgreater c hface hbad
            exact ⟨d, hne, hdc, d, c, index_on_later_face hac hface hdc, hac, hne,
              fun e => hface (e.trans hdc), rfl⟩
          obtain ⟨p, _, hallowed, hdec, hsub, hgood⟩ := greedy_step_at hb a ha allowed hhelper
            (fun b c hab hac hbc hbadb hbadc => ⟨b, c, hgreater b hab hbadb,
              hgreater c hac hbadc, fun e => hbc (congrArg orbitTarget e), hab, rfl⟩)
          have hfixed (k : Fin 24) (hk : k.val < n + 1) : permute p q k = orbitTarget k := by
            by_cases hlt : k.val < n
            · by_contra hbad
              have hm : k ∈ wrong orbitTarget q := hsub (by simp [wrong, hbad])
              simp [wrong, hprev k hlt] at hm
            · have hka : k = a := Fin.ext (by dsimp [a]; omega)
              simpa only [hka] using hgood
          obtain ⟨word, hw, hsolve, hlen⟩ := ih (n + 1) hnext (permute p q)
            (balanced_permute orbitTarget q hb p) hfixed
          obtain ⟨b, c, hab, hac, hbc, hface, he⟩ := hallowed
          have hp : p ∈ (centerTriplesAt a).map triplePermutation := by
            exact List.mem_map.mpr ⟨(a, b, c), centerTriplesAt_mem hab hac hbc hface, he.symm⟩
          rw [suffix_cons hn]
          refine ⟨p :: word, (List.singleton_sublist.mpr hp).append hw, ?_, ?_⟩
          · simpa [eval_cons] using hsolve
          · simp only [List.length_cons]
            omega
      · refine ⟨[], List.nil_sublist _, ?_, by simp⟩
        funext k
        exact hprev k (by have := k.isLt; omega)
  have he : suffix 0 = centerGreedySchedule := rfl
  rw [← he]
  exact solve 0 24 (by decide) q hq (by omega)

end Rubik.Cube
