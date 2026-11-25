module

public import Rubik.OddHTMPhaseSolution
import Mathlib.Tactic

/-! Check saved solution words for individual positions of a phase-one coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

open CosetBitmap

private def phaseLabelNumber : Option Axis → Nat
  | none => 0
  | some .x => 1
  | some .y => 2
  | some .z => 3

private theorem phaseLabelNumber_injective : Function.Injective phaseLabelNumber := by
  intro a b h
  cases a <;> cases b
  · rfl
  · rename_i b
    cases b <;> cases h
  · rename_i a
    cases a <;> cases h
  · rename_i a b
    cases a <;> cases b <;> simp_all [phaseLabelNumber]

def packedPhaseLabel (i : Fin 54) : Nat := 41238887899874547790369859471535 / 4 ^ i.val % 4

private theorem packedPhaseLabel_spec (i : Fin 54) :
    packedPhaseLabel i = phaseLabelNumber (phaseLabel (stickerAt i)) := by
  fin_cases i <;> decide +kernel

def checkPhaseLabels (images : Nat) : Bool :=
  (List.finRange 54).all (fun i => packedPhaseLabel (imageAt images i) == packedPhaseLabel i)

theorem checkPhaseLabels_sound {bits : Nat} {images : Images} {p : PositionPerm}
    (hb : ImageBits bits images) (hp : Matches images p) (h : checkPhaseLabels bits = true) :
    p ∈ phaseStabilizer := by
  intro s
  obtain ⟨i, rfl⟩ := stickerAt_surjective s
  have hEq := beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))
  rw [packedPhaseLabel_spec, packedPhaseLabel_spec, hb.image_eq, hp] at hEq
  exact phaseLabelNumber_injective hEq

private theorem decodeWord_append (m n base word : Nat) (hb : base < 32 ^ m) :
    decodeWord (m + n) (base + 32 ^ m * word) = decodeWord m base ++ decodeWord n word := by
  induction m generalizing base with
  | zero =>
    have he : base = 0 := by simp at hb; exact hb
    simp [he, decodeWord]
  | succ m ih =>
    rw [Nat.succ_add, decodeWord, decodeWord, List.cons_append, pow_succ, Nat.mul_right_comm _ 32 word,
      Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by decide : 0 < 32)]
    rw [ih (base / 32) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mpr (by rwa [← pow_succ]))]

def checkCosetPoint (budget baseLen baseCode wordLen wordCode : Nat) (q : DensePhaseTwo) : Bool :=
  let images := routedWordImages (baseLen + wordLen) (baseCode + 32 ^ baseLen * wordCode)
  decide (baseCode < 32 ^ baseLen) && decide (wordLen ≤ budget) && checkPhaseLabels images &&
    (packedPhaseRanks images == (q.1.val, q.2.1.val, q.2.2.val))

/-- A saved word reaches the recorded phase-two coordinate from the coset representative. -/
theorem checkCosetPoint_sound {budget baseLen baseCode wordLen wordCode : Nat} {q : DensePhaseTwo}
    (check : checkCosetPoint budget baseLen baseCode wordLen wordCode q = true)
    (g : preservedPhase) (coords : rowCoords g = q) :
    CosetHit (eval action ((decodeWord baseLen baseCode).map turnAt)) budget g.val := by
  let base := decodeWord baseLen baseCode
  let word := decodeWord wordLen wordCode
  let images := routedWordImages (baseLen + wordLen) (baseCode + 32 ^ baseLen * wordCode)
  simp only [checkCosetPoint, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at check
  obtain ⟨⟨⟨hb, hw⟩, hlabel⟩, hcoords⟩ := check
  have hb' : ImageBits images (wordImages (base ++ word)) := by
    rw [← decodeWord_append baseLen wordLen baseCode wordCode hb]
    exact routedWordImages_spec _ _
  have hmatch := word_matches (base ++ word)
  have hreach (w : List Turn) : eval action w ∈ cubeGroup := by
    induction w with
    | nil => rw [eval_nil]; exact one_mem _
    | cons t ts ih =>
      rw [eval_cons]
      exact mul_mem ih (Subgroup.subset_closure (List.mem_map.mpr ⟨t, mem_turns t, rfl⟩))
  let p : preservedPhase := ⟨eval action ((base ++ word).map turnAt),
    hreach _, checkPhaseLabels_sound hb' hmatch hlabel⟩
  have hr := packedPhaseRanks_eq hb' (g := p) hmatch
  rw [hcoords, ← coords] at hr
  have he : rowCoords p = rowCoords g :=
    Prod.ext (Fin.ext (congrArg Prod.fst hr).symm)
      (Prod.ext (Fin.ext (congrArg (fun x : Nat × Nat × Nat => x.2.1) hr).symm)
        (Fin.ext (congrArg (fun x : Nat × Nat × Nat => x.2.2) hr).symm))
  have hpg : p = g := (densePhaseTwo.injective.comp phaseCoordinates_bijective.1) he
  apply cosetHit_iff.mpr
  refine ⟨g.property.2, word.map turnAt, ?_, ?_⟩
  · simpa only [word, List.length_map, decodeWord_length] using hw
  · rw [← hpg]
    change eval action (word.map turnAt) * eval action (base.map turnAt) = eval action ((base ++ word).map turnAt)
    rw [List.map_append, eval_append]

end Rubik.Cube.Odd.HTM.WordCertificate
