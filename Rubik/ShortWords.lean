module

public import Rubik.Word
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Short representatives in finite permutation groups. -/

@[expose] public section

namespace Rubik

/-- A word in a finite group can be shortened to fewer letters than the order
of the group, using only letters that occur in the original word. -/
theorem shorten {M G : Type*} [Group G] [Fintype G] (move : M → G) (word : List M) :
    ∃ short : List M, eval move short = eval move word ∧
      short.length < Fintype.card G ∧ ∀ m ∈ short, m ∈ word := by
  classical
  let n := word.length
  have hn : word.length ≤ n := le_rfl
  clear_value n
  induction n using Nat.strong_induction_on generalizing word with
  | ind n ih =>
    by_cases h : word.length < Fintype.card G
    · exact ⟨word, rfl, h, fun _ hm => hm⟩
    let pre := fun i : Fin (word.length + 1) => eval move (word.take i.val)
    have hnot : ¬ Function.Injective pre := by
      intro hinj
      have hcard := Fintype.card_le_of_injective pre hinj
      rw [Fintype.card_fin] at hcard
      omega
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnot
    have reduce (a b : Fin (word.length + 1)) (hab : a < b) (heq : pre a = pre b) :
        ∃ short : List M, eval move short = eval move word ∧
          short.length < Fintype.card G ∧ ∀ m ∈ short, m ∈ word := by
      let smaller := word.take a.val ++ word.drop b.val
      have hlength : smaller.length < n := by
        have ha := a.isLt
        have hb := b.isLt
        have hab' : a.val < b.val := hab
        simp [smaller, List.length_take, List.length_drop]
        omega
      obtain ⟨short, hshort, hcard, hmem⟩ := ih smaller.length hlength smaller le_rfl
      refine ⟨short, hshort.trans ?_, hcard, ?_⟩
      · change eval move (word.take a.val ++ word.drop b.val) = eval move word
        rw [eval_append, show eval move (word.take a.val) = eval move (word.take b.val) from heq,
          ← eval_append, List.take_append_drop]
      · intro m hm
        rcases List.mem_append.mp (hmem m hm) with hm' | hm'
        · exact List.mem_of_mem_take hm'
        · exact List.mem_of_mem_drop hm'
    rcases lt_or_gt_of_ne hne with hij' | hij'
    · exact reduce i j hij' hij
    · exact reduce j i hij' hij.symm

end Rubik
