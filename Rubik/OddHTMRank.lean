module

public import Rubik.OddHTMStabilizer
import Mathlib.Tactic

/-! The stabilizer chain gives dense bitmap indices for each subgroup element. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.StabilizerChain

def rank : StabilizerChain → PositionPerm → Option ℕ
  | [], p => if stickerSignature p == stickerSignature 1 then some 0 else none
  | level :: tail, p => do
    let i ← level.reps.findFinIdx? (fun r => (r level.pivot).val == (p level.pivot).val)
    let j ← rank tail (level.reps[i.val]⁻¹ * p)
    return i.val * order tail + j

def unrank : StabilizerChain → ℕ → PositionPerm
  | [], _ => 1
  | level :: tail, n =>
    level.reps[n / order tail]?.getD 1 * unrank tail (n % order tail)

theorem rank_sound (chain : StabilizerChain) (p : PositionPerm) {n : ℕ}
    (h : rank chain p = some n) :
    p ∈ products chain ∧ n < order chain ∧ unrank chain n = p := by
  induction chain generalizing p n with
  | nil =>
    unfold rank at h
    split at h
    · rename_i he
      have hp := stickerSignature_inj (beq_iff_eq.mp he)
      have hn : 0 = n := Option.some.inj h
      subst n
      exact ⟨hp, by decide, hp.symm⟩
    · contradiction
  | cons level tail ih =>
    cases hidx : level.reps.findFinIdx? (fun r => (r level.pivot).val == (p level.pivot).val) with
    | none => simp [rank, hidx] at h
    | some i =>
      let q := level.reps[i.val]⁻¹ * p
      unfold rank at h
      rw [hidx] at h
      change (rank tail q).bind (fun j => some (i.val * order tail + j)) = some n at h
      cases he : rank tail q with
      | none => simp [he] at h
      | some j =>
        rw [he] at h
        have hn : i.val * order tail + j = n := Option.some.inj h
        obtain ⟨hprod, hj, hrec⟩ := ih q he
        refine ⟨⟨level.reps[i.val], List.getElem_mem i.isLt, q, hprod, by dsimp [q]; group⟩, ?_, ?_⟩
        · rw [← hn]
          have hmul := Nat.mul_le_mul_right (order tail) i.isLt
          rw [Nat.succ_mul] at hmul
          change i.val * order tail + j < level.reps.length * order tail
          omega
        · have hpos : 0 < order tail := Nat.zero_lt_of_lt hj
          have hd : n / order tail = i.val := by
            rw [← hn, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj, zero_add]
          have hm : n % order tail = j := by
            rw [← hn]
            calc
              _ = j % order tail := by simp [Nat.add_mod]
              _ = j := Nat.mod_eq_of_lt hj
          rw [unrank, hd, hm, List.getElem?_eq_getElem i.isLt, Option.getD_some, hrec]
          dsimp [q]
          group

theorem rank_complete (chain : StabilizerChain) (hs : separated chain = true)
    (p : PositionPerm) (hp : p ∈ products chain) :
    ∃ n, rank chain p = some n := by
  induction chain generalizing p with
  | nil =>
    change p = 1 at hp
    subst p
    exact ⟨0, by simp [rank]⟩
  | cons level tail ih =>
    simp only [separated, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
    obtain ⟨⟨hkeys, hfix⟩, ht⟩ := hs
    obtain ⟨r, hr, q, hq, rfl⟩ := hp
    let p := r * q
    have hp : p level.pivot = r level.pivot := by
      change r (q level.pivot) = _
      rw [products_fix tail (fun s h => Subtype.ext (beq_iff_eq.mp (hfix s h))) hq]
    let matching := fun s : PositionPerm => (s level.pivot).val == (p level.pivot).val
    have hsome : (level.reps.findFinIdx? matching).isSome :=
      List.isSome_findFinIdx?.trans (List.any_eq_true.mpr ⟨r, hr, by simp [matching, hp]⟩)
    cases he : level.reps.findFinIdx? matching with
    | none => rw [he] at hsome; exact Bool.noConfusion hsome
    | some i =>
      obtain ⟨a, ha, hrep⟩ := List.mem_iff_getElem.mp hr
      have htest := (List.findFinIdx?_eq_some_iff.mp he).1
      have hs : (level.reps[i.val] level.pivot).val = (r level.pivot).val := by
        simpa only [matching, beq_iff_eq, hp, Fin.getElem_fin] using htest
      have hka : ((level.reps.map fun p => (p level.pivot).val)[i.val]'(by simp)) =
          ((level.reps.map fun p => (p level.pivot).val)[a]'(by simp [ha])) := by
        simpa only [List.getElem_map, hrep] using hs
      have hir := hkeys.getElem_inj.mp hka
      have hi : level.reps[i.val] = r := by
        simpa only [hir] using hrep
      have hq' : level.reps[i.val]⁻¹ * p = q := by rw [hi]; dsimp [p]; group
      obtain ⟨n, hn⟩ := ih ht q hq
      exact ⟨i.val * order tail + n, by
        change rank (level :: tail) p = _
        unfold rank
        rw [show level.reps.findFinIdx? (fun r => (r level.pivot).val == (p level.pivot).val) = some i from he]
        change (rank tail (level.reps[i.val]⁻¹ * p)).bind (fun j => some (i.val * order tail + j)) = _
        rw [hq', hn]
        rfl⟩

theorem rank_eq_imp_eq (chain : StabilizerChain) {p q : PositionPerm} {n : ℕ}
    (hp : rank chain p = some n) (hq : rank chain q = some n) : p = q :=
  (rank_sound chain p hp).2.2.symm.trans (rank_sound chain q hq).2.2

end Rubik.Cube.Odd.HTM.StabilizerChain
