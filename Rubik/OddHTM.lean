module

public import Rubik.OddOrientation
public meta import Rubik.OddOrientation
public import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! The canonical half-turn-metric language used by the 3×3 diameter search. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

abbrev Turn := Face × Angle
abbrev PositionPerm := Equiv.Perm (Sticker 0)

def turn (t : Turn) : Move 0 := (t.1.1, some (0, t.1.2), t.2)

def action (t : Turn) : PositionPerm := permutation (turn t)

def turns : List Turn :=
  [Axis.x, .y, .z].flatMap fun a => [true, false].flatMap fun b =>
    [Angle.positive, .half, .negative].map fun θ => ((a, b), θ)

theorem mem_turns (t : Turn) : t ∈ turns := by
  rcases t with ⟨⟨a, b⟩, θ⟩
  exact List.mem_flatMap.mpr ⟨a, by cases a <;> simp, List.mem_flatMap.mpr
    ⟨b, by cases b <;> simp, List.mem_map.mpr ⟨θ, by cases θ <;> simp, rfl⟩⟩⟩

theorem turn_outer (t : Turn) : OuterTurn (turn t) := ⟨t.1.2, rfl⟩

theorem outerWord_lift (w : List (Move 0)) (hw : ∀ t ∈ w, OuterTurn t) :
    ∃ v : List Turn, v.map turn = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons t w ih =>
    obtain ⟨v, rfl⟩ := ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
    obtain ⟨b, hb⟩ := hw t (by simp)
    obtain ⟨a, c, θ⟩ := t
    change c = some (0, b) at hb
    subst c
    exact ⟨((a, b), θ) :: v, rfl⟩

theorem eval_turn (w : List Turn) : eval permutation (w.map turn) = eval action w := by
  simp only [eval, ← List.map_reverse, List.map_map, Function.comp_def]
  rfl

/-- Successive turns must be about different axes, or about opposite
faces with the positive face first. -/
def Next (a b : Turn) : Prop :=
  a.1.1 ≠ b.1.1 ∨ (a.1.2 = true ∧ b.1.2 = false)

instance (a b : Turn) : Decidable (Next a b) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

def Canonical (w : List Turn) : Prop := w.IsChain Next

def quarterCount : Angle → ℕ
  | .positive => 1
  | .half => 2
  | .negative => 3

def fuse (a b : Turn) : List Turn :=
  match (quarterCount a.2 + quarterCount b.2) % 4 with
  | 0 => []
  | 1 => [(a.1, .positive)]
  | 2 => [(a.1, .half)]
  | _ => [(a.1, .negative)]

theorem fuse_length (a b : Turn) : (fuse a b).length ≤ 1 := by
  simp only [fuse]
  split <;> simp

private def relatorCheck : Bool :=
  turns.all fun a => turns.all fun b =>
    if a.1 = b.1 then
      referenceStickers.all fun s => (eval action (fuse a b) s).val == ((action b * action a) s).val
    else if a.1.1 = b.1.1 then
      referenceStickers.all fun s => ((action a * action b) s).val == ((action b * action a) s).val
    else true

set_option maxRecDepth 4096 in
private theorem relatorCheck_correct : relatorCheck = true := by decide +kernel

theorem fuse_eval {a b : Turn} (h : a.1 = b.1) :
    eval action (fuse a b) = action b * action a := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp relatorCheck_correct a (mem_turns a)) b (mem_turns b)
  simp only [h, ite_true] at hc
  apply Equiv.ext
  intro s
  exact Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp hc s (mem_referenceStickers s)))

theorem opposite_commute {a b : Turn} (haxis : a.1.1 = b.1.1) (hface : a.1 ≠ b.1) :
    action a * action b = action b * action a := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp relatorCheck_correct a (mem_turns a)) b (mem_turns b)
  simp only [hface, haxis, ite_false, ite_true] at hc
  apply Equiv.ext
  intro s
  exact Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp hc s (mem_referenceStickers s)))

private def sideRank : List Turn → ℕ
  | [] => 0
  | a :: w => (if a.1.2 then 0 else 1) * 2 ^ w.length + sideRank w

private theorem sideRank_append (u v : List Turn) :
    sideRank (u ++ v) = 2 ^ v.length * sideRank u + sideRank v := by
  induction u with
  | nil => simp [sideRank]
  | cons a u ih =>
    simp only [List.cons_append, sideRank, List.length_append, pow_add, ih]
    ring

private theorem sideRank_swap (pre suffix : List Turn) {a b : Turn}
    (ha : a.1.2 = false) (hb : b.1.2 = true) :
    sideRank (pre ++ b :: a :: suffix) < sideRank (pre ++ a :: b :: suffix) := by
  rw [sideRank_append, sideRank_append]
  have hpos : 0 < 2 ^ suffix.length := Nat.two_pow_pos _
  simp only [List.length_cons, sideRank, ha, hb, Bool.false_eq_true, ite_false, ite_true,
    Nat.zero_mul, Nat.one_mul, Nat.zero_add, pow_succ]
  omega

/-- Every word has a canonical representative with no more moves. -/
theorem canonical_rep (w : List Turn) :
    ∃ v : List Turn, Canonical v ∧ v.length ≤ w.length ∧ eval action v = eval action w := by
  classical
  let P (k : ℕ) := ∃ u : List Turn, u.length = k ∧ eval action u = eval action w
  have hP : ∃ k, P k := ⟨w.length, w, rfl, rfl⟩
  let k := Nat.find hP
  let Q (r : ℕ) := ∃ u : List Turn, u.length = k ∧ eval action u = eval action w ∧ sideRank u = r
  have hQ : ∃ r, Q r := by
    obtain ⟨u, hlen, he⟩ := Nat.find_spec hP
    exact ⟨sideRank u, u, hlen, he, rfl⟩
  obtain ⟨v, hl, hv, hr⟩ := Nat.find_spec hQ
  refine ⟨v, ?_, hl.le.trans (Nat.find_min' hP ⟨w, rfl, rfl⟩), hv⟩
  change v.IsChain Next
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b pre suffix hsplit
  subst v
  by_contra h
  have haxis : a.1.1 = b.1.1 := by
    by_contra he
    exact h (Or.inl he)
  by_cases hface : a.1 = b.1
  · let u := pre ++ fuse a b ++ suffix
    have he : eval action u = eval action w := by
      simp only [u, eval_append, fuse_eval hface, eval_cons] at hv ⊢
      simpa only [mul_assoc] using hv
    have hc : u.length < k := by
      have hlen := fuse_length a b
      simp only [u, List.length_append, List.length_cons] at hl ⊢
      omega
    exact (Nat.not_lt_of_ge (Nat.find_min' hP ⟨u, rfl, he⟩)) hc
  · have ha : a.1.2 = false := by
      cases ha : a.1.2
      · rfl
      · have hb : b.1.2 = true := by
          cases hb : b.1.2
          · exact False.elim (h (Or.inr ⟨ha, hb⟩))
          · rfl
        exact False.elim (hface (Prod.ext haxis (ha.trans hb.symm)))
    have hb : b.1.2 = true := by
      cases hb : b.1.2
      · exact False.elim (hface (Prod.ext haxis (ha.trans hb.symm)))
      · rfl
    let u := pre ++ b :: a :: suffix
    have he : eval action u = eval action w := by
      simp only [u, eval_append, eval_cons] at hv ⊢
      simpa only [mul_assoc, opposite_commute haxis hface] using hv
    have hul : u.length = k := by simpa only [u, List.length_append, List.length_cons] using hl
    have hlt : sideRank u < Nat.find hQ := (sideRank_swap pre suffix ha hb).trans_eq hr
    exact (Nat.not_lt_of_ge (Nat.find_min' hQ ⟨u, hul, he, rfl⟩)) hlt

/-- Enumerate all continuations of the given length. The previous turn
supplies the adjacent-pair constraint at the start of a search branch. -/
def continuations : ℕ → Option Turn → List (List Turn)
  | 0, _ => [[]]
  | n + 1, previous =>
    (turns.filter fun t => previous.all fun p => decide (Next p t)).flatMap fun t =>
      (continuations n (some t)).map (t :: ·)

theorem mem_continuations (n : ℕ) (previous : Option Turn) (w : List Turn) :
    w ∈ continuations n previous ↔ w.length = n ∧ Canonical (previous.toList ++ w) := by
  induction n generalizing previous w with
  | zero =>
    cases previous <;> cases w <;> simp [continuations, Canonical]
  | succ n ih =>
    cases w with
    | nil => simp [continuations]
    | cons a w =>
      simp only [continuations, List.mem_flatMap, List.mem_filter, List.mem_map]
      constructor
      · rintro ⟨t, ⟨_, hprev⟩, v, hv, he⟩
        cases he
        obtain ⟨hlen, hc⟩ := (ih (some a) w).mp hv
        refine ⟨congrArg Nat.succ hlen, ?_⟩
        cases previous with
        | none => exact hc
        | some p =>
          exact List.isChain_cons_cons.mpr ⟨of_decide_eq_true hprev, hc⟩
      · rintro ⟨hlen, hc⟩
        have hp : previous.all (fun p => decide (Next p a)) = true := by
          cases previous with
          | none => rfl
          | some p => exact decide_eq_true (List.isChain_cons_cons.mp hc).1
        have ht : Canonical ((some a).toList ++ w) := by
          cases previous with
          | none => exact hc
          | some p => exact (List.isChain_cons_cons.mp hc).2
        exact ⟨a, ⟨mem_turns a, hp⟩, w, (ih _ _).mpr ⟨Nat.succ.inj hlen, ht⟩, rfl⟩

/-- Every effect with a witness of at most `k` turns occurs in a
length-indexed canonical search through `k`. -/
theorem canonical_search_complete (w : List Turn) {k : ℕ} (hw : w.length ≤ k) :
    ∃ n ≤ k, ∃ v ∈ continuations n none, eval action v = eval action w := by
  obtain ⟨v, hv, hvlen, hact⟩ := canonical_rep w
  exact ⟨v.length, hvlen.trans hw, v, (mem_continuations _ _ _).mpr ⟨rfl, hv⟩, hact⟩

private def countAfter : Nat → Bool → Nat
  | 0, _ => 1
  | k + 1, side => 6 * countAfter k true + (if side then 9 else 6) * countAfter k false

private theorem count_after_step (t : Turn) (count : Bool → Nat) :
    (((turns.filter fun u => decide (Next t u)).map fun u => count u.1.2).sum) =
      6 * count true + (if t.1.2 then 9 else 6) * count false := by
  rcases t with ⟨⟨axis, side⟩, angle⟩
  cases axis <;> cases side <;> simp [turns, Next] <;> omega

private theorem length_continuations_after (n : Nat) (t : Turn) :
    (continuations n (some t)).length = countAfter n t.1.2 := by
  induction n generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [continuations, Option.all_some, List.length_flatMap, List.length_map, ih,
      countAfter]
    exact count_after_step t (countAfter k)

private def countFromStart : Nat → Nat
  | 0 => 1
  | k + 1 => 9 * (countAfter k true + countAfter k false)

private theorem count_start_step (count : Bool → Nat) :
    ((turns.map fun t => count t.1.2).sum) = 9 * (count true + count false) := by
  simp [turns]
  omega

private theorem length_continuations_from_start (n : Nat) :
    (continuations n none).length = countFromStart n := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [continuations, Option.all_none, List.filter_true, List.length_flatMap,
      List.length_map, length_continuations_after, countFromStart]
    exact count_start_step (countAfter k)

theorem canonical_layer_counts :
    ((List.range 5).map fun n => (continuations n none).length) = [1, 18, 243, 3240, 43254] := by
  simp only [length_continuations_from_start]
  decide

end Rubik.Cube.Odd.HTM
