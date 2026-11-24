module

public import Rubik.OddHTMEdgeModel
public import Rubik.OddHTMPackedJob
public meta import Rubik.OddHTMEdgeModel
public meta import Rubik.OddHTMPackedJob
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! An exhaustive check of the edge action of outer-turn words through eleven
turns. The two searches only record the images of one sticker per edge. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace EdgeEleven

private abbrev Code := Vector (Fin 24) 12

private def stickerIndex : EdgeSticker ≃ Fin 24 := finProdFinEquiv

private def code (w : List Turn) : Code :=
  Vector.ofFn fun i => stickerIndex ((wordEdgeAction w).onSticker (i, 0))

private theorem code_apply (w : List Turn) (i : Nat) (hi : i < 12) :
    (code w)[i] = stickerIndex (edgeCode (eval action w (edgeSticker (⟨i, hi⟩, 0)))) := by
  simp only [code, Vector.getElem_ofFn, ← wordEdgeAction_apply, edgeCode_sticker]

private def table (t : Turn) : Vector (Fin 24) 24 :=
  Vector.ofFn fun i => stickerIndex ((generatorEdgeAction t).onSticker (stickerIndex.symm i))

private def step (move : Vector (Fin 24) 24) (p : Code) : Code :=
  p.map fun i => move[i.val]

private theorem step_code (w : List Turn) (t : Turn) :
    step (table t) (code w) = code (w ++ [t]) := by
  apply Vector.ext
  intro i hi
  let e := (wordEdgeAction w).onSticker (⟨i, hi⟩, 0)
  have he : edgeSticker e = eval action w (edgeSticker (⟨i, hi⟩, 0)) :=
    wordEdgeAction_apply w _
  have hm : edgeSticker ((generatorEdgeAction t).onSticker e) = action t (edgeSticker e) :=
    verifiedEdgeAction_apply _ (List.all_eq_true.mp generatorCheck_correct t (mem_turns t)) e
  simp only [step, Vector.getElem_map, code_apply, table, Vector.getElem_ofFn, Fin.eta,
    eval_append, eval_cons, eval_nil, one_mul, Equiv.Perm.mul_apply]
  rw [← he, edgeCode_sticker, Equiv.symm_apply_apply, ← hm, edgeCode_sticker]

private def moves : List (Turn × Vector (Fin 24) 24) := turns.map fun t => (t, table t)

private def permitted (previous : Option Turn) : List (Turn × Vector (Fin 24) 24) :=
  moves.filter fun entry => previous.all fun t => decide (Next t entry.1)

private theorem permitted_eq (previous : Option Turn) :
    permitted previous = (turns.filter fun t => previous.all fun p => decide (Next p t)).map
      (fun t => (t, table t)) := by
  simp only [permitted, moves, List.filter_map, Function.comp_def]

private def foldCodes {α : Type} (emit : α → Code → α) :
    ℕ → Option Turn → Code → α → α
  | 0, _, p, acc => emit acc p
  | n + 1, prev, p, acc =>
    (permitted prev).foldl
      (fun a (t, move) => foldCodes emit n (some t) (step move p) a) acc

private theorem foldCodes_eq {α : Type} (emit : α → Code → α)
    (n : Nat) (prev : Option Turn) (w : List Turn) (acc : α) :
    foldCodes emit n prev (code w) acc =
      (continuations n prev).foldl (fun a v => emit a (code (w ++ v))) acc := by
  induction n generalizing prev w acc with
  | zero => simp only [foldCodes, continuations, List.foldl_cons, List.foldl_nil, List.append_nil]
  | succ n ih =>
    simp only [foldCodes, permitted_eq, continuations, List.foldl_flatMap, List.foldl_map]
    congr 1
    funext a t
    rw [step_code, ih]
    simp only [List.append_assoc, List.singleton_append]

private def signature (p : Code) : UInt64 :=
  p.toArray.foldl (fun key i => (key <<< 5) ||| UInt64.ofNat i.val) 0

/-- The twenty-turn superflip sequence from the [cube diameter computation](https://www.cube20.org/). -/
def superflip : List Turn :=
  (decodePackedWord "CDHOGJNBQDHMRIBJNIBI").getD []

set_option maxRecDepth 4096 in
private theorem superflip_checked :
    (edgeStickers.all fun e =>
      (eval action superflip (edgeSticker e)).val == (edgeSticker (e.1, e.2 + 1)).val) = true := by
  decide +native

theorem superflip_edges (e : EdgeSticker) :
    eval action superflip (edgeSticker e) = edgeSticker (e.1, e.2 + 1) :=
  Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp superflip_checked e (mem_edgeStickers e)))

private def forwardKeys : Std.HashSet UInt64 :=
  Std.HashSet.ofList <| (List.range 6).flatMap fun n =>
    foldCodes (fun acc p => signature p :: acc) n none (code []) []

private theorem forwardKeys_contains {n : Nat} {w : List Turn} (hn : n ≤ 5)
    (hw : w ∈ continuations n none) : forwardKeys.contains (signature (code w)) = true := by
  rw [forwardKeys, Std.HashSet.contains_ofList, List.contains_iff_mem]
  refine List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega), ?_⟩
  rw [foldCodes_eq]
  simpa only [List.nil_append, List.foldl_flip_cons_eq_append, List.append_nil, List.mem_reverse]
    using List.mem_map.mpr ⟨w, hw, rfl⟩

private def check : Bool :=
  let forward := forwardKeys
  (List.range 7).all fun n =>
    foldCodes (fun ok p => ok && !forward.contains (signature p)) n none (code superflip) true

private theorem foldl_and {α : Type} (p : α → Bool) (xs : List α) (ok : Bool) :
    xs.foldl (fun acc x => acc && p x) ok = (ok && xs.all p) := by
  induction xs generalizing ok with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]

private theorem backwardKeys_missing (h : check = true) {n : Nat} {w : List Turn} (hn : n ≤ 6)
    (hw : w ∈ continuations n none) :
    forwardKeys.contains (signature (code (superflip ++ w))) = false := by
  have hb := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
  rw [foldCodes_eq, foldl_and, Bool.true_and] at hb
  simpa using List.all_eq_true.mp hb w hw

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem check_correct : check = true := by
  decide +native

theorem superflip_edges_not_matched (w : List Turn) (h : w.length ≤ 11)
    (he : ∀ e : EdgeSticker, eval action w (edgeSticker e) = eval action superflip (edgeSticker e)) :
    False := by
  let left := w.take 5
  let right := w.drop 5
  have hl : left.length ≤ 5 := by simp [left]
  have hr : (undo inverseTurn right).length ≤ 6 := by
    rw [undo_length, List.length_drop]
    omega
  obtain ⟨n, hn, front, hfront, hf⟩ := canonical_search_complete left hl
  obtain ⟨m, hm, back, hback, hb⟩ := canonical_search_complete (undo inverseTurn right) hr
  have hword : eval action w = eval action right * eval action left := by
    rw [← eval_append, show left ++ right = w from List.take_append_drop 5 w]
  have hcode : code front = code (superflip ++ back) := by
    apply Vector.ext
    intro i hi
    simp only [code_apply, hf, eval_append, hb, eval_undo action inverseTurn inverseTurn_action,
      Equiv.Perm.mul_apply]
    have eq := he (⟨i, hi⟩, 0)
    rw [hword, Equiv.Perm.mul_apply] at eq
    rw [← eq]
    exact congrArg (fun s => stickerIndex (edgeCode s))
      ((eval action right).symm_apply_apply _).symm
  have hyes := forwardKeys_contains hn hfront
  rw [hcode, backwardKeys_missing check_correct hm hback] at hyes
  contradiction

/-- Some reachable middle-edge configuration requires more than eleven face
turns even if the other cubies may end in any position. -/
theorem superflip_not_solved (w : List Turn) (hlen : w.length ≤ 11) :
    ∃ e : EdgeSticker,
      (eval action w * eval action superflip) (edgeSticker e) ≠ edgeSticker e := by
  by_contra! h
  apply superflip_edges_not_matched (undo inverseTurn w)
  · rwa [undo_length]
  · intro e
    rw [eval_undo action inverseTurn inverseTurn_action]
    apply (eval action w).injective
    change (eval action w) ((eval action w).symm (edgeSticker e)) =
      (eval action w * eval action superflip) (edgeSticker e)
    rw [Equiv.apply_symm_apply]
    exact (h e).symm

end EdgeEleven
end Rubik.Cube.Odd.HTM
