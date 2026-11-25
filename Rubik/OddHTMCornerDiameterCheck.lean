module

public import Rubik.OddHTMCornerAnchorCertificate
public import Rubik.OddHTMBitmap
public meta import Rubik.OddHTMCornerAnchor
public meta import Rubik.OddHTMBitmap
import Mathlib.Tactic

/-! Enumerate the 3,674,160 oriented corner states that fix a reference corner.
The permutation and twist transition tables are computed separately. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace CornerAnchor

open CosetBitmap

structure MoveTable where
  permutation : Vector (Fin 5040) 5040
  twist : Vector (Fin 729) 729

def table (t : Turn) : MoveTable :=
  ⟨Vector.ofFn fun p : Fin 5040 =>
    (denseKey (step t ((permIndex 7).symm p, fun _ => 0))).1,
   Vector.ofFn fun q : Fin 729 =>
    (denseKey (step t (1, twistIndex.symm q))).2⟩

def MoveTable.apply (table : MoveTable) (index : Index) : Index :=
  let (c, e) := (finProdFinEquiv (m := 5040) (n := 729)).symm index
  finProdFinEquiv (table.permutation[c.val], table.twist[e.val])

def moveTables : List (Turn × MoveTable) := moves.map fun t => (t, table t)

structure SearchState where
  visited : ByteArray
  frontier : Array Index

def insertNew (s : SearchState) (i : Index) : SearchState :=
  if marked s.visited i.val then s
  else ⟨CosetBitmap.insert s.visited i.val, s.frontier.push i⟩

def nextFrontier (s : SearchState) : SearchState :=
  s.frontier.foldl (fun acc i =>
    moveTables.foldl (fun prior (_, table) => insertNew prior (table.apply i)) acc)
    ⟨s.visited, #[]⟩

def startIndex : Index := rank (encode (wordCornerAction []))

def start : SearchState :=
  ⟨CosetBitmap.insert (CosetBitmap.empty 3674160) startIndex.val, #[startIndex]⟩

def search (radius : Nat) : SearchState := radius.fold (fun _ _ s => nextFrontier s) start

def check (radius : Nat) : Bool :=
  let s := search radius
  (List.finRange 3674160).all fun i => marked s.visited i.val

private theorem denseKey_fst (k : Key) : (denseKey k).1 = permIndex 7 k.1 := rfl

private theorem denseKey_snd (k : Key) : (denseKey k).2 = twistIndex k.2 := rfl

private theorem step_fst (t : Turn) (p : Equiv.Perm (Fin 7))
    (a b : Fin 6 → CornerTwist) : (step t (p, a)).1 = (step t (p, b)).1 := rfl

private theorem step_snd (t : Turn) (a b : Equiv.Perm (Fin 7))
    (q : Fin 6 → CornerTwist) : (step t (a, q)).2 = (step t (b, q)).2 := rfl

theorem table_apply (t : Turn) (k : Key) :
    (table t).apply (rank k) = rank (step t k) := by
  rcases k with ⟨p, q⟩
  simp only [MoveTable.apply, rank, Equiv.trans_apply, Equiv.symm_apply_apply, table,
    Vector.getElem_ofFn, Fin.eta, denseKey_fst, denseKey_snd]
  apply congrArg finProdFinEquiv
  apply Prod.ext
  · let i : Fin 5040 := permIndex 7 p
    let f (j : Fin 5040) : Fin 5040 := permIndex 7 (step t ((permIndex 7).symm j, fun _ => 0)).1
    change (Vector.ofFn f)[i.val] = _
    rw [Vector.getElem_ofFn]
    change f i = _
    simp only [f, i, Equiv.symm_apply_apply, denseKey_fst]
    exact congrArg (permIndex 7) (step_fst t p _ q)
  · rw [denseKey_snd]
    exact congrArg twistIndex (step_snd t 1 p q)

private theorem insertNew_size (s : SearchState) (i : Index) :
    (insertNew s i).visited.size = s.visited.size := by
  unfold insertNew
  split
  · rfl
  · change (CosetBitmap.insert s.visited i.val).size = s.visited.size
    unfold CosetBitmap.insert
    split <;> simp

private theorem insertNew_marked (s : SearchState) (i j : Index)
    (hb : i.val / 8 < s.visited.size) :
    marked (insertNew s i).visited j.val = true ↔
      marked s.visited j.val = true ∨ j = i := by
  unfold insertNew
  split
  · rename_i hi
    exact ⟨Or.inl, fun h => h.elim id (fun hji => hji.symm ▸ hi)⟩
  · change marked (CosetBitmap.insert s.visited i.val) j.val = true ↔ _
    rw [marked_insert, Bool.or_eq_true, decide_eq_true_eq, and_iff_left hb]
    exact or_congr_right ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩

private theorem marked_insertNew_of_ne (s : SearchState) {i j : Index} (hn : i ≠ j) :
    marked (insertNew s i).visited j.val = marked s.visited j.val := by
  have hv : i.val ≠ j.val := fun he => hn (Fin.ext he)
  unfold insertNew
  split <;> simp [marked_insert, hv]

private theorem fold_size (items : List Index) (s : SearchState) :
    (items.foldl insertNew s).visited.size = s.visited.size := by
  induction items generalizing s with
  | nil => rfl
  | cons i items ih =>
    rw [List.foldl_cons, ih, insertNew_size]

private theorem fold_marked (items : List Index) (s : SearchState) (j : Index)
    (hs : s.visited.size = 459270) :
    marked (items.foldl insertNew s).visited j.val = true ↔
      marked s.visited j.val = true ∨ j ∈ items := by
  induction items generalizing s with
  | nil => simp
  | cons i items ih =>
    have hi : i.val / 8 < s.visited.size := by have := i.isLt; rw [hs]; omega
    rw [List.foldl_cons, ih _ (by rw [insertNew_size, hs]), insertNew_marked s i j hi]
    simp only [List.mem_cons, or_assoc]

private theorem fold_frontier (items : List Index) (s : SearchState) (j : Index)
    (h : j ∈ s.frontier ∨ (j ∈ items ∧ marked s.visited j.val = false)) :
    j ∈ (items.foldl insertNew s).frontier := by
  induction items generalizing s with
  | nil => exact h.elim id (fun hi => False.elim (List.not_mem_nil hi.1))
  | cons i items ih =>
    apply ih
    rcases h with h | ⟨hm, hn⟩
    · left
      unfold insertNew
      split
      · exact h
      · exact Array.mem_push.mpr (Or.inl h)
    · rcases List.mem_cons.mp hm with rfl | hm
      · left
        simp only [insertNew, hn, Bool.false_eq_true, ite_false]
        exact Array.mem_push.mpr (Or.inr rfl)
      · by_cases he : i = j
        · subst i
          left
          simp only [insertNew, hn, Bool.false_eq_true, ite_false]
          exact Array.mem_push.mpr (Or.inr rfl)
        · right
          exact ⟨hm, (marked_insertNew_of_ne s he).trans hn⟩

private def candidates (s : SearchState) : List Index :=
  s.frontier.toList.flatMap fun i => moveTables.map fun entry => entry.2.apply i

private theorem nextFrontier_eq_fold (s : SearchState) :
    nextFrontier s = (candidates s).foldl insertNew ⟨s.visited, #[]⟩ := by
  simp only [nextFrontier, candidates, ← Array.foldl_toList, List.foldl_flatMap, List.foldl_map]

private theorem next_marked (s : SearchState) (j : Index)
    (hs : s.visited.size = 459270) :
    marked (nextFrontier s).visited j.val = true ↔
      marked s.visited j.val = true ∨ j ∈ candidates s := by
  rw [nextFrontier_eq_fold]
  exact fold_marked (candidates s) ⟨s.visited, #[]⟩ j hs

private theorem next_from_frontier (s : SearchState) (i : Index) (t : Turn)
    (hi : i ∈ s.frontier) (ht : t ∈ moves) (hs : s.visited.size = 459270) :
    marked (nextFrontier s).visited ((table t).apply i).val = true := by
  apply (next_marked s _ hs).mpr
  apply Or.inr
  apply List.mem_flatMap.mpr
  exact ⟨i, by simpa using hi, List.mem_map.mpr
    ⟨(t, table t), List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩⟩

private theorem next_frontier_of_new_mark (s : SearchState) {j : Index}
    (hn : marked s.visited j.val = false)
    (hm : marked (nextFrontier s).visited j.val = true) (hs : s.visited.size = 459270) :
    j ∈ (nextFrontier s).frontier := by
  have hc := (next_marked s j hs).mp hm
  rw [hn, Bool.false_eq_true, false_or] at hc
  rw [nextFrontier_eq_fold]
  exact fold_frontier _ _ _ (Or.inr ⟨hc, hn⟩)

private theorem search_succ (r : Nat) : search (r + 1) = nextFrontier (search r) := by
  simp [search, Nat.fold_succ]

private theorem size_search (r : Nat) :
    (search r).visited.size = 459270 := by
  induction r with
  | zero =>
    have h : (CosetBitmap.empty 3674160).size = 459270 := by
      simp [CosetBitmap.empty, ByteArray.size]
    simp only [search, Nat.fold_zero, start]
    unfold CosetBitmap.insert
    split
    · rw [ByteArray.size_set!, h]
    · exact h
  | succ r ih =>
    rw [search_succ, nextFrontier_eq_fold, fold_size]
    exact ih

private theorem search_marked_mono (r : Nat) (i : Index)
    (h : marked (search r).visited i.val = true) :
    marked (search (r + 1)).visited i.val = true := by
  rw [search_succ]
  exact (next_marked _ _ (size_search r)).mpr (Or.inl h)

private theorem start_marked_iff (i : Index) :
    marked start.visited i.val = true ↔ i = startIndex := by
  have hb : startIndex.val / 8 < (CosetBitmap.empty 3674160).size := by
    have := startIndex.isLt
    simp [CosetBitmap.empty, ByteArray.size]
    omega
  simp only [start, marked_insert, marked_empty, Bool.false_or, decide_eq_true_eq, and_iff_left hb]
  exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩

private theorem search_neighbor_marked (r : Nat) (i : Index) (t : Turn)
    (ht : t ∈ moves) (hi : marked (search r).visited i.val = true) :
    marked (search (r + 1)).visited ((table t).apply i).val = true := by
  induction r with
  | zero =>
    rw [search, Nat.fold_zero] at hi
    have he : i = startIndex := (start_marked_iff i).mp hi
    subst i
    rw [search_succ, search, Nat.fold_zero]
    have hsize : start.visited.size = 459270 := by
      simpa only [search, Nat.fold_zero] using size_search 0
    exact next_from_frontier start _ t (by simp [start]) ht hsize
  | succ r ih =>
    cases hprev : marked (search r).visited i.val with
    | true =>
      exact search_marked_mono _ _ (ih hprev)
    | false =>
      have hf : i ∈ (search (r + 1)).frontier := by
        rw [search_succ] at hi ⊢
        exact next_frontier_of_new_mark (search r) hprev hi (size_search r)
      rw [search_succ]
      exact next_from_frontier _ i t hf ht (size_search (r + 1))

private theorem search_start_marked (r : Nat) :
    marked (search r).visited startIndex.val = true := by
  induction r with
  | zero =>
    rw [search, Nat.fold_zero]
    exact (start_marked_iff startIndex).mpr rfl
  | succ r ih => exact search_marked_mono r _ ih

private theorem word_anchored_of_moves (w : List Turn) (hm : ∀ t ∈ w, t ∈ moves) :
    Anchored (wordCornerAction w) := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons t w ih =>
    exact anchored_comp (ih fun u hu => hm u (List.mem_cons_of_mem _ hu))
      (mem_moves_anchored (hm t List.mem_cons_self))

theorem search_marked_of_word (r : Nat) (w : List Turn) (hlen : w.length ≤ r)
    (hm : ∀ t ∈ w, t ∈ moves) :
    marked (search r).visited (rank (encode (wordCornerAction w))).val = true := by
  induction r generalizing w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst w
    exact search_start_marked 0
  | succ r ih =>
    cases w with
    | nil => exact search_start_marked (r + 1)
    | cons t w =>
      have hw (u : Turn) (hu : u ∈ w) : u ∈ moves := hm u (List.mem_cons_of_mem _ hu)
      have ht := hm t List.mem_cons_self
      have hz := ih w (Nat.le_of_succ_le_succ hlen) hw
      have hx := search_neighbor_marked r _ t ht hz
      rw [table_apply, step, decode_encode (word_anchored_of_moves w hw)] at hx
      exact hx

theorem fixedCorner_checked : check 11 = true := by
  unfold check
  apply List.all_eq_true.mpr
  intro i _
  let k := rank.symm i
  obtain ⟨w, hw, hm, he⟩ := existsWordUsingMoves (denseKey k).1 (denseKey k).2
  have hk : encode (wordCornerAction w) = k := denseKey.injective (he.trans (Prod.eta _))
  have h := search_marked_of_word 11 w hw hm
  rw [hk, show rank k = i from rank.apply_symm_apply i] at h
  exact h

end CornerAnchor
end Rubik.Cube.Odd.HTM
