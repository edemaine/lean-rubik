module

public import Rubik.OddHTMRoutedPhaseLayer
public import Rubik.OddHTMFastRowPull
import Mathlib.Tactic

/-! Validate compact numerical move data separately from reachability rows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

structure PackedMove where
  cornerImages : Vector Nat 8
  edgeImages : Vector Nat 8
  middlePull : Vector (Fin 24) 24
  edgeRoute : List BitRouteStage

def unrankList : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, rank =>
    let h := rank / rankFactorial n
    h :: (unrankList n (rank % rankFactorial n)).map (fun i =>
      let j := i + 1
      if j == h then 0 else j)

def rankList : Nat → List Nat → Nat
  | 0, _ => 0
  | _, [] => 0
  | n + 1, a :: rest =>
    rankList n (rest.map fun y => (if y == 0 then a else y) - 1) + rankFactorial n * a

private theorem unrankList_eq (n rank : Nat) : unrankList n rank = (unrankImages n rank).toList := by
  induction n generalizing rank with
  | zero => rfl
  | succ n ih =>
    simp only [unrankList, unrankImages, Vector.toList_ofFn, List.ofFn_succ, Fin.cases_zero,
      Fin.cases_succ, ih]
    let xs := unrankImages n (rank % rankFactorial n)
    have hx : xs.toList = List.ofFn (fun i : Fin n => xs[i.val]) :=
      (congrArg Vector.toList (Vector.ofFn_getElem (xs := xs))).symm.trans Vector.toList_ofFn
    change _ :: List.map _ xs.toList = _
    rw [hx, List.map_ofFn]
    rfl

private theorem rankList_eq (n : Nat) (images : Vector Nat n) : rankList n images.toList = rankImages n images := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : images.toList = images[0] :: List.ofFn (fun i : Fin n => images[i.val + 1]) := by
      have hv := (congrArg Vector.toList (Vector.ofFn_getElem (xs := images))).symm
      simpa only [Vector.toList_ofFn, List.ofFn_succ, Fin.val_zero, Fin.val_succ] using hv
    rw [h, rankList, List.map_ofFn, ← Vector.toList_ofFn, ih]
    rfl

def rankAfter (move : Vector Nat 8) (rank : Nat) : Nat :=
  rankList 8 ((unrankList 8 rank).map fun i => move[i]!)

private theorem rankAfter_list_spec (move : Vector Nat 8) (rank : Nat) :
    rankAfter move rank = CosetBitmap.rankComposedImages move (unrankImages 8 rank) := by
  rw [rankAfter, unrankList_eq]
  have h : ((unrankImages 8 rank).toList.map (fun i => move[i]!)) =
      (Vector.ofFn (fun j : Fin 8 => move[(unrankImages 8 rank)[j.val]]!)).toList := by
    let xs := unrankImages 8 rank
    have hx : xs.toList = List.ofFn (fun i : Fin 8 => xs[i.val]) :=
      (congrArg Vector.toList (Vector.ofFn_getElem (xs := xs))).symm.trans Vector.toList_ofFn
    change xs.toList.map _ = _
    rw [hx, List.map_ofFn, Vector.toList_ofFn]
    rfl
  rw [h, rankList_eq]
  rfl

def PackedMove.edgePredecessor (move : PackedMove) (edge : Fin 20160) : Nat :=
  rankAfter move.edgeImages (2 * edge.val) / 2

def PackedMove.pull (move : PackedMove) : RowPull :=
  ⟨fun c => Fin.ofNat 40320 (rankAfter move.cornerImages c.val),
    move.edgeRoute, fun m => move.middlePull[m.val]⟩

def PackedMove.checkStages (move : PackedMove) : Bool :=
  move.edgeRoute.all fun s => s.valid && decide ((s.lower <<< s.distance) < 2 ^ 20160)

def PackedMove.checkEdgeBlock (move : PackedMove) (b : Fin 315) : Bool :=
  (List.finRange 64).all fun i =>
    let e : Fin 20160 := ⟨64 * b.val + i.val, by have := b.isLt; have := i.isLt; omega⟩
    routeIndex move.edgeRoute e.val == move.edgePredecessor e

def PackedMove.checkEdgeChunk (move : PackedMove) (chunk : Fin 21) : Bool :=
  (List.finRange 15).all fun offset =>
    move.checkEdgeBlock ⟨15 * chunk.val + offset.val, by
      have := chunk.isLt
      have := offset.isLt
      omega⟩

theorem PackedMove.edgeBlocks_of_chunks {move : PackedMove}
    (checked : ∀ chunk, move.checkEdgeChunk chunk = true) (b : Fin 315) :
    move.checkEdgeBlock b = true := by
  let chunk : Fin 21 := ⟨b.val / 15, by have := b.isLt; omega⟩
  let offset : Fin 15 := ⟨b.val % 15, Nat.mod_lt _ (by decide)⟩
  have hb := List.all_eq_true.mp (checked chunk) offset (List.mem_finRange offset)
  have hidx : 15 * chunk.val + offset.val = b.val := Nat.div_add_mod _ _
  change move.checkEdgeBlock ⟨15 * chunk.val + offset.val, _⟩ = true at hb
  have he : (⟨15 * chunk.val + offset.val, by
    have := chunk.isLt
    have := offset.isLt
    omega⟩ : Fin 315) = b := Fin.ext hidx
  rwa [he] at hb

private theorem rankAfter_eq (p : Equiv.Perm (Fin 8)) (i : Fin 40320) :
    rankAfter (Vector.ofFn fun j => (p j).val) i.val =
      ((permIndex 8) (p * (permIndex 8).symm i)).val := by
  rw [rankAfter_list_spec, unrankImages_correct 8 i, CosetBitmap.rankComposedImages_perm]

theorem PackedMove.pull_valid {move : PackedMove} {a : preservedPhase}
    (hc : move.cornerImages = Vector.ofFn fun i => (corners a i).val)
    (he : move.edgeImages = Vector.ofFn fun i => (edges a i).val)
    (hm : ∀ m : Fin 24, move.middlePull[m.val] =
      (permIndex 4) (middle a * (permIndex 4).symm m))
    (hstage : move.checkStages = true)
    (hedge : ∀ b, move.checkEdgeBlock b = true) : move.pull.Valid a := by
  have hs (s : BitRouteStage) (h : s ∈ move.edgeRoute) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp hstage s h)
  refine ⟨fun s h => (hs s h).1, fun s h => of_decide_eq_true (hs s h).2,
    ?_, ?_, fun q => hm q.2.2⟩
  · intro q
    simp only [PackedMove.pull, hc, rankAfter_eq _ q.1, step]
    apply Fin.ext
    rw [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (Fin.isLt ((permIndex 8) (corners a * (permIndex 8).symm q.1)))
  · intro q
    let e := q.2.1
    let b : Fin 315 := ⟨e.val / 64, by have := e.isLt; omega⟩
    let i : Fin 64 := ⟨e.val % 64, Nat.mod_lt _ (by decide)⟩
    have hh := beq_iff_eq.mp (List.all_eq_true.mp (hedge b) i (List.mem_finRange i))
    have hidx : 64 * b.val + i.val = e.val := Nat.div_add_mod _ _
    have hr := rankAfter_eq (edges a) (⟨2 * e.val, by have := e.isLt; omega⟩ : Fin 40320)
    change routeIndex move.edgeRoute (64 * b.val + i.val) =
      rankAfter move.edgeImages (2 * (64 * b.val + i.val)) / 2 at hh
    rw [hidx, he, hr] at hh
    exact hh

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
