module

public import Rubik.OddPreprocessReference
public import Rubik.PreprocessReference
import Mathlib.Tactic

/-! Instantiate the reference packets at their actual slice depths.
Each local packet is neutral at every other depth. -/

@[expose] public section

namespace Rubik.Cube.Odd

def liftPacket {m : Nat} (d : Fin (m + 1)) (w : List (Move 1)) : List (Move m) :=
  w.map (mapDepthMove (Cube.untagDepth d))

theorem liftPacket_eval {m : Nat} {d : Fin (m + 1)} (hd : d ≠ 0) (w : List (Move 1)) :
    eval (localAction (some d)) (liftPacket d w) = eval permutation w := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    change eval (localAction (some d)) (mapDepthMove (Cube.untagDepth d) t :: liftPacket d ts) = _
    rw [eval_cons, eval_cons, ih]
    rcases t with ⟨a, _ | ⟨j, b⟩, θ⟩
    · rfl
    · fin_cases j <;> simp [mapDepthMove, mapCoord, Cube.mapCoord, Cube.untagDepth, localAction, hd]

theorem liftPacket_eval_other {m : Nat} {d : Fin (m + 1)} (hd : d ≠ 0)
    (target : Option (Fin (m + 1))) (different : target ≠ some d) (w : List (Move 1)) :
    eval (localAction target) (liftPacket d w) = eval (localAction none) w := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    change eval (localAction target) (mapDepthMove (Cube.untagDepth d) t :: liftPacket d ts) = _
    rw [eval_cons, eval_cons, ih]
    rcases t with ⟨a, _ | ⟨j, b⟩, θ⟩
    · rfl
    · fin_cases j <;>
        simp [mapDepthMove, mapCoord, Cube.mapCoord, Cube.untagDepth, localAction, hd, different]

theorem liftPacket_eval_shared {m : Nat} (target : Option (Fin (m + 1))) (w : List (Move 1))
    (h : ∀ t ∈ w, scope t = none) :
    eval (localAction target) (liftPacket (0 : Fin (m + 1)) w) = eval permutation w := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    change eval (localAction target) (mapDepthMove (Cube.untagDepth (0 : Fin (m + 1))) t ::
      liftPacket 0 ts) = _
    rw [eval_cons, eval_cons, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    have ht := h t List.mem_cons_self
    rcases t with ⟨a, _ | ⟨j, b⟩, θ⟩
    · rfl
    · have hj : j = 0 := by simpa [scope] using ht
      subst j
      rfl

def assemblePackets {m : Nat} (common : List (Move 1)) (packets : Fin m → List (Move 1)) :
    List (Move m) :=
  liftPacket 0 common ++ (List.finRange m).flatMap fun i =>
    liftPacket i.succ (packets i)

theorem assemblePackets_correct {m : Nat} (q : State m) (common : List (Move 1))
    (packets : Fin m → List (Move 1)) (hcommon : ∀ t ∈ common, scope t = none)
    (check : ∀ i, refPrepCheck (eval permutation common) (refColors i.succ q) (packets i))
    (i : Fin m) (p : Sticker m) (hp : LocalSticker i.succ p) :
    execute (assemblePackets common packets) q p = solved p := by
  let indices := List.finRange m
  let word (j : Fin m) := liftPacket j.succ (packets j)
  have neutral (j : Fin m) (h : j ≠ i) :
      eval (localAction (some i.succ)) (word j) = 1 := by
    have ne : (some i.succ : Option (Fin (m + 1))) ≠ some j.succ :=
      fun e => h ((Fin.succ_injective _ (Option.some.inj e)).symm)
    exact (liftPacket_eval_other (Fin.succ_ne_zero j) _ ne _).trans (check j).1
  have product : eval (localAction (some i.succ)) (assemblePackets common packets) =
      eval permutation (packets i) * eval permutation common := by
    unfold assemblePackets
    rw [eval_append, Cube.eval_single_block _ word i indices (List.nodup_finRange m) neutral,
      ite_eq_left (by simp [indices]), liftPacket_eval (Fin.succ_ne_zero i),
      liftPacket_eval_shared _ _ hcommon]
  obtain ⟨s, rfl⟩ := liftOne_surjective i.succ p hp
  have he := refColors_execute (Fin.succ_ne_zero i) (assemblePackets common packets) q
  rw [product, (check i).2] at he
  exact congrFun he s

theorem assemblePackets_prepares {m : Nat} (q : State m) (common : List (Move 1))
    (packets : Fin m → List (Move 1)) (hcommon : ∀ t ∈ common, scope t = none)
    (check : ∀ i, refPrepCheck (eval permutation common) (refColors i.succ q) (packets i))
    (d : Fin (m + 1)) (s : Sticker m) (hd : d ≠ 0) (localSticker : LocalSticker d s) :
    execute (assemblePackets common packets) q s = solved s := by
  cases d using Fin.cases with
  | zero => exact (hd rfl).elim
  | succ i => exact assemblePackets_correct q common packets hcommon check i s localSticker

theorem assemblePackets_length_le {m bound : Nat} (common : List (Move 1))
    (packets : Fin m → List (Move 1)) (hcommon : common.length ≤ bound)
    (hpacket : ∀ i, (packets i).length ≤ bound) :
    (assemblePackets common packets).length ≤ bound * (m + 1) := by
  have hsum : ((List.finRange m).map (fun i => (packets i).length)).sum ≤ m * bound := by
    simpa only [List.length_map, List.length_finRange, Nat.nsmul_eq_mul] using
      List.sum_le_length_nsmul ((List.finRange m).map (fun i => (packets i).length)) bound (by
        intro a ha
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        exact hpacket i)
  simp only [assemblePackets, List.length_append, List.length_flatMap, liftPacket, List.length_map]
  rw [Nat.mul_succ, Nat.mul_comm bound m]
  exact (Nat.add_le_add hcommon hsum).trans_eq (Nat.add_comm ..)

theorem project_liftPacket {m : Nat} (d : Fin (m + 1)) (w : List (Move 1)) :
    (liftPacket d w).flatMap projectMove = Cube.depthWord d (w.flatMap projectMove) := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    simp only [liftPacket, Cube.depthWord] at ih
    rcases t with ⟨a, _ | ⟨j, b⟩, θ⟩ <;>
      simp [liftPacket, Cube.depthWord, mapDepthMove, projectMove, mapCoord, Cube.mapMove, ih]

theorem project_assemblePackets {m : Nat} (common : List (Move 1)) (packets : Fin m → List (Move 1)) :
    (assemblePackets common packets).flatMap projectMove =
      Cube.localPreprocess (Cube.depthWord 0 (common.flatMap projectMove))
        (fun i => Cube.depthWord i.succ ((packets i).flatMap projectMove)) := by
  simp only [assemblePackets, Cube.localPreprocess, List.flatMap_append, project_liftPacket]
  congr 1
  rw [List.flatMap_assoc]
  exact List.flatMap_congr fun i _ => project_liftPacket i.succ (packets i)

end Rubik.Cube.Odd
