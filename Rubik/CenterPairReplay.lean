module

public import Rubik.CenterPreprocessLocal
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! Apply the local preprocessing packets for one center orbit by direct
row and column lookup. -/

@[expose] public section

namespace Rubik.Cube

def centerPacketIndices {m : ℕ} (i j : Fin m) : List (Fin m) :=
  if i = j then [i] else if i < j then [i,j] else [j,i]

theorem centerPacketIndices_eq {m : ℕ} (i j : Fin m) :
    centerPacketIndices i j = (List.finRange m).filter (fun a => a.succ == i.succ || a.succ == j.succ) := by
  have hs : ∀ a : Fin m, a ∈ centerPacketIndices i j ↔ a = i ∨ a = j := by
    intro a
    by_cases h : i = j
    · subst j; simp [centerPacketIndices]
    · by_cases h' : i < j <;> simp [centerPacketIndices, h, h', or_comm]
  have hn : (centerPacketIndices i j).Nodup := by
    by_cases h : i = j
    · simp [centerPacketIndices, h]
    · by_cases h' : i < j <;> simp [centerPacketIndices, h, h', Ne.symm h]
  have hp : (centerPacketIndices i j).Pairwise (· ≤ ·) := by
    by_cases h : i = j
    · simp [centerPacketIndices, h]
    · by_cases h' : i < j
      · simp [centerPacketIndices, h, h', h'.le]
      · simp [centerPacketIndices, h, h', le_of_not_gt h']
  apply List.Perm.eq_of_pairwise' hp ((List.pairwise_le_finRange m).filter _)
  apply (List.perm_ext_iff_of_nodup hn ((List.nodup_finRange m).filter _)).mpr
  intro a
  rw [hs]
  simp [List.mem_finRange, Fin.succ_inj]

def centerPacketWord {m : ℕ} (pre : List (Move m)) (blocks : Fin m → List (Move m))
    (i j : Fin m) : List (Move m) :=
  pre ++ (centerPacketIndices i j).flatMap blocks

theorem centerPacketWord_length {m bound : ℕ}
    (pre : List (Move m)) (blocks : Fin m → List (Move m)) (i j : Fin m)
    (hpre : pre.length ≤ bound) (hb : ∀ a, (blocks a).length ≤ bound) :
    (centerPacketWord pre blocks i j).length ≤ 3 * bound := by
  by_cases h : i = j
  · subst j
    simp [centerPacketWord, centerPacketIndices]
    have := hb i
    omega
  · by_cases h' : i < j <;>
      simp [centerPacketWord, centerPacketIndices, h, h'] <;>
      have hi := hb i <;> have hj := hb j <;> omega

/-- Updating one orbit's input colors needs only its two local packets
and the common outer word. -/
theorem centerPacketWord_colors {m : ℕ} (pre : List (Move m)) (blocks : Fin m → List (Move m))
    (hdepth : ∀ i t, t ∈ blocks i → t.2.1.1 = 0 ∨ t.2.1.1 = i.succ)
    (hzero : ∀ i, eval (projectMove 0) (blocks i) = 1)
    (q : State m) (i j : Fin m) :
    orbitColor i.succ j.succ (execute (centerPacketWord pre blocks i j) q) =
      orbitColor i.succ j.succ (execute (localPreprocess pre blocks) q) := by
  have he (k : Fin 24) :
      eval permutation (localPreprocess pre blocks) (speffz i.succ j.succ k) =
        eval permutation (centerPacketWord pre blocks i j) (speffz i.succ j.succ k) := by
    rw [centerPacketWord, centerPacketIndices_eq]
    exact centerCorrection_skip (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) blocks
      hdepth hzero pre _ k
  funext k
  let w := localPreprocess pre blocks
  let v := centerPacketWord pre blocks i j
  obtain ⟨r, hr⟩ := word_preserves_orbit i.succ j.succ (undo inverse w) k
  rw [eval_undo _ _ inverse_perm] at hr
  have hb : (eval permutation v).symm (speffz i.succ j.succ k) = speffz i.succ j.succ r := by
    apply (Equiv.symm_apply_eq _).mpr
    rw [← he, ← hr]
    exact ((eval permutation w).apply_symm_apply _).symm
  exact congrArg q (hb.trans hr.symm)

end Rubik.Cube
