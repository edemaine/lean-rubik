module

public import Rubik.CenterPairReplay
public import Rubik.PreprocessReference
public import Rubik.CenterPlanInput
import Mathlib.Tactic

/-! Off-diagonal center-color updates can be computed on the fixed
six-by-six reference cube from the three bounded preprocessing packets. -/

@[expose] public section

namespace Rubik.Cube

def referencePacket (tag : Fin 3) (w : List (Move 1)) : List (Move 2) :=
  w.map (mapMove fun d => if d = 0 then 0 else tag)

def referenceCenterUpdate {m : ℕ} (pre : List (Move 1))
    (blocks : Fin m → List (Move 1)) (i j : Fin m) : List (Move 2) :=
  referencePacket 0 pre ++
    if i < j then referencePacket 1 (blocks i) ++ referencePacket 2 (blocks j)
    else referencePacket 2 (blocks j) ++ referencePacket 1 (blocks i)

private theorem referencePacket_lift {m : ℕ} (d e : Fin (m + 1)) (a : Fin 3)
    (w : List (Move 1)) :
    (referencePacket a w).map (mapMove (instantiateDepth d e)) =
      depthWord (instantiateDepth d e a) w := by
  unfold referencePacket depthWord
  rw [List.map_map]
  congr 1
  funext t
  rcases t with ⟨axis, ⟨k, side⟩, angle⟩
  fin_cases k <;> rfl

theorem referenceCenterUpdate_lift {m : ℕ} (pre : List (Move 1)) (blocks : Fin m → List (Move 1))
    {i j : Fin m} (h : i ≠ j) :
    (referenceCenterUpdate pre blocks i j).map (mapMove (instantiateDepth i.succ j.succ)) =
      centerPacketWord (depthWord 0 pre) (fun a => depthWord a.succ (blocks a)) i j := by
  unfold referenceCenterUpdate centerPacketWord centerPacketIndices
  by_cases he : i < j <;>
    simp only [he, h, ite_false, ite_true, List.map_append, referencePacket_lift, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, instantiateDepth]

/-- The reference word describes where each original color is read when
preprocessing an off-diagonal center orbit. -/
theorem referenceCenterUpdate_correct {m : ℕ} (pre : List (Move 1)) (blocks : Fin m → List (Move 1))
    (hzero : ∀ a, eval (projectMove 0) (blocks a) = 1) (q : State m) {i j : Fin m} (h : i ≠ j)
    (k : Fin 24) :
    orbitColor i.succ j.succ
      (execute (localPreprocess (depthWord 0 pre) (fun a => depthWord a.succ (blocks a))) q) k =
      q (mapSticker (instantiateDepth i.succ j.succ) rfl
        ((eval permutation (referenceCenterUpdate pre blocks i j)).symm (speffz 1 2 k))) := by
  let f := instantiateDepth i.succ j.succ
  have hi := instantiateDepth_injective (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
    (fun he => h (Fin.succ_injective _ he))
  have hz (a : Fin m) : eval (projectMove 0) (depthWord a.succ (blocks a)) = 1 :=
    (project_zero_depthWord (Fin.succ_ne_zero a) _).trans (hzero a)
  rw [← centerPacketWord_colors (depthWord 0 pre) (fun a => depthWord a.succ (blocks a)) (fun i => depthWord_scope i.succ (blocks i)) hz]
  rw [← referenceCenterUpdate_lift pre blocks h]
  let w := referenceCenterUpdate pre blocks i j
  let s := speffz (m := 2) 1 2 k
  change q ((eval permutation (w.map (mapMove f))).symm (speffz i.succ j.succ k)) = _
  apply congrArg q
  rw [← mapSpeffz i.succ j.succ k]
  apply (Equiv.symm_apply_eq _).mpr
  rw [← mapSticker_word f rfl w (fun t _ d he => hi he), Equiv.apply_symm_apply]

/-- Construct the routing input for one cell from the original coloring,
using the same reference word at any physical depth. -/
def replayCenterCell {m : ℕ} (pre : List (Move 1)) (blocks : Fin m → List (Move 1))
    (q : State m) (i j : Fin m) (k : Fin 24) : Network.Color :=
  if i = j then Network.orbitTarget k
  else faceIndex (q (mapSticker (instantiateDepth i.succ j.succ) rfl
    ((eval permutation (referenceCenterUpdate pre blocks i j)).symm (speffz 1 2 k))))

theorem replayCenterCell_correct {m : ℕ} (pre : List (Move 1)) (blocks : Fin m → List (Move 1))
    (hzero : ∀ a, eval (projectMove 0) (blocks a) = 1) (q : State m) (i j : Fin m) :
    replayCenterCell pre blocks q i j =
      CenterPlanRAM.cellColors (execute (localPreprocess (depthWord 0 pre) (fun a => depthWord a.succ (blocks a))) q) i j := by
  funext k
  by_cases h : i = j
  · simp [replayCenterCell, CenterPlanRAM.cellColors, h]
  · simp only [replayCenterCell, CenterPlanRAM.cellColors, h, ite_false, Function.comp_apply]
    rw [referenceCenterUpdate_correct pre blocks hzero q h k]

end Rubik.Cube
