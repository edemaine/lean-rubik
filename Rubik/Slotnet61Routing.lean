module

public import Rubik.Permnet61Color
public import Rubik.TwoOptionNetworkBitmap
public import Rubik.TwoOptionNetworkCompose
import Mathlib.Tactic

/-! The slotnet61 wire schedule from the draft appendix separates two
eight-wire groups in succession. Binary coverage and restriction to each
group suffice for all six-color inputs. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Network TwoOptionNetwork

abbrev SwapOptions (n : Nat) := Bool → List (Fin n × Fin n)

def chooseSwaps {n : Nat} (off on : List (Fin n × Fin n)) : SwapOptions n :=
  fun b => if b then on else off

def split24 : List (SwapOptions 24) := [
  chooseSwaps [(15, 17), (15, 16), (15, 21)] [(5, 8), (5, 19), (5, 14)],
  chooseSwaps [(0, 21), (0, 6), (0, 17)] [(1, 23), (1, 22), (1, 14)],
  chooseSwaps [(9, 16), (9, 23), (9, 15)] [(3, 12), (3, 8), (3, 18)],
  chooseSwaps [(7, 14), (7, 16), (7, 11)] [(6, 10), (6, 18), (6, 13)],
  chooseSwaps [(2, 5), (2, 14), (2, 11)] [(3, 23), (3, 9), (3, 15)],
  chooseSwaps [(4, 21), (4, 19), (4, 18)] [(7, 10), (7, 9), (7, 22)],
  chooseSwaps [(2, 17), (2, 8), (2, 15)] [(3, 4), (3, 5), (3, 10)],
  chooseSwaps [(0, 11), (0, 16), (0, 18)] [(4, 19), (4, 12), (4, 13)],
  chooseSwaps [(2, 12), (2, 21), (2, 11)] [(4, 23), (4, 9), (4, 20)],
  chooseSwaps [(1, 23), (1, 17), (1, 7)] [(4, 13), (4, 22), (4, 12)],
  chooseSwaps [(4, 6), (4, 16), (4, 17)] [(2, 10), (2, 8), (2, 5)],
  chooseSwaps [(7, 23), (7, 9), (7, 12)] [(0, 14), (0, 21), (0, 13)],
  chooseSwaps [(1, 2), (1, 18), (1, 15)] [(3, 20), (3, 5), (3, 4)],
  chooseSwaps [(1, 6), (1, 14), (1, 11)] [(0, 1), (0, 13), (0, 12)],
  chooseSwaps [(6, 12), (6, 15), (6, 18)] [(5, 19), (5, 20), (5, 23)],
  chooseSwaps [(1, 16), (1, 18), (1, 19)] [(7, 14), (7, 10), (7, 21)],
  chooseSwaps [(14, 18), (14, 19), (14, 17)] [(5, 15), (5, 23), (5, 19)],
  chooseSwaps [(6, 18), (6, 11), (6, 16)] [(1, 7), (1, 8), (1, 18)],
  chooseSwaps [(3, 14), (3, 4), (3, 15)] [(5, 11), (5, 16), (5, 15)],
  chooseSwaps [(8, 21), (8, 9), (8, 10)] [(0, 16), (0, 13), (0, 21)],
  chooseSwaps [(8, 14), (8, 20), (8, 10)] [(8, 17), (8, 18), (8, 14)],
  chooseSwaps [(6, 7), (6, 11), (6, 17)] [(3, 4), (3, 18), (3, 8)],
  chooseSwaps [(8, 15), (8, 10), (8, 19)] [(2, 8), (2, 10), (2, 16)],
  chooseSwaps [(7, 10), (7, 17), (7, 12)] [(1, 19), (1, 8), (1, 21)]
]

def split16 : List (SwapOptions 16) := [
  chooseSwaps [(3, 10), (3, 9), (3, 7)] [(0, 2), (0, 10), (0, 1)],
  chooseSwaps [(2, 3), (2, 11), (2, 9)] [(1, 7), (1, 10), (1, 3)],
  chooseSwaps [(0, 8), (0, 13), (0, 7)] [(1, 4), (1, 8), (1, 3)],
  chooseSwaps [(8, 13), (8, 9), (8, 10)] [(1, 11), (1, 10), (1, 9)],
  chooseSwaps [(0, 3), (0, 2), (0, 12)] [(3, 7), (3, 8), (3, 4)],
  chooseSwaps [(1, 13), (1, 10), (1, 9)] [(1, 9), (1, 11), (1, 8)],
  chooseSwaps [(2, 10), (2, 3), (2, 4)] [(2, 11), (2, 10), (2, 4)],
  chooseSwaps [(1, 7), (1, 4), (1, 2)] [(2, 7), (2, 9), (2, 4)],
  chooseSwaps [(7, 15), (7, 11), (7, 8)] [(4, 11), (4, 8), (4, 7)],
  chooseSwaps [(2, 3), (2, 9), (2, 8)] [(3, 9), (3, 8), (3, 6)],
  chooseSwaps [(0, 11), (0, 10), (0, 2)] [(0, 11), (0, 10), (0, 9)],
  chooseSwaps [(3, 14), (3, 8), (3, 11)] [(1, 11), (1, 3), (1, 14)],
  chooseSwaps [(1, 12), (1, 10), (1, 13)] [(1, 10), (1, 13), (1, 12)],
  chooseSwaps [(0, 3), (0, 4), (0, 8)] [(0, 3), (0, 4), (0, 11)],
  chooseSwaps [(1, 7), (1, 4), (1, 8)] [(1, 7), (1, 13), (1, 8)],
  chooseSwaps [(2, 15), (2, 5), (2, 3)] [(2, 15), (2, 5), (2, 9)]
]

def finishFirst : List (SwapOptions 8) := [
  chooseSwaps [(1, 3), (1, 6), (1, 4)] [(2, 3), (2, 6), (2, 5)],
  chooseSwaps [(0, 7), (0, 1), (0, 3)] [(1, 6), (1, 4), (1, 7)],
  chooseSwaps [(1, 2), (1, 5), (1, 3)] [(2, 6), (2, 4), (2, 3)],
  chooseSwaps [(0, 1), (0, 7), (0, 4)] [(1, 6), (1, 4), (1, 7)],
  chooseSwaps [(1, 5), (1, 3), (1, 2)] [(2, 5), (2, 6), (2, 4)],
  chooseSwaps [(0, 7), (0, 1), (0, 4)] [(0, 1), (0, 6), (0, 3)],
  chooseSwaps [(2, 4), (2, 3), (2, 6)] [(3, 6), (3, 5), (3, 4)]
]

def finishSecond : List (SwapOptions 8) := [
  chooseSwaps [(0, 6), (0, 3), (0, 5)] [(1, 4), (1, 3), (1, 6)],
  chooseSwaps [(0, 3), (0, 2), (0, 7)] [(1, 6), (1, 3), (1, 2)],
  chooseSwaps [(1, 3), (1, 5), (1, 6)] [(0, 5), (0, 2), (0, 3)],
  chooseSwaps [(2, 3), (2, 4), (2, 7)] [(0, 1), (0, 7), (0, 4)],
  chooseSwaps [(0, 6), (0, 4), (0, 2)] [(1, 2), (1, 6), (1, 3)],
  chooseSwaps [(0, 4), (0, 1), (0, 3)] [(2, 4), (2, 3), (2, 7)],
  chooseSwaps [(1, 3), (1, 5), (1, 6)] [(0, 1), (0, 3), (0, 5)]
]

def finishThird : List (SwapOptions 8) := [
  chooseSwaps [(0, 5), (0, 2), (0, 7)] [(0, 6), (0, 1), (0, 2)],
  chooseSwaps [(0, 3), (0, 7), (0, 1)] [(3, 4), (3, 7), (3, 5)],
  chooseSwaps [(2, 5), (2, 3), (2, 6)] [(1, 6), (1, 5), (1, 7)],
  chooseSwaps [(3, 7), (1, 2)] [(2, 6), (1, 7)],
  chooseSwaps [(1, 5), (1, 3), (1, 2)] [(1, 4), (1, 5), (1, 2)],
  chooseSwaps [(1, 3), (1, 7), (1, 5)] [(0, 3), (0, 2), (0, 5)],
  chooseSwaps [(0, 4), (0, 7), (0, 2)] [(3, 5), (3, 4), (3, 7)]
]

def finish (g : Fin 3) : List (SwapOptions 8) :=
  if g = 0 then finishFirst else if g = 1 then finishSecond else finishThird

def colorStages {n : Nat} (stages : List (SwapOptions n)) :
    List (Bool → Equiv.Perm (Fin n → Color)) :=
  stages.map fun options b => Rubik.eval colorSwap (options b)

def tail : List (Bool → Equiv.Perm (Fin 16 → Color)) :=
  colorStages split16 ++ ((colorStages (finish 1)).map fun stage b => onLeft (m := 8) (stage b)) ++
    ((colorStages (finish 2)).map fun stage b => onRight (n := 8) (stage b))

def stages : List (Bool → Equiv.Perm (Fin 24 → Color)) :=
  colorStages split24 ++ ((colorStages (finish 0)).map fun stage b => onLeft (m := 16) (stage b)) ++
    (tail.map fun stage b => onRight (n := 8) (stage b))

theorem stages_length : stages.length = 61 := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem split24Checked : binaryReachable split24 255#24 = weightBitmap 24 8 := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem split16Checked : binaryReachable split16 255#16 = weightBitmap 16 8 := by
  decide +kernel

private theorem finishChecked (g : Fin 3) :
    binaryReachable (finish g) 15#8 = weightBitmap 8 4 := by
  fin_cases g <;> decide +kernel

private theorem constantRoutes {n : Nat} (c : Color) (q : Fin n → Color)
    (h : Reorders (fun _ => c) q) : Routes [] q (fun _ => c) := by
  obtain ⟨_, rfl⟩ := h
  rfl

private theorem finish_routes (g : Fin 3) (a b : Color) (hab : a ≠ b)
    (q : Fin 8 → Color) (hq : Reorders (pairTarget a b) q) :
    Routes (colorStages (finish g)) q (pairTarget a b) := by
  let flag := fun c : Color => decide (c = a)
  have hl : ∀ _ : Fin 4, flag a = true := fun _ => by simp [flag]
  have hr : ∀ _ : Fin 4, flag b = false := fun _ => by simp [flag, hab.symm]
  have hm : pack (flag ∘ pairTarget a b) = 15#8 :=
    (pack_partition _ _ flag hl hr).trans (by decide)
  have hc : ∀ x : BitVec 8, x.cpop.toNat = (pack (flag ∘ pairTarget a b)).cpop.toNat →
      Routes ((finish g).map fun options b => Rubik.eval bitSwap (options b))
        x (pack (flag ∘ pairTarget a b)) := by
    rw [hm]
    exact fun _ hx => routes_of_binaryReachable_eq (finishChecked g) hx
  simpa [colorStages, pairTarget] using TwoOptionNetwork.sort_of_split
    (fun _ : Fin 4 => a) (fun _ : Fin 4 => b) flag hl hr (finish g) [] [] hc
    (constantRoutes a) (constantRoutes b) q hq

private theorem tail_routes (q : Fin 16 → Color) (hq : Reorders tailTarget q) :
    Routes tail q tailTarget := by
  let flag := fun c : Color => decide (c = 2 ∨ c = 3)
  have hl (i : Fin 8) : flag (pairTarget 2 3 i) = true := by fin_cases i <;> decide
  have hr (i : Fin 8) : flag (pairTarget 4 5 i) = false := by fin_cases i <;> decide
  have hm : pack (flag ∘ tailTarget) = 255#16 :=
    (pack_partition _ _ flag hl hr).trans (by decide)
  have hc : ∀ x : BitVec 16, x.cpop.toNat = (pack (flag ∘ tailTarget)).cpop.toNat →
      Routes (split16.map fun options b => Rubik.eval bitSwap (options b)) x
        (pack (flag ∘ tailTarget)) := by
    rw [hm]
    exact fun _ hx => routes_of_binaryReachable_eq split16Checked hx
  exact TwoOptionNetwork.sort_of_split _ _ flag hl hr split16 _ _ hc
    (finish_routes 1 2 3 (by decide)) (finish_routes 2 4 5 (by decide)) q hq

/-- The 61-stage two-option wire schedule routes each balanced coloring. -/
theorem sorts (q : Fin 24 → Color) (hq : Reorders orbitTarget q) :
    Routes stages q orbitTarget := by
  let flag := fun c : Color => decide (c = 0 ∨ c = 1)
  have hl (i : Fin 8) : flag (pairTarget 0 1 i) = true := by fin_cases i <;> decide
  have hr (i : Fin 16) : flag (tailTarget i) = false := by fin_cases i <;> decide
  have hm : pack (flag ∘ orbitTarget) = 255#24 :=
    (pack_partition _ _ flag hl hr).trans (by decide)
  have hc : ∀ x : BitVec 24, x.cpop.toNat = (pack (flag ∘ orbitTarget)).cpop.toNat →
      Routes (split24.map fun options b => Rubik.eval bitSwap (options b)) x
        (pack (flag ∘ orbitTarget)) := by
    rw [hm]
    exact fun _ hx => routes_of_binaryReachable_eq split24Checked hx
  exact TwoOptionNetwork.sort_of_split _ _ flag hl hr split24 _ _ hc
    (finish_routes 0 0 1 (by decide)) tail_routes q hq

end Rubik.Cube.Slotnet61
