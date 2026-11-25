module

public import Rubik.OddHTMKernelPhase17Orbit
public import Rubik.OddHTMRoutedPhase18Cover
public import Rubik.OddHTMKernelShallow
import Mathlib.Tactic

/-! Short corner paths and symmetry extend the full and partial seed rows to the subgroup. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover

theorem RemainingRowSound.of_checked {c : Fin 40320} {bits : Nat}
    (row : RowSound 17 c bits) (checked : checkCompleteRow c bits = true) : RemainingRowSound c := by
  intro g corner missing
  let q := PairedPhaseTwo.coords g
  have hx : (exceptionBits c).testBit (bitIndex q.2.1 q.2.2) = false := by
    rw [← corner]
    exact exceptionBits_clear g missing
  have he := congrArg (fun n : Nat => n.testBit (bitIndex q.2.1 q.2.2)) (beq_iff_eq.mp checked)
  rw [Nat.testBit_and, physicalBits_marked, Bool.and_true, Nat.testBit_or, hx, Bool.or_false] at he
  exact row g corner he

def Phase17SeedSound (s : Nat × Fin 40320) : Prop :=
  if s.1 ≤ 16 then RowSound s.1 s.2 physicalBits else RemainingRowSound s.2

def phase17PathCode (codes : Nat) (i : Fin 1672) : Nat :=
  (codes >>> (33 * i.val)) % 2 ^ 33

def phase17PathCorner (codes : Nat) (i : Fin 1672) : Fin 40320 :=
  Fin.ofNat _ (phase17PathCode codes i % 2 ^ 16)

def phase17PathSeed (codes : Nat) (i : Fin 1672) : Fin 121 :=
  Fin.ofNat _ ((phase17PathCode codes i >>> 16) % 128)

def phase17Path (codes : Nat) (i : Fin 1672) : List (Fin 10 × Bool) :=
  [23, 28].filterMap fun shift =>
    let m := (phase17PathCode codes i >>> shift) % 32
    if m = 0 then none else some (Fin.ofNat _ (m - 1), decide (10 ≤ m - 1))

def checkPhase17Path (seeds : Fin 121 → Nat × Fin 40320) (codes : Nat) (i : Fin 1672) : Bool :=
  let s := seeds (phase17PathSeed codes i)
  if s.1 ≤ 16 then
    (pullCornerPath (phase17Path codes i) (phase17PathCorner codes i) == s.2) &&
      decide (s.1 + (phase17Path codes i).length ≤ 17)
  else phase17PathCorner codes i == s.2

theorem phase17Path_sound {seeds : Fin 121 → Nat × Fin 40320} {codes : Nat}
    (rows : ∀ j, Phase17SeedSound (seeds j)) (i : Fin 1672)
    (checked : checkPhase17Path seeds codes i = true) : RemainingRowSound (phase17PathCorner codes i) := by
  let s := seeds (phase17PathSeed codes i)
  have seed : Phase17SeedSound s := rows _
  by_cases full : s.1 ≤ 16
  · have hr : RowSound s.1 s.2 physicalBits := by
      simpa only [Phase17SeedSound, full, ite_true] using seed
    have ok : ((pullCornerPath (phase17Path codes i) (phase17PathCorner codes i) == s.2) &&
        decide (s.1 + (phase17Path codes i).length ≤ 17)) = true := by
      simpa only [checkPhase17Path, show (seeds (phase17PathSeed codes i)).1 ≤ 16 from full, ite_true] using checked
    obtain ⟨path, budget⟩ := Bool.and_eq_true_iff.mp ok
    exact RemainingRowSound.of_full ((RowSound.full_corner_steps hr _ (beq_iff_eq.mp path)).mono
      (of_decide_eq_true budget))
  · have hr : RemainingRowSound s.2 := by
      simpa only [Phase17SeedSound, full, ite_false] using seed
    have ok : (phase17PathCorner codes i == s.2) = true := by
      simpa only [checkPhase17Path, show ¬ (seeds (phase17PathSeed codes i)).1 ≤ 16 from full, ite_false] using checked
    rw [beq_iff_eq.mp ok]
    exact hr

def checkPhase17Block (codes : Nat) (b : Fin 80) (data : Nat) : Bool :=
  (List.finRange 504).all fun i =>
    checkOrbitCorner (phase18BlockAxial data i) (phase18BlockInverse data i) (phase18BlockCorner b i)
      (phase17PathCorner codes (phase18BlockPath data i))

theorem phase17Ball_of_seed_cover {seeds : Fin 121 → Nat × Fin 40320} {codes : Nat}
    (rows : ∀ j, Phase17SeedSound (seeds j))
    (paths : ∀ i, checkPhase17Path seeds codes i = true)
    (blocks : ∀ b, ∃ data, checkPhase17Block codes b data = true)
    (stable : ∀ s, PreservesExceptions (axialConjugate s)) (stableInv : PreservesExceptions Inv.inv) :
    Phase17BallSound := by
  intro g missing
  let c := (PairedPhaseTwo.coords g).1
  let b : Fin 80 := ⟨c.val / 504, by have := c.isLt; omega⟩
  let i : Fin 504 := ⟨c.val % 504, Nat.mod_lt _ (by decide)⟩
  have h : c = phase18BlockCorner b i := Fin.ext (by
    change c.val = 504 * (c.val / 504) + c.val % 504
    omega)
  obtain ⟨data, ok⟩ := blocks b
  have check := List.all_eq_true.mp ok i (List.mem_finRange i)
  have orbit := checkOrbitCorner_sound check
  have seed := phase17Path_sound rows (phase18BlockPath data i) (paths _)
  have covered := RemainingRowSound.orbit (phase18BlockAxial data i) (phase18BlockInverse data i)
    (stable _) stableInv (orbit.symm ▸ seed)
  exact covered g h missing

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
