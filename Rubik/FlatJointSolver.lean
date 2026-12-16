module

public import Rubik.FlatJointBlocks
public import Rubik.Slotnet61Asymptotics
import all Rubik.Slotnet61Asymptotics
import Mathlib.Tactic

/-! Tile each strip with fixed blocks, using a palette independently on
each block. Short final blocks are completed with solved orbits. -/

@[expose] public section

namespace Rubik.Flat.JointRouting

open Finset
open Conjugated (parity)
open RectangleStage (stripRows)

abbrev Input (m : ℕ) := Fin m → Fin m → ValidOrbit

def board {m : ℕ} (q : Input m) : Board (Fin m) (Fin m) := fun i j => (q i j).val

def width (t u : ℕ) : ℕ := blockRows t * u
def patternCap (t u : ℕ) : ℕ := 2 ^ (blockBits t * u)

def blockInput {m B : ℕ} (q : Input m) (block : ℕ) (j : Fin m) : Request B :=
  fun a => if h : block * B + a.val < m then q ⟨block * B + a.val, h⟩ j else ⟨solved, rfl⟩

@[simp] theorem blockInput_at {m B : ℕ} (hB : 0 < B) (q : Input m) (i j : Fin m) :
    blockInput q (i.val / B) j ⟨i.val % B, Nat.mod_lt _ hB⟩ = q i j := by
  have h : i.val / B * B + i.val % B = i.val := by
    rw [Nat.mul_comm (i.val / B) B, Nat.add_comm, Nat.mod_add_div]
  simp [blockInput, h, i.isLt]

def codes {m t : ℕ} (p : Portfolio t) (ht : 0 < t) (u : ℕ)
    (q : Input m) (i j : Fin m) : Fin 2097152 :=
  bitCode (p.route (parity (i.val / width t u)) (blockInput q (i.val / blockRows t) j)
    ⟨i.val % blockRows t, Nat.mod_lt _ (by unfold blockRows; positivity)⟩)

theorem codes_solve {m t : ℕ} (p : Portfolio t) (ht : 0 < t) (u : ℕ)
    (q : Input m) (i j : Fin m) :
    run (parity (i.val / width t u)) (codes p ht u q i j) (board q i j) = solved := by
  have hs := p.solves (parity (i.val / width t u)) (blockInput q (i.val / blockRows t) j)
    ⟨i.val % blockRows t, Nat.mod_lt _ (by unfold blockRows; positivity)⟩
  rw [blockInput_at (by unfold blockRows; positivity)] at hs
  exact hs

private theorem block_index {t u : ℕ} {i k : ℕ} (hk : i / width t u = k) :
    k * u + (i / blockRows t) % u = i / blockRows t := by
  rw [← hk, width, ← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

/-- A column pattern is the concatenation of at most one palette choice
per block of the strip. -/
theorem patterns_le {m t : ℕ} (p : Portfolio t) (ht : 0 < t) {u : ℕ} (hu : 0 < u)
    (q : Input m) (k : JointCover.Pass) (strip : ℕ) :
    ((univ : Finset (Fin m)).image (FourChoice.columnPattern (symbols (width t u) k.val
      (codes p ht u q)) (stripRows m (width t u) strip))).card ≤ patternCap t u := by
  classical
  let palette := p.palettes (parity strip) k
  let rows := stripRows m (width t u) strip
  let labels (j : Fin m) (b : Fin u) : palette :=
    ⟨fun a => p.route (parity strip) (blockInput q (strip * u + b.val) j) a k,
      p.uses (parity strip) _ k⟩
  let assemble (f : Fin u → palette) (i : rows) : Fin 4 :=
    let pass := stepAt (parity strip) k.val
    let b : Fin u := ⟨(i.val.val / blockRows t) % u, Nat.mod_lt _ hu⟩
    let a : Fin (blockRows t) := ⟨i.val.val % blockRows t,
      Nat.mod_lt _ (by unfold blockRows; positivity)⟩
    if (f b).val a then pass.highChoice else pass.lowChoice
  have he (j : Fin m) :
      FourChoice.columnPattern (symbols (width t u) k.val (codes p ht u q)) rows j =
        assemble (labels j) := by
    funext i
    have hi : i.val.val / width t u = strip := (mem_filter.mp i.property).2
    simp [FourChoice.columnPattern, assemble, labels, symbols, codes, hi, block_index hi]
  have hf : FourChoice.columnPattern (symbols (width t u) k.val (codes p ht u q)) rows =
      assemble ∘ labels := funext he
  change ((univ : Finset (Fin m)).image (FourChoice.columnPattern (symbols (width t u) k.val
    (codes p ht u q)) rows)).card ≤ _
  rw [hf, ← image_image]
  refine card_image_le.trans ((card_le_univ _).trans ?_)
  rw [Fintype.card_pi_const, Fintype.card_coe, patternCap, pow_mul]
  exact Nat.pow_le_pow_left (p.size _ _) _

def moveBudget (m t u : ℕ) : ℕ :=
  21 * ((m / width t u + 2) * (m + 4 * width t u * patternCap t u) + 2 * m)

noncomputable def solve {m t : ℕ} (p : Portfolio t) (ht : 0 < t) (u : ℕ) (q : Input m) :
    Sparse.Word m := routeWord (width t u) (codes p ht u q)

theorem solve_correct {m t : ℕ} (p : Portfolio t) (ht : 0 < t) (u : ℕ) (q : Input m) :
    execute (solve p ht u q) (board q) = fun _ _ => solved := by
  funext i j
  exact (execute_routeWord _ _ _ i j).trans (codes_solve p ht u q i j)

theorem solve_length {m t u : ℕ} (p : Portfolio t) (ht : 0 < t) (hu : 0 < u) (q : Input m) :
    (solve p ht u q).length ≤ moveBudget m t u := by
  exact routeWord_length _ _ (by unfold width blockRows; positivity) _ (fun k hk strip =>
    patterns_le p ht hu q ⟨k, hk⟩ strip)

end Rubik.Flat.JointRouting
