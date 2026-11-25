module

public import Rubik.OddHTMKernelCosetCornerCover
public import Rubik.OddHTMRoutedPhase18Cover
import Mathlib.Tactic

/-! Packed corner coverage for a depth-four coset certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

def depthFourPosition (base : List (Fin 18)) : PositionPerm := eval action (base.map turnAt)

def depthFourRowCorner (code : Nat) : Fin 40320 := Fin.ofNat _ (code % 65536)

def depthFourPartialIndex {n : Nat} [NeZero n] (code : Nat) : Fin n := Fin.ofNat _ ((code >>> 17) % 128)

def depthFourSource {seeds : Nat} [NeZero seeds] (code : Nat) : CosetRowSource 16 seeds :=
  let move := (code >>> 65) % 32
  ⟨Fin.ofNat _ ((code >>> 17) % 16), Fin.ofNat _ ((code >>> 21) % 65536),
    Fin.ofNat _ ((code >>> 37) % 16), code.testBit 41, Fin.ofNat _ ((code >>> 42) % 65536),
    Fin.ofNat _ ((code >>> 58) % 128),
    if move = 0 then [] else [(Fin.ofNat _ (move - 1), decide (10 ≤ move - 1))]⟩

def checkDepthFourRow {m n : Nat} [NeZero m] [NeZero n]
    (entries : Fin 16 → CosetEntryWord) (seeds : Fin m → Nat × Fin 40320)
    (partialCorner : Fin n → Fin 40320) (code : Nat) : Bool :=
  if code.testBit 16 then depthFourRowCorner code == partialCorner (depthFourPartialIndex code)
  else (depthFourSource code).check entries seeds 20 (depthFourRowCorner code)

theorem checkDepthFourRow_sound {m n : Nat} [NeZero m] [NeZero n]
    {entries : Fin 16 → CosetEntryWord} {seeds : Fin m → Nat × Fin 40320}
    {partialCorner : Fin n → Fin 40320} {base : List (Fin 18)} {code : Nat}
    (entry : ∀ i, (entries i).check base = true)
    (full : ∀ i, RowSound (seeds i).1 (seeds i).2 physicalBits)
    (partialRows : ∀ i, CosetRowSound (depthFourPosition base) 20 (partialCorner i) physicalBits)
    (checked : checkDepthFourRow entries seeds partialCorner code = true) :
    CosetRowSound (depthFourPosition base) 20 (depthFourRowCorner code) physicalBits := by
  cases h : code.testBit 16
  · have test : (depthFourSource code).check entries seeds 20 (depthFourRowCorner code) = true := by
      simpa only [checkDepthFourRow, h, Bool.false_eq_true, ite_false] using checked
    exact CosetRowSource.sound (entry _) (full _) test
  · have eq : depthFourRowCorner code = partialCorner (depthFourPartialIndex code) := by
      simpa only [checkDepthFourRow, h, ite_true, beq_iff_eq] using checked
    rw [eq]
    exact partialRows _

def depthFourRouteCode (block : Nat) (i : Fin 504) : Nat := (block >>> (32 * i.val)) % 2 ^ 32

def depthFourRouteRow (code : Nat) : Fin 5376 := Fin.ofNat _ (code % 8192)

def depthFourRouteAxis (code : Nat) : Fin 8 := Fin.ofNat _ ((code >>> 13) % 8)

def depthFourRouteConjugate (code : Nat) : Fin 40320 := Fin.ofNat _ ((code >>> 16) % 65536)

def checkDepthFourRoute (axes : Fin 8 → Fin 16) (adjustment : Fin 8 → List (Fin 10))
    (rows : Fin 5376 → Nat) (b : Fin 80) (block : Nat) : Bool :=
  (List.finRange 504).all fun i =>
    let code := depthFourRouteCode block i
    let axis := depthFourRouteAxis code
    checkCosetCornerImage (axes axis) (adjustment axis) (phase18BlockCorner b i)
      (depthFourRouteConjugate code) (depthFourRowCorner (rows (depthFourRouteRow code)))

theorem checkDepthFourRoute_sound {axes : Fin 8 → Fin 16} {adjustment : Fin 8 → List (Fin 10)}
    {rows : Fin 5376 → Nat} {base : List (Fin 18)}
    (rel : ∀ axis, depthFourPosition base * (routedPhaseWord (adjustment axis)).val =
      (axialSlot (axes axis)).val⁻¹ * depthFourPosition base * (axialSlot (axes axis)).val)
    (solved : ∀ i, CosetRowSound (depthFourPosition base) 20 (depthFourRowCorner (rows i)) physicalBits)
    (blocks : ∀ b, ∃ block, checkDepthFourRoute axes adjustment rows b block = true)
    (corner : Fin 40320) : CosetRowSound (depthFourPosition base) 20 corner physicalBits := by
  let b : Fin 80 := ⟨corner.val / 504, by have := corner.isLt; omega⟩
  let i : Fin 504 := ⟨corner.val % 504, Nat.mod_lt _ (by decide)⟩
  have eq : phase18BlockCorner b i = corner := Fin.ext (Nat.div_add_mod corner.val 504)
  obtain ⟨block, checked⟩ := blocks b
  have ok := checkCosetCornerImage_sound (List.all_eq_true.mp checked i (List.mem_finRange i))
  rw [eq] at ok
  apply CosetRowSound.full_axial _ _ (rel (depthFourRouteAxis (depthFourRouteCode block i)))
  rw [ok]
  exact solved _

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
