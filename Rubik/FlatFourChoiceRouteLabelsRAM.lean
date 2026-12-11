module

public import Rubik.FlatTernaryRouteLabelsRAM
public import Rubik.FlatFourChoiceBlockLookupRAM
public import Rubik.FlatFourChoiceRowFlagsRAM
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Translate a block lookup's packed choices into the three column-pass
patterns. An orbit word carries its four colors and both strip parities. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RouteLabelsRAM

export Rubik.Flat.Ternary.RouteLabelsRAM (taggedOrbit taggedOrbit_lt Registers index limit source target table one radix packed code exec labelAt)

open Cslib.WordRAM

def allowedWord (word : ℕ) : ℕ :=
  if word < 64 then BlockLookupRAM.bitmap
    (allowed (word.testBit 5) (word.testBit 4) (RowFlagsRAM.decodeOrbit word))
  else 65535

def routeLabel (p r : Bool) (q : Orbit) (a : Fin 16) : ℕ :=
  let first := symbol p r a
  first.val + 4 * ((tailFor p r first q).getD 0).val

def routeTable (key : ℕ) : ℕ :=
  let word := key / 16
  routeLabel (word.testBit 5) (word.testBit 4) (RowFlagsRAM.decodeOrbit word)
    (Fin.ofNat 16 (key % 16))

attribute [local instance] Fintype.decidableForallFintype

private theorem tagged_decodes : ∀ (p r : Bool) (q : Orbit),
    (taggedOrbit p r q).testBit 5 = p ∧ (taggedOrbit p r q).testBit 4 = r ∧
      RowFlagsRAM.decodeOrbit (taggedOrbit p r q) = q := by decide

theorem allowedWord_tagged (p r : Bool) (q : Orbit) :
    allowedWord (taggedOrbit p r q) = BlockLookupRAM.bitmap (allowed p r q) := by
  obtain ⟨hp, hr, hq⟩ := tagged_decodes p r q
  simp only [allowedWord, ite_eq_left (taggedOrbit_lt p r q), hp, hr, hq]

theorem routeTable_tagged (p r : Bool) (q : Orbit) (a : Fin 16) :
    routeTable (16 * taggedOrbit p r q + a.val) = routeLabel p r q a := by
  obtain ⟨hp, hr, hq⟩ := tagged_decodes p r q
  have ha : Fin.ofNat 16 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have hd : (16 * taggedOrbit p r q + a.val) / 16 = taggedOrbit p r q := by
    have := a.isLt
    omega
  have hm : (16 * taggedOrbit p r q + a.val) % 16 = a.val := by
    have := a.isLt
    omega
  simp only [routeTable, hd, hm, hp, hr, hq, ha]

theorem label_bits (p r : Bool) (q : Orbit) (a : Fin 16) :
    let word := routeLabel p r q a
    word % 4 = (symbol p r a).val ∧
      word.testBit 2 = ((tailFor p r (symbol p r a) q).getD 0).val.testBit 0 ∧
      word.testBit 3 = ((tailFor p r (symbol p r a) q).getD 0).val.testBit 1 := by
  have h : ∀ (first : Fin 4) (tail : Fin 4),
      (first.val + 4 * tail.val) % 4 = first.val ∧
        (first.val + 4 * tail.val).testBit 2 = tail.val.testBit 0 ∧
        (first.val + 4 * tail.val).testBit 3 = tail.val.testBit 1 := by decide
  exact h _ _

end Rubik.Flat.FourChoice.RouteLabelsRAM
