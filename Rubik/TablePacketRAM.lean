module

public import Rubik.ReferenceMovesRAM
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Read a packet offset and length, then emit the instantiated reference word. -/

@[expose] public section

namespace Rubik.Cube.TablePacketRAM

open Cslib.WordRAM

def bank (r : Fin 13) : Fin 16 := Fin.castLE (by decide) r
abbrev key : Fin 16 := 13
abbrev table : Fin 16 := 14
abbrev address : Fin 16 := 15
abbrev dest : Fin 16 := bank ReferenceMovesRAM.dest
abbrev wordLimit : Fin 16 := bank ReferenceMovesRAM.limit
abbrev wordSource : Fin 16 := bank ReferenceMovesRAM.source
abbrev wordCursor : Fin 16 := bank ReferenceMovesRAM.cursor
abbrev zero : Fin 16 := bank ReferenceMovesRAM.zero
abbrev one : Fin 16 := bank ReferenceMovesRAM.one

def setup : Code .standard 16 := ram[
  address ← *key;
  address ← table + address;
  wordLimit ← *address;
  wordSource ← address + one;
  wordCursor ← zero ]

def code : Code .standard 16 := .seq setup (ReferenceMovesRAM.code.rename bank)

structure Registers {m : ℕ} (x : Data 16) (slot base : ℕ) (d e : Fin (m + 1)) : Prop where
  keyWord : x.regs key = slot
  tableBase : x.regs table = base
  firstDepth : (x.comap bank).regs ReferenceMovesRAM.first = d.val
  secondDepth : (x.comap bank).regs ReferenceMovesRAM.second = e.val
  constZero : (x.comap bank).regs ReferenceMovesRAM.zero = 0
  constOne : (x.comap bank).regs ReferenceMovesRAM.one = 1
  constStride : (x.comap bank).regs ReferenceMovesRAM.stride = 18

theorem exec {m w slot base offset out : ℕ} (d e : Fin (m + 1)) (word : List (Move 2)) (x : Data 16)
    (hr : Registers x slot base d e) (hOut : x.regs dest = out)
    (hkey : x.mem slot = offset) (hlen : x.mem (base + offset) = word.length)
    (hwords : Block.HoldsList (base + offset + 1) (word.map ColumnTurnsRAM.encodeMove) x.mem)
    (hbelow : base + offset + 1 + word.length ≤ out)
    (hspace : Fits w (out + word.length)) (hmove : Fits w (18 * (m + 1))) :
    let moves := (word.map (mapMove (instantiateDepth d e))).map ColumnTurnsRAM.encodeMove
    ∃ y, ExecWithin w code x y (16 * word.length + 7) ∧
      Block.HoldsList out moves y.mem ∧ y.regs dest = out + word.length ∧
      ∀ a, a < out ∨ out + word.length ≤ a → y.mem a = x.mem a := by
  let addr := base + offset
  let l := bank ReferenceMovesRAM.limit
  let s := bank ReferenceMovesRAM.source
  let c := bank ReferenceMovesRAM.cursor
  let a := (x.set address offset).set address addr |>.set l word.length |>.set s (addr + 1) |>.set c 0
  have hf : Fits w addr := hspace.of_le (by dsimp [addr]; omega)
  have hf' : Fits w (addr + 1) := hspace.of_le (by dsimp [addr]; omega)
  have h₁ : x.regs (bank ReferenceMovesRAM.one) = 1 := hr.constOne
  have h₀ : x.regs (bank ReferenceMovesRAM.zero) = 0 := hr.constZero
  have ha : ExecWithin w setup x a 5 := by
    unfold setup
    ram_eval [a, l, s, c, addr, hr.keyWord, hr.tableBase, hkey, hlen, h₁, h₀, hf, hf']
  let z := a.comap bank
  have hreg (i : Fin 13) (hl : i ≠ ReferenceMovesRAM.limit) (hs : i ≠ ReferenceMovesRAM.source)
      (hc : i ≠ ReferenceMovesRAM.cursor) : z.regs i = (x.comap bank).regs i := by
    have hbank := Fin.castLE_injective (by decide : 13 ≤ 16)
    have hne : bank i ≠ address := by
      intro he
      have hh := congrArg Fin.val he
      change i.val = 15 at hh
      have := i.isLt
      omega
    have hnl : bank i ≠ l := fun h => hl (hbank h)
    have hns : bank i ≠ s := fun h => hs (hbank h)
    have hnc : bank i ≠ c := fun h => hc (hbank h)
    simp only [z, a, Data.comap_regs, Data.set_regs, Function.update_of_ne hnl, Function.update_of_ne hns,
      Function.update_of_ne hnc, Function.update_of_ne hne]
  have hz : ReferenceMovesRAM.Registers z (addr + 1) word.length d e := by
    exact ⟨by simp +decide [z, a, c, s, Data.comap], by simp +decide [z, a, c, l, s, Data.comap],
      (hreg _ (by decide) (by decide) (by decide)).trans hr.firstDepth,
      (hreg _ (by decide) (by decide) (by decide)).trans hr.secondDepth,
      (hreg _ (by decide) (by decide) (by decide)).trans hr.constZero,
      (hreg _ (by decide) (by decide) (by decide)).trans hr.constOne,
      (hreg _ (by decide) (by decide) (by decide)).trans hr.constStride⟩
  have hzc : z.regs ReferenceMovesRAM.cursor = 0 := by simp [z, a, c, Data.comap]
  have hzd : z.regs ReferenceMovesRAM.dest = out := (hreg _ (by decide) (by decide) (by decide)).trans hOut
  obtain ⟨y, hy, ⟨hw, hyd, hyf⟩, _⟩ := ExecWithin.rename_post (Fin.castLE_injective (by decide : 13 ≤ 16))
    (ReferenceMovesRAM.exec d e word z hz hzc hzd hwords hbelow hspace hmove)
  exact ⟨y, (ha.seq hy).mono (by omega), hw, hyd, hyf⟩

end Rubik.Cube.TablePacketRAM
