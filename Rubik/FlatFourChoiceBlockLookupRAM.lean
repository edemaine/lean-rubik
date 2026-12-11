module

public import Rubik.FlatFourChoiceBlockTable
public import Rubik.FlatTernaryPackRAM
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Pack the requests for one column block and read the corresponding mask
from the fixed table. The table's domains and entries are independent of n. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.BlockLookupRAM

open Cslib.WordRAM BlockTable Finset

def optionDigit (s : Finset (Fin 16)) (i : ℕ) : ℕ :=
  if h : i < 16 then (decide (⟨i, h⟩ ∈ s)).toNat else 0

def bitmap (s : Finset (Fin 16)) : ℕ := Rubik.Flat.Ternary.PackRAM.pack (optionDigit s) 2 16

private theorem optionDigit_lt (s : Finset (Fin 16)) (i : ℕ) : optionDigit s i < 2 := by
  unfold optionDigit
  split
  · rename_i h
    cases decide (⟨i, h⟩ ∈ s) <;> decide
  · decide

theorem bitmap_lt (s : Finset (Fin 16)) : bitmap s < 65536 :=
  Rubik.Flat.Ternary.PackRAM.pack_lt (fun i _ => optionDigit_lt s i)

theorem bitmap_injective : Function.Injective bitmap := by
  intro s r h
  ext a
  have hs : (bitmap s / 2 ^ a.val) % 2 = (decide (a ∈ s)).toNat := by
    rw [bitmap, Rubik.Flat.Ternary.PackRAM.digit_at a.isLt (by decide)]
    · simp [optionDigit, a.isLt]
    · exact fun j _ => optionDigit_lt _ j
  have hr : (bitmap r / 2 ^ a.val) % 2 = (decide (a ∈ r)).toNat := by
    rw [bitmap, Rubik.Flat.Ternary.PackRAM.digit_at a.isLt (by decide)]
    · simp [optionDigit, a.isLt]
    · exact fun j _ => optionDigit_lt _ j
  rw [h, hr] at hs
  by_cases hs' : a ∈ s <;> by_cases hr' : a ∈ r <;> simp [hs', hr'] at hs ⊢

def requestDigit (r : Request) (i : ℕ) : ℕ :=
  if h : i < blockSize then bitmap (r ⟨i, h⟩) else 0

def requestKey (r : Request) : ℕ := Rubik.Flat.Ternary.PackRAM.pack (requestDigit r) 65536 blockSize

def maskDigit (a : Mask) (i : ℕ) : ℕ :=
  if h : i < blockSize then (a ⟨i, h⟩).val else 0

def maskWord (a : Mask) : ℕ := Rubik.Flat.Ternary.PackRAM.pack (maskDigit a) 16 blockSize

theorem requestDigit_lt (r : Request) (i : ℕ) : requestDigit r i < 65536 := by
  unfold requestDigit
  split
  · exact bitmap_lt _
  · decide

theorem maskDigit_lt (a : Mask) (i : ℕ) : maskDigit a i < 16 := by
  unfold maskDigit
  split
  · exact Fin.isLt _
  · decide

theorem requestKey_lt (r : Request) : requestKey r < 65536 ^ blockSize :=
  Rubik.Flat.Ternary.PackRAM.pack_lt (fun i _ => requestDigit_lt r i)

theorem maskWord_lt (a : Mask) : maskWord a < 16 ^ blockSize :=
  Rubik.Flat.Ternary.PackRAM.pack_lt (fun i _ => maskDigit_lt a i)

private theorem requestKey_digit (r : Request) (i : Fin blockSize) :
    (requestKey r / 65536 ^ i.val) % 65536 = bitmap (r i) := by
  change (Rubik.Flat.Ternary.PackRAM.pack (requestDigit r) 65536 blockSize / 65536 ^ i.val) % 65536 = _
  rw [Rubik.Flat.Ternary.PackRAM.digit_at i.isLt (by decide) (fun j _ => requestDigit_lt r j)]
  exact dite_eq_left i.isLt

theorem requestKey_injective : Function.Injective requestKey := by
  intro r s h
  funext i
  apply bitmap_injective
  rw [← requestKey_digit r i, ← requestKey_digit s i, h]

theorem maskWord_digit (a : Mask) (i : Fin blockSize) :
    (maskWord a / 16 ^ i.val) % 16 = (a i).val := by
  rw [maskWord, Rubik.Flat.Ternary.PackRAM.digit_at i.isLt (by decide) (fun j _ => maskDigit_lt a j)]
  simp [maskDigit, i.isLt]

/-- Each entry stores the chosen mask, packed in base 16. -/
noncomputable def tableEntry (key : ℕ) : ℕ :=
  maskWord (lookup (Function.invFun requestKey key))

theorem tableEntry_key (r : Request) : tableEntry (requestKey r) = maskWord (lookup r) := by
  unfold tableEntry
  rw [Function.leftInverse_invFun requestKey_injective r]

def bank (i : Fin 11) : Fin 12 := Fin.castLE (by decide) i
abbrev tableBase : Fin 12 := 11
abbrev key : Fin 12 := bank Rubik.Flat.Ternary.PackRAM.output
abbrev address : Fin 12 := bank Rubik.Flat.Ternary.PackRAM.addr

def loadAnswer : Code .standard 12 := ram[address ← tableBase + key; key ← *address]

def code : Code .standard 12 := .seq (Rubik.Flat.Ternary.PackRAM.code.rename bank) loadAnswer

theorem exec {W src gap tbl : ℕ} (r : Request) (x : Data 12)
    (hr : Rubik.Flat.Ternary.PackRAM.Registers (x.comap bank) blockSize src gap 65536)
    (hi : (x.comap bank).regs Rubik.Flat.Ternary.PackRAM.index = 0) (hp : (x.comap bank).regs Rubik.Flat.Ternary.PackRAM.power = 1)
    (ho : x.regs key = 0) (ht : x.regs tableBase = tbl)
    (haddr : Fits W (src + blockSize * gap)) (hsize : Fits W blockSize)
    (htbl : Fits W (tbl + 65536 ^ blockSize))
    (hinput : ∀ i : Fin blockSize, x.mem (src + i.val * gap) = bitmap (r i))
    (hcontents : ∀ k < 65536 ^ blockSize, x.mem (tbl + k) = tableEntry k) :
    ∃ y, ExecWithin W code x y (9 * blockSize + 4) ∧
      y.regs key = maskWord (lookup r) ∧ y.mem = x.mem := by
  have hpack : Rubik.Flat.Ternary.PackRAM.pack (fun j => x.mem (src + j * gap)) 65536 blockSize = requestKey r := by
    have hprefix (n : ℕ) (hn : n ≤ blockSize) :
        Rubik.Flat.Ternary.PackRAM.pack (fun j => x.mem (src + j * gap)) 65536 n =
          Rubik.Flat.Ternary.PackRAM.pack (requestDigit r) 65536 n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have h : n < blockSize := hn
        rw [Rubik.Flat.Ternary.PackRAM.pack, Rubik.Flat.Ternary.PackRAM.pack, ih (by omega)]
        have hx : x.mem (src + n * gap) = bitmap (r ⟨n, h⟩) := hinput ⟨n, h⟩
        rw [hx, requestDigit, dite_eq_left h]
    exact hprefix _ le_rfl
  have hdata (i : ℕ) (h : i < blockSize) : (x.comap bank).mem (src + i * gap) < 65536 := by
    change x.mem (src + i * gap) < _
    rw [hinput ⟨i, h⟩]
    exact bitmap_lt _
  obtain ⟨a, ha, ⟨hak, _, ham, _⟩, hframe⟩ :=
    ExecWithin.rename_post (Fin.castLE_injective (by decide))
      (Rubik.Flat.Ternary.PackRAM.exec (x.comap bank) hr hi hp ho (by decide) haddr hsize
        (htbl.of_le (Nat.le_add_left _ _)) hdata)
  change a.regs key = Rubik.Flat.Ternary.PackRAM.pack (fun j => x.mem (src + j * gap)) 65536 blockSize at hak
  rw [hpack] at hak
  have halt : a.regs tableBase = tbl := by
    rw [hframe tableBase (fun i he => by have := congrArg Fin.val he; change i.val = 11 at this; omega), ht]
  let loc := tbl + requestKey r
  let answer := maskWord (lookup r)
  have hloc : Fits W loc := htbl.of_le (Nat.add_le_add_left (requestKey_lt r).le _)
  have hread : a.mem loc = answer := by
    change a.mem (tbl + requestKey r) = _
    change a.mem = x.mem at ham
    rw [ham, hcontents _ (requestKey_lt r), tableEntry_key]
  let y := (a.set address loc).set key answer
  have hload : ExecWithin W loadAnswer a y 2 := by
    unfold loadAnswer
    ram_eval [y, loc, halt, hak, hloc, hread]
  exact ⟨y, (ha.seq hload).mono (by omega), by simp [y, answer], ham⟩

end Rubik.Flat.FourChoice.BlockLookupRAM
