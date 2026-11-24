module

public import Rubik.CenterReferenceReplay
public import Rubik.PreprocessLookupRAM
public import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Apply the fixed reference replay to one orbit, using a reusable scratch block. -/

@[expose] public section

namespace Rubik.Cube.CenterReplayRAM

open Cslib.WordRAM

/-- The source slot of each color after a word on the six-by-six reference. -/
def sourceSlot (w : List (Move 2)) (k : Fin 24) : Fin 24 :=
  ((List.finRange 24).find? fun r =>
    speffz (m := 2) 1 2 r == (eval permutation w).symm (speffz 1 2 k)).getD 0

theorem sourceSlot_spec (w : List (Move 2)) (k : Fin 24) :
    speffz (m := 2) 1 2 (sourceSlot w k) = (eval permutation w).symm (speffz 1 2 k) := by
  obtain ⟨r, hr⟩ := word_preserves_orbit 1 2 (undo inverse w) k
  rw [eval_undo _ _ inverse_perm] at hr
  unfold sourceSlot
  cases he : ((List.finRange 24).find? fun r =>
      speffz (m := 2) 1 2 r == (eval permutation w).symm (speffz 1 2 k)) with
  | some i =>
    have h := List.find?_some he
    exact beq_iff_eq.mp h
  | none =>
    have ht : ((List.finRange 24).find? fun a =>
        speffz (m := 2) 1 2 a == (eval permutation w).symm (speffz 1 2 k)).isSome :=
      List.find?_isSome.mpr ⟨r, List.mem_finRange r, beq_iff_eq.mpr hr.symm⟩
    rw [he] at ht
    exact Bool.noConfusion ht

theorem replayCenterCell_gather {m : ℕ} (pre : List (Move 1)) (blocks : Fin m → List (Move 1))
    (q : State m) {i j : Fin m} (h : i ≠ j) (k : Fin 24) :
    replayCenterCell pre blocks q i j k =
      faceIndex (orbitColor i.succ j.succ q (sourceSlot (referenceCenterUpdate pre blocks i j) k)) := by
  simp only [replayCenterCell, h, ite_false, ← sourceSlot_spec, mapSpeffz, orbitColor,
    Function.comp_apply]

def copyBank (r : Fin 7) : Fin 10 := Fin.castLE (by decide) r

private theorem copyBank_injective : Function.Injective copyBank := Fin.castLE_injective (by decide)

abbrev copySrc := copyBank ArrayCopy.src
abbrev copyDst := copyBank ArrayCopy.dst
abbrev copyLen := copyBank ArrayCopy.len
abbrev srcScratch := PreprocessLookupRAM.dest
abbrev dstCell := PreprocessLookupRAM.table

def copySetup : Code .standard 10 := ram[
  copySrc ← srcScratch;
  copyDst ← dstCell;
  copyLen ← #24 ]

def copyBack : Code .standard 10 := .seq copySetup (ArrayCopy.program.rename copyBank)

/-- Read the orbit into a scratch block using the reorder indices, then copy it back. -/
def code : Code .standard 10 := .seq PreprocessLookupRAM.code copyBack

set_option maxHeartbeats 800000 in
theorem exec {W cell row scratch : ℕ} (x : Data 10) (w : List (Move 2))
    (hr : PreprocessLookupRAM.Registers ⟨24, row, cell, 24, scratch⟩ x)
    (hc : x.regs PreprocessLookupRAM.cursor = 0) (hl : x.regs PreprocessLookupRAM.live = 1)
    (hrow : row + 24 ≤ scratch) (hcell : cell + 24 ≤ scratch)
    (hfit : Fits W (scratch + 24))
    (hkey : ∀ k : Fin 24, x.mem (row + k.val) = (sourceSlot w k).val) :
    ∃ y, ExecWithin W code x y 465 ∧
      (∀ k : Fin 24, y.mem (cell + k.val) = x.mem (cell + (sourceSlot w k).val)) ∧
      ∀ a, (a < cell ∨ cell + 24 ≤ a) → (a < scratch ∨ scratch + 24 ≤ a) →
        y.mem a = x.mem a := by
  let l : PreprocessLookupRAM.Layout := ⟨24, row, cell, 24, scratch⟩
  have hvalid (k : ℕ) (hk : k < l.count) : x.mem (l.keys + k) < l.tableSize := by
    change x.mem (row + k) < 24
    exact (hkey ⟨k, hk⟩).symm ▸ (sourceSlot w ⟨k, hk⟩).isLt
  obtain ⟨u, hu, hur, _, huOut, huFrame⟩ :=
    PreprocessLookupRAM.exec_with_registers l x hr hc hl hrow hcell hfit hvalid
  let v := u.set (copyBank ArrayCopy.src) scratch
    |>.set (copyBank ArrayCopy.dst) cell |>.set (copyBank ArrayCopy.len) 24
  have h24 : Fits W 24 := hfit.of_le (by omega)
  have hv : ExecWithin W copySetup u v 3 := by
    unfold copySetup
    have hd : u.regs PreprocessLookupRAM.dest = scratch := hur.dest
    have ht : u.regs PreprocessLookupRAM.table = cell := hur.table
    have ht' : (u.set (copyBank ArrayCopy.src) scratch).regs PreprocessLookupRAM.table = cell := by
      simpa +decide [copyBank] using ht
    ram_eval [v, hd, ht', h24]
  have hsrc : (v.comap copyBank).regs ArrayCopy.src = scratch := rfl
  have hdst : (v.comap copyBank).regs ArrayCopy.dst = cell := rfl
  have hlen : (v.comap copyBank).regs ArrayCopy.len = 24 := rfl
  have hm : (v.comap copyBank).mem = u.mem := rfl
  obtain ⟨y, hy, ⟨him, _, _, _⟩, _⟩ := ExecWithin.rename_post copyBank_injective
    (ArrayCopy.exec_of_separated_or_eq (v.comap copyBank) (hfit.of_le (by omega))
      (by rw [hsrc, hlen]; exact hfit)
      (by rw [hdst, hlen]; exact hfit.of_le (by omega))
      (by rw [hsrc, hdst, hlen]; exact Or.inr (Or.inl hcell)))
  change y.mem = _ at him
  rw [hsrc, hdst, hlen, hm] at him
  have he : ExecWithin W copyBack u y 175 := by
    have hh : ExecWithin W (ArrayCopy.program.rename copyBank) v y 172 := by
      simpa only [hlen] using hy
    exact hv.seq hh
  refine ⟨y, hu.seq he, ?_, ?_⟩
  · intro k
    rw [him, ArrayCopy.copyPrefix_read k.isLt, huOut k.val k.isLt]
    change x.mem (cell + x.mem (row + k.val)) = _
    rw [hkey]
  · intro a ha hs
    rw [him, ArrayCopy.copyPrefix_outside (by omega)]
    exact huFrame a hs

end Rubik.Cube.CenterReplayRAM
