module

public import Rubik.RowTurnsRAM
public import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Dispatch the three kinds of turns in a rectangle template. -/

@[expose] public section

namespace Rubik.Cube.RunTurnsRAM

open Cslib.WordRAM

structure Layout where
  height : ℕ
  firstRow : ℕ
  mask : ℕ
  cols : ℕ
  input : ℕ
  count : ℕ

abbrev height : Fin 18 := 0
abbrev firstRow : Fin 18 := 1
abbrev mask : Fin 18 := 2
abbrev cols : Fin 18 := 3
abbrev input : Fin 18 := 4
abbrev count : Fin 18 := 5
abbrev dest : Fin 18 := 6

def rowBank (r : Fin 11) : Fin 18 := Fin.natAdd 7 r
def colBank (r : Fin 10) : Fin 18 := Fin.castLE (by decide) (Fin.natAdd 7 r)

private theorem rowBank_injective : Function.Injective rowBank := by
  intro a b he
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

private theorem colBank_injective : Function.Injective colBank := by
  intro a b he
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

abbrev rcursor := rowBank RowTurnsRAM.row
abbrev rlimit := rowBank RowTurnsRAM.limit
abbrev rbase := rowBank RowTurnsRAM.base
abbrev rmask := rowBank RowTurnsRAM.mask
abbrev routput := rowBank RowTurnsRAM.output
abbrev rwritten := rowBank RowTurnsRAM.written
abbrev rtag := rowBank RowTurnsRAM.tag
abbrev rstride := rowBank RowTurnsRAM.stride
abbrev rone := rowBank RowTurnsRAM.one
abbrev ccursor := colBank ColumnTurnsRAM.cursor
abbrev clength := colBank ColumnTurnsRAM.length
abbrev cinput := colBank ColumnTurnsRAM.input
abbrev coutput := colBank ColumnTurnsRAM.output
abbrev cdivisor := colBank ColumnTurnsRAM.divisor
abbrev ctag := colBank ColumnTurnsRAM.tagReg
abbrev cstride := colBank ColumnTurnsRAM.stride
abbrev cone := colBank ColumnTurnsRAM.one

def initRow (k : ℕ) : Code .standard 18 :=
  .seq ram[rcursor ← #0; rlimit ← height; rbase ← firstRow; rmask ← mask;
    routput ← dest; rwritten ← #0; rstride ← #18; rone ← #1] (.op (.const rtag k))

def initCol (k : ℕ) : Code .standard 18 :=
  .seq ram[ccursor ← #0; clength ← count; cinput ← input; coutput ← dest;
    cdivisor ← cols; cstride ← #18; cone ← #1] (.op (.const ctag k))

def emitOuter (k : ℕ) : Code .standard 18 :=
  .seq (.op (.const rtag k)) ram[rone ← #1; *dest ← rtag; dest ← dest + rone]

def emitRow (k : ℕ) : Code .standard 18 :=
  .seq (initRow k) (.seq (RowTurnsRAM.code.rename rowBank) ram[dest ← dest + rwritten])

def emitCol (k : ℕ) : Code .standard 18 :=
  .seq (initCol k) (.seq (ColumnTurnsRAM.code.rename colBank) ram[dest ← dest + count])

def turnCode (d : Fin 3) (k : ℕ) : Code .standard 18 :=
  if d = 0 then emitOuter k else if d = 1 then emitRow k else emitCol k

def templateCode : List (Move 2) → Code .standard 18
  | [] => .op (.copy dest dest)
  | (a, (d, side), θ) :: xs =>
    .seq (turnCode d (ColumnTurnsRAM.turnTag a side θ)) (templateCode xs)

def turnWords (l : Layout) (keys : List ℕ) (d : Fin 3) (k : ℕ) : List ℕ :=
  if d = 0 then [k] else if d = 1 then RowTurnsRAM.turns l.firstRow k l.mask l.height
  else keys.map (ColumnTurnsRAM.encodeColumn l.cols k)

def templateWords (l : Layout) (keys : List ℕ) (w : List (Move 2)) : List ℕ :=
  w.flatMap fun (a, (d, side), θ) => turnWords l keys d (ColumnTurnsRAM.turnTag a side θ)

def Registers (l : Layout) (x : Data 18) : Prop :=
  x.regs height = l.height ∧ x.regs firstRow = l.firstRow ∧ x.regs mask = l.mask ∧
  x.regs cols = l.cols ∧ x.regs input = l.input ∧ x.regs count = l.count

def Result (l : Layout) (x y : Data 18) (out : ℕ) (values : List ℕ) : Prop :=
  Registers l y ∧ y.regs dest = out + values.length ∧ Block.HoldsList out values y.mem ∧
    ∀ a, a < out ∨ out + values.length ≤ a → y.mem a = x.mem a

theorem turnWords_length_le (l : Layout) (keys : List ℕ) (hl : keys.length = l.count)
    (d : Fin 3) (k : ℕ) :
    (turnWords l keys d k).length ≤ l.height + l.count + 1 := by
  fin_cases d <;> simp [turnWords, hl]
  · exact (RowTurnsRAM.turns_length_le ..).trans (by omega)
  · omega

private theorem registers_of_eq {l : Layout} {x y : Data 18} (hx : Registers l x)
    (h : ∀ j : Fin 18, j.val < 6 → y.regs j = x.regs j) : Registers l y := by
  exact ⟨(h height (by decide)).trans hx.1, (h firstRow (by decide)).trans hx.2.1,
    (h mask (by decide)).trans hx.2.2.1, (h cols (by decide)).trans hx.2.2.2.1,
    (h input (by decide)).trans hx.2.2.2.2.1, (h count (by decide)).trans hx.2.2.2.2.2⟩


private theorem outer_exec {W out k : ℕ} (l : Layout) (x : Data 18)
    (hr : Registers l x) (hd : x.regs dest = out) (ha : Fits W (out + 1))
    (hk : Fits W k) :
    ∃ y, ExecWithin W (emitOuter k) x y 4 ∧ Result l x y out [k] := by
  let y := (x.set rtag k).set rone 1 |>.write out k |>.set dest (out + 1)
  have h1 : Fits W 1 := ha.of_le (by omega)
  have he : ExecWithin W (emitOuter k) x y 4 := by
    unfold emitOuter
    ram_eval [y, hd, ha, hk, h1]
  refine ⟨y, he, registers_of_eq hr ?_, by simp +decide [y], ?_, ?_⟩
  · intro j hj
    fin_cases j <;> simp +decide [y] at hj ⊢
  · exact (Block.holdsList_nil out x.mem).append_one k
  · intro a ha'
    change Function.update x.mem out k a = x.mem a
    simp only [List.length_singleton] at ha'
    exact Function.update_of_ne (show a ≠ out by omega) k x.mem

private theorem row_exec {W out k : ℕ} (l : Layout) (x : Data 18)
    (hr : Registers l x) (hd : x.regs dest = out)
    (ha : Fits W (out + l.height)) (hm : Fits W (18 * (l.firstRow + l.height + 1)))
    (hmask : Fits W l.mask) (hk : k < 18) :
    ∃ y, ExecWithin W (emitRow k) x y (13 * l.height + 12) ∧
      Result l x y out (RowTurnsRAM.turns l.firstRow k l.mask l.height) := by
  obtain ⟨hh, hb, hmaskReg, hcols, hinput, hcount⟩ := hr
  let u := (x.set rcursor 0).set rlimit l.height |>.set rbase l.firstRow |>.set rmask l.mask
    |>.set routput out |>.set rwritten 0 |>.set rstride 18 |>.set rone 1 |>.set rtag k
  have h18 : Fits W 18 := hm.of_le (by omega)
  have h1 : Fits W 1 := h18.of_le (by decide)
  have h0 : Fits W 0 := h18.of_le (by decide)
  have hkFit : Fits W k := h18.of_le hk.le
  have hu : ExecWithin W (initRow k) x u 9 := by
    unfold initRow
    ram_eval [u, hh, hb, hmaskReg, hd, h18, h1, h0, hkFit]
  have hRegs : RowTurnsRAM.Registers (u.comap rowBank) l.height l.firstRow l.mask out k :=
    ⟨by simp +decide [u, Data.comap, rowBank], by simp +decide [u, Data.comap, rowBank],
      by simp +decide [u, Data.comap, rowBank], by simp +decide [u, Data.comap, rowBank],
      by simp +decide [u, Data.comap, rowBank], by simp +decide [u, Data.comap, rowBank],
      by simp +decide [u, Data.comap, rowBank]⟩
  obtain ⟨v, hv, ⟨hvcount, hvstored, hvframe⟩, hvregs⟩ :=
    ExecWithin.rename_post rowBank_injective (RowTurnsRAM.exec (u.comap rowBank) hRegs
      (by simp +decide [u, Data.comap, rowBank]) (by simp +decide [u, Data.comap, rowBank]) ha hm hmask hk)
  let values := RowTurnsRAM.turns l.firstRow k l.mask l.height
  change v.regs rwritten = values.length at hvcount
  have hlen := RowTurnsRAM.turns_length_le l.firstRow k l.mask l.height
  have hnext : Fits W (out + values.length) := ha.of_le (Nat.add_le_add_left hlen _)
  have hvkeep (j : Fin 18) (hj : j.val < 7) : v.regs j = x.regs j := by
    rw [hvregs j (fun i he => by
      have ht := congrArg Fin.val he
      change 7 + i.val = j.val at ht
      omega)]
    fin_cases j <;> simp +decide [u] at hj ⊢
  have hvd : v.regs dest = out := (hvkeep dest (by decide)).trans hd
  let y := v.set dest (out + values.length)
  have hy : ExecWithin W ram[dest ← dest + rwritten] v y 1 := by
    unfold y
    ram_eval [hvd, hvcount, hnext, values]
  refine ⟨y, (hu.seq (hv.seq hy)).mono (by omega), ?_, by simp [y, values], hvstored, hvframe⟩
  apply registers_of_eq (x := x) ⟨hh, hb, hmaskReg, hcols, hinput, hcount⟩
  intro j hj
  have hne : j ≠ dest := fun he => by subst j; exact (by decide : ¬(dest.val < 6)) hj
  simpa [y, Data.set, hne] using hvkeep j (by omega)

private theorem col_exec {W out k : ℕ} (l : Layout) (x : Data 18) (keys : List ℕ)
    (hr : Registers l x) (hd : x.regs dest = out)
    (hl : keys.length = l.count) (hkeys : Block.HoldsList l.input keys x.mem)
    (hcols : 0 < l.cols) (hdis : l.input + l.count ≤ out)
    (ha : Fits W (out + l.count)) (hm : Fits W (18 * (l.cols + 1))) (hk : k < 18) :
    ∃ y, ExecWithin W (emitCol k) x y (11 * l.count + 11) ∧
      Result l x y out (keys.map (ColumnTurnsRAM.encodeColumn l.cols k)) := by
  obtain ⟨hh, hb, hmaskReg, hc, hinput, hcount⟩ := hr
  let u := (x.set ccursor 0).set clength l.count |>.set cinput l.input |>.set coutput out
    |>.set cdivisor l.cols |>.set cstride 18 |>.set cone 1 |>.set ctag k
  have h18 : Fits W 18 := hm.of_le (by omega)
  have h1 : Fits W 1 := h18.of_le (by decide)
  have h0 : Fits W 0 := h18.of_le (by decide)
  have hkFit : Fits W k := h18.of_le hk.le
  have hu : ExecWithin W (initCol k) x u 8 := by
    unfold initCol
    ram_eval [u, hc, hinput, hcount, hd, h18, h1, h0, hkFit]
  obtain ⟨v, hv, ⟨hvstored, hvframe⟩, hvregs⟩ :=
    ExecWithin.rename_post colBank_injective (ColumnTurnsRAM.exec (u.comap colBank)
      (by simp +decide [u, Data.comap, colBank]) (by simp +decide [u, Data.comap, colBank])
      (by simp +decide [u, Data.comap, colBank]) (by simp +decide [u, Data.comap, colBank])
      (by simp +decide [u, Data.comap, colBank]) (by simp +decide [u, Data.comap, colBank])
      (by simp +decide [u, Data.comap, colBank]) (by simp +decide [u, Data.comap, colBank])
      hcols hk hdis ha hm)
  have hvkeep (j : Fin 18) (hj : j.val < 7) : v.regs j = x.regs j := by
    rw [hvregs j (fun i he => by
      have ht := congrArg Fin.val he
      change 7 + i.val = j.val at ht
      omega)]
    fin_cases j <;> simp +decide [u] at hj ⊢
  have hvd : v.regs dest = out := (hvkeep dest (by decide)).trans hd
  have hvc : v.regs count = l.count := (hvkeep count (by decide)).trans hcount
  let y := v.set dest (out + l.count)
  have hy : ExecWithin W ram[dest ← dest + count] v y 1 := by
    unfold y
    ram_eval [hvd, hvc, ha]
  refine ⟨y, (hu.seq (hv.seq hy)).mono (by omega), ?_, by simp [y, hl], ?_, ?_⟩
  · apply registers_of_eq (x := x) ⟨hh, hb, hmaskReg, hc, hinput, hcount⟩
    intro j hj
    have hne : j ≠ dest := fun he => by subst j; exact (by decide : ¬(dest.val < 6)) hj
    simpa [y, Data.set, hne] using hvkeep j (by omega)
  · intro i
    have hi := i.isLt
    simp only [List.length_map] at hi
    have he := hvstored i.val (hi.trans_le hl.le)
    change v.mem (out + i.val) = ColumnTurnsRAM.encodeColumn l.cols k (x.mem (l.input + i.val)) at he
    change v.mem (out + i.val) = (keys.map (ColumnTurnsRAM.encodeColumn l.cols k))[i.val]
    rw [List.getElem_map, he, hkeys.get i.val hi]
  · intro a ha'
    apply hvframe
    simpa only [List.length_map, hl] using ha'

def turnCost (l : Layout) : ℕ := 13 * l.height + 11 * l.count + 12

def rooms (l : Layout) : ℕ := l.height + l.count + 1

structure FitsLayout (W : ℕ) (l : Layout) : Prop where
  columns : 0 < l.cols
  rowMoves : Fits W (18 * (l.firstRow + l.height + 1))
  colMoves : Fits W (18 * (l.cols + 1))
  mask : Fits W l.mask

theorem turn_exec {W out k : ℕ} (l : Layout) (x : Data 18) (keys : List ℕ)
    (hr : Registers l x) (hd : x.regs dest = out)
    (hl : keys.length = l.count) (hkeys : Block.HoldsList l.input keys x.mem)
    (hdis : l.input + l.count ≤ out)
    (ha : Fits W (out + rooms l)) (hm : FitsLayout W l) (hk : k < 18) (d : Fin 3) :
    ∃ y, ExecWithin W (turnCode d k) x y (turnCost l) ∧
      Result l x y out (turnWords l keys d k) := by
  have hkFit : Fits W k := hm.colMoves.of_le (by omega : k ≤ 18 * (l.cols + 1))
  fin_cases d
  · obtain ⟨y, he, hp⟩ := outer_exec l x hr hd (ha.of_le (by unfold rooms; omega)) hkFit
    refine ⟨y, ?_, ?_⟩
    · simpa [turnCode] using he.mono (by unfold turnCost; omega : 4 ≤ turnCost l)
    · simpa [turnWords] using hp
  · obtain ⟨y, he, hp⟩ := row_exec l x hr hd (ha.of_le (by unfold rooms; omega)) hm.rowMoves hm.mask hk
    refine ⟨y, ?_, ?_⟩
    · simpa [turnCode] using he.mono (by unfold turnCost; omega : 13 * l.height + 12 ≤ turnCost l)
    · simpa [turnWords] using hp
  · obtain ⟨y, he, hp⟩ := col_exec l x keys hr hd hl hkeys hm.columns hdis
      (ha.of_le (by unfold rooms; omega)) hm.colMoves hk
    refine ⟨y, ?_, ?_⟩
    · simpa [turnCode] using he.mono (by unfold turnCost; omega : 11 * l.count + 11 ≤ turnCost l)
    · simpa [turnWords] using hp


theorem templateWords_length_le (l : Layout) (keys : List ℕ) (w : List (Move 2))
    (hkeys : keys.length = l.count) : (templateWords l keys w).length ≤ w.length * rooms l := by
  induction w with
  | nil => simp [templateWords]
  | cons x xs ih =>
    rcases x with ⟨a, ⟨d, side⟩, θ⟩
    have hs := turnWords_length_le l keys hkeys d (ColumnTurnsRAM.turnTag a side θ)
    change (turnWords l keys d (ColumnTurnsRAM.turnTag a side θ) ++ templateWords l keys xs).length ≤ _
    simp only [List.length_append, List.length_cons, Nat.succ_mul]
    change (turnWords l keys d (ColumnTurnsRAM.turnTag a side θ)).length ≤ rooms l at hs
    omega

/-- Execute a fixed physical template on a run of columns with one shared
row mask, appending the encoded word to the output interval. -/
theorem template_exec {W out : ℕ} (l : Layout) (x : Data 18) (keys : List ℕ) (w : List (Move 2))
    (hr : Registers l x) (hd : x.regs dest = out)
    (hl : keys.length = l.count) (hkeys : Block.HoldsList l.input keys x.mem)
    (hdis : l.input + l.count ≤ out)
    (ha : Fits W (out + w.length * rooms l)) (hm : FitsLayout W l) :
    ∃ y, ExecWithin W (templateCode w) x y (w.length * turnCost l + 1) ∧
      Result l x y out (templateWords l keys w) := by
  induction w generalizing out x with
  | nil =>
    let y := x.set dest (x.regs dest)
    have hy : y = x := by simp [y, Data.set]
    have he : ExecWithin W (templateCode []) x y 1 := ExecWithin.copy
    rw [hy] at he
    exact ⟨x, by simpa using he, hr, by simp [templateWords, hd], Block.holdsList_nil _ _, fun _ _ => rfl⟩
  | cons a w ih =>
    rcases a with ⟨ax, ⟨d, side⟩, θ⟩
    let tag := ColumnTurnsRAM.turnTag ax side θ
    let vs := turnWords l keys d tag
    let ws := templateWords l keys w
    have hroom := turnWords_length_le l keys hl d tag
    change vs.length ≤ rooms l at hroom
    have ha' : Fits W (out + rooms l) := ha.of_le (by simp only [List.length_cons, Nat.succ_mul]; omega)
    obtain ⟨u, hu, hur, hdest, hvs, hframe⟩ :=
      turn_exec l x keys hr hd hl hkeys hdis ha' hm (ColumnTurnsRAM.turnTag_lt ax side θ) d
    change u.regs dest = out + vs.length at hdest
    have hkeep : Block.HoldsList l.input keys u.mem := hkeys.frame (fun addr _ hlt =>
      hframe _ (Or.inl (by rw [hl] at hlt; omega)))
    have hfit : Fits W (out + vs.length + w.length * rooms l) := ha.of_le (by
      simp only [List.length_cons, Nat.succ_mul]
      omega)
    obtain ⟨y, hy, hyr, hypos, hyws, hyframe⟩ :=
      ih u hur hdest hkeep (by omega) hfit
    have hvs' : Block.HoldsList out vs y.mem := hvs.frame (fun addr _ hb =>
      hyframe _ (Or.inl hb))
    have hout : y.regs dest = out + (vs ++ ws).length := by simpa [ws, Nat.add_assoc] using hypos
    change ∀ addr, addr < out ∨ out + vs.length ≤ addr → u.mem addr = x.mem addr at hframe
    change ∀ addr, addr < out + vs.length ∨ out + vs.length + ws.length ≤ addr →
      y.mem addr = u.mem addr at hyframe
    have hframe' (addr : ℕ) (h : addr < out ∨ out + (vs ++ ws).length ≤ addr) : y.mem addr = x.mem addr := by
      simp only [List.length_append, ← Nat.add_assoc] at h
      calc
        _ = u.mem addr := hyframe _ (by rcases h with hh | hh; exact Or.inl (by omega); exact Or.inr hh)
        _ = _ := hframe _ (by rcases h with hh | hh; exact Or.inl hh; exact Or.inr (by omega))
    refine ⟨y, ?_, hyr, hout, hvs'.append hyws, hframe'⟩
    have he : ExecWithin W
        (.seq (turnCode d tag) (templateCode w)) x y ((w.length + 1) * turnCost l + 1) :=
      (hu.seq hy).mono (by rw [Nat.add_mul, Nat.one_mul]; omega)
    exact he

end Rubik.Cube.RunTurnsRAM
