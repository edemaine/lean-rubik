module

import all Rubik.FlatTernaryGroupedMoves
public import Rubik.FlatFourChoiceOddAdjustRAM
import all Rubik.FlatOdd
import all Rubik.FlatFourChoiceGroupedMoves
import all Rubik.FlatFourChoiceMovePlan
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Ordered scans for the odd central-cross correction and the compensating
interior shift. -/

@[expose] public section

namespace Rubik.Flat.Odd.FourChoiceRAM.PrefixRAM

open Rubik.Flat.Ternary.GroupedRAM (run_column_list_perm finRange_values)

open Finset FourChoice Cslib.WordRAM
open FourChoice.GroupedRAM (rowTag colTag)

def encodeMove {m : ℕ} : Move m → ℕ
  | .row none => rowTag
  | .col none => colTag false
  | .row (some (i, s)) => GroupedRAM.encodeMove (Flat.Move.row (J := Fin m) i s)
  | .col (some (j, s)) => GroupedRAM.encodeMove (Flat.Move.col (I := Fin m) j s)
  | .face => 0

@[simp] theorem encode_lift {m : ℕ} (move : Flat.Move (Fin m) (Fin m)) :
    encodeMove (liftMove move) = GroupedRAM.encodeMove move := by cases move <;> rfl

inductive Scan where
  | pivot
  | rows (side : Bool)
  | cols (side : Bool)
  | shiftRows
  | shiftCols
  deriving DecidableEq

def crossScans : List Scan := [.pivot, .rows false, .rows true, .cols false, .cols true]

def scans : List Scan := crossScans ++ [.shiftRows, .shiftCols]

def pivotWord {m : ℕ} (q : State m) : List (Move m) :=
  if q none none then [.row none] else []

def rowsAt {m : ℕ} (side : Bool) (f : Fin m → Bool) : List (Coord m) :=
  ((List.finRange m).filter f).map fun i => some (i, side)

def selected {m : ℕ} (q : State m) (u : ℕ) : Scan → List (Move m)
  | .pivot => pivotWord q
  | .rows side => (rowsAt side (fun i => crossRowFlag q i side)).map Move.row
  | .cols side => (rowsAt side (fun j => crossColFlag q j side)).map Move.col
  | .shiftRows => (rowsAt false (fun i => Conjugated.parity (i.val / wide u))).map Move.row
  | .shiftCols => (rowsAt true (fun _ => true)).map Move.col

def word {m : ℕ} (q : State m) (u : ℕ) : List (Move m) := scans.flatMap (selected q u)

private theorem rowsAt_mem {m : ℕ} (side : Bool) (f : Fin m → Bool) (p : Coord m) :
    p ∈ rowsAt side f ↔ ∃ i, p = some (i, side) ∧ f i = true := by
  simp only [rowsAt, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, rfl, hi⟩
  · rintro ⟨i, rfl, hi⟩
    exact ⟨i, hi, rfl⟩

private theorem rowsAt_nodup {m : ℕ} (side : Bool) (f : Fin m → Bool) : (rowsAt side f).Nodup := by
  unfold rowsAt
  apply List.Nodup.map _ ((List.nodup_finRange m).filter _)
  intro i j he
  exact congrArg Prod.fst (Option.some.inj he)

private theorem sides_nodup {m : ℕ} (f : Fin m → Bool → Bool) :
    (rowsAt false (fun i => f i false) ++ rowsAt true (fun i => f i true)).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨rowsAt_nodup .., rowsAt_nodup .., List.disjoint_left.mpr ?_⟩
  intro p hp hq
  obtain ⟨i, rfl, _⟩ := (rowsAt_mem ..).mp hp
  obtain ⟨j, he, _⟩ := (rowsAt_mem ..).mp hq
  exact Bool.false_ne_true (congrArg Prod.snd (Option.some.inj he))

private theorem sides_mem {m : ℕ} (f : Fin m → Bool → Bool) (p : Coord m) :
    p ∈ rowsAt false (fun i => f i false) ++ rowsAt true (fun i => f i true) ↔
      ∃ i s, p = some (i, s) ∧ f i s = true := by
  rw [List.mem_append, rowsAt_mem, rowsAt_mem]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, false, hi, h⟩
    · exact ⟨i, true, hi, h⟩
  · rintro ⟨i, s, h, hi⟩
    cases s
    · exact .inl ⟨i, h, hi⟩
    · exact .inr ⟨i, h, hi⟩

theorem cross_effect {m : ℕ} (q : State m) (u : ℕ) :
    execute (crossScans.flatMap (selected q u)) q = execute (crossPrep q) q := by
  let p := execute (pivotWord q) q
  let rs := ((univ : Finset (Fin m × Bool)).filter fun a => p (some a) none = true).toList.map some
  let cs := ((univ : Finset (Fin m × Bool)).filter fun a => p none (some a) = true).toList.map some
  have hc : crossPrep q = pivotWord q ++ rs.map Move.row ++ cs.map Move.col := by
    simp [crossPrep, pivotWord, p, rs, cs, List.map_map, Function.comp_def]; rfl
  let r := rowsAt false (fun i => crossRowFlag q i false) ++ rowsAt true (fun i => crossRowFlag q i true)
  let c := rowsAt false (fun j => crossColFlag q j false) ++ rowsAt true (fun j => crossColFlag q j true)
  have hpRow (i : Fin m) (s : Bool) : p (some (i, s)) none = crossRowFlag q i s := by
    cases h : q none none <;> simp [p, pivotWord, h, execute, applyMove, crossRowFlag]
  have hpCol (i : Fin m) (s : Bool) : p none (some (i, s)) = crossColFlag q i s := by
    cases h : q none none <;> simp [p, pivotWord, h, execute, applyMove, crossColFlag, reflect]
  have hlist (f : Fin m → Bool → Bool) (a : Coord m) :
      a ∈ ((univ : Finset (Fin m × Bool)).filter (fun x => f x.1 x.2 = true)).toList.map some ↔
        ∃ i s, a = some (i, s) ∧ f i s = true := by
    simp only [List.mem_map, mem_toList, mem_filter, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨i, s, hs, rfl⟩
      exact ⟨i, s, rfl, hs⟩
    · rintro ⟨i, s, rfl, hs⟩
      exact ⟨i, s, hs, rfl⟩
  have hr (a : Coord m) : a ∈ r ↔ a ∈ rs := by
    rw [show a ∈ r ↔ _ from sides_mem (crossRowFlag q) a]
    simpa only [rs, hpRow] using (hlist (fun i s => p (some (i, s)) none) a).symm
  have hc' (a : Coord m) : a ∈ c ↔ a ∈ cs := by
    rw [show a ∈ c ↔ _ from sides_mem (crossColFlag q) a]
    simpa only [cs, hpCol] using (hlist (fun i s => p none (some (i, s))) a).symm
  have hrows : execute (r.map Move.row) p = execute (rs.map Move.row) p := by
    funext i j
    rw [run_rows _ (sides_nodup _), run_rows _ (nodup_toList _ |>.map (Option.some_injective _))]
    change (if i ∈ r then !(p i (reflect j)) else p i j) = _
    simp only [hr, rs]
  have hcols (st : State m) : execute (c.map Move.col) st = execute (cs.map Move.col) st := by
    funext i j
    rw [run_cols _ (sides_nodup _), run_cols _ (nodup_toList _ |>.map (Option.some_injective _))]
    change (if j ∈ c then !(st (reflect i) j) else st i j) = _
    simp only [hc', cs]
  rw [hc]
  simp only [crossScans, List.flatMap_cons, List.flatMap_nil, List.append_nil, execute_append]
  simp only [r, c, List.map_append, execute_append] at hrows hcols
  rw [← hrows, ← hcols]
  rfl

theorem word_effect {m : ℕ} (q : State m) (u : ℕ) :
    execute (word q u) q =
      execute ((fourChoiceShift u).map liftMove) (execute (crossPrep q) q) := by
  have hshiftR (st : State m) :
      execute ((selected q u .shiftRows)) st = execute ((rowWord (J := Fin m) false (oddRows m u)).map liftMove) st := by
    funext i j
    simp only [selected, run_rows _ (rowsAt_nodup ..), lift_rowWord, rowsAt_mem]
    simp [oddRows, and_comm]
  have hshiftC (st : State m) :
      execute ((selected q u .shiftCols)) st = execute ((colWord (I := Fin m) true univ).map liftMove) st := by
    funext i j
    simp only [selected, run_cols _ (rowsAt_nodup ..), lift_colWord, rowsAt_mem]
    simp
  rw [word, scans, List.flatMap_append, execute_append, cross_effect, fourChoiceShift]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, execute_append,
    hshiftC, hshiftR]


theorem word_length {m : ℕ} (q : State m) (u : ℕ) : (word q u).length ≤ 6 * m + 1 := by
  have hp : (pivotWord q).length ≤ 1 := by unfold pivotWord; split <;> simp
  have hr (s : Bool) (f : Fin m → Bool) : (rowsAt s f).length ≤ m := by
    simpa [rowsAt] using List.length_filter_le f (List.finRange m)
  simp only [word, scans, crossScans, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    selected, List.length_map]
  have := hr false (fun i => crossRowFlag q i false)
  have := hr true (fun i => crossRowFlag q i true)
  have := hr false (fun j => crossColFlag q j false)
  have := hr true (fun j => crossColFlag q j true)
  have := hr false (fun i => Conjugated.parity (i.val / wide u))
  have := hr true (fun _ => true)
  omega

structure Layout where
  pivot : ℕ
  rows : ℕ
  cols : ℕ
  parity : ℕ
  zero : ℕ

def scanLayout (l : Layout) (m : ℕ) (cen : Bool) : Scan → Rubik.Flat.Ternary.MoveScanRAM.Layout
  | .pivot => ⟨1, l.pivot, 0, 1, rowTag, 0⟩
  | .rows s => ⟨m, l.rows + s.toNat, 2, 1, 18 * (s.toNat + 1) + rowTag, 36⟩
  | .cols s => ⟨m, l.cols + (if cen then !s else s).toNat, 2, (!cen).toNat, 18 + colTag s, 18⟩
  | .shiftRows => ⟨m, l.parity, 1, 1, 18 + rowTag, 36⟩
  | .shiftCols => ⟨m, l.zero, 0, 0, 18 + colTag true, 18⟩

def layoutAt (l : Layout) (m : ℕ) (cen : Bool) (j : ℕ) : Rubik.Flat.Ternary.MoveScanRAM.Layout :=
  scanLayout l m cen (scans[j]?.getD .pivot)

structure Memory {m : ℕ} (l : Layout) (q : State m) (u : ℕ) (mem : ℕ → ℕ) : Prop where
  pivot : mem l.pivot = (q none none).toNat
  rows : ∀ (i : Fin m) s, mem (l.rows + 2 * i.val + s.toNat) = (crossRowFlag q i s).toNat
  cols : ∀ (j : Fin m) s, mem (l.cols + 2 * j.val + s.toNat) = (q none (some (j, s))).toNat
  parity : ∀ i : Fin m, mem (l.parity + i.val) = (Conjugated.parity (i.val / wide u)).toNat
  zero : mem l.zero = 0

theorem cross_moves_match {m : ℕ} (l : Layout) (q : State m) (u : ℕ) (mem : ℕ → ℕ)
    (hp : mem l.pivot = (q none none).toNat)
    (hr : ∀ (i : Fin m) s, mem (l.rows + 2 * i.val + s.toNat) = (crossRowFlag q i s).toNat)
    (hc' : ∀ (j : Fin m) s, mem (l.cols + 2 * j.val + s.toNat) = (q none (some (j, s))).toNat)
    (s : Scan) (hs : s ∈ crossScans) :
    Rubik.Flat.Ternary.MoveScanRAM.moves (scanLayout l m (q none none) s) mem = (selected q u s).map encodeMove := by
  cases s with
  | pivot =>
    cases hc : q none none <;>
      simp [selected, Rubik.Flat.Ternary.MoveScanRAM.moves, scanLayout, List.range_succ, Rubik.Flat.Ternary.MoveScanRAM.record,
        Rubik.Flat.Ternary.MoveScanRAM.sourceAt, Rubik.Flat.Ternary.MoveScanRAM.moveAt, hp, pivotWord, hc, encodeMove]
  | rows b =>
    unfold Rubik.Flat.Ternary.MoveScanRAM.moves selected rowsAt
    rw [← Rubik.Flat.Ternary.GroupedRAM.finRange_values, List.flatMap_map, List.map_map, MovePlan.map_filter, List.map_flatMap]
    rw [show (scanLayout l m (q none none) (.rows b)).length = m from rfl]
    apply List.flatMap_congr
    intro i _
    have he : Rubik.Flat.Ternary.MoveScanRAM.sourceAt (scanLayout l m (q none none) (.rows b)) i.val =
        l.rows + 2 * i.val + b.toNat := by simp [Rubik.Flat.Ternary.MoveScanRAM.sourceAt, scanLayout]; ring
    rw [Rubik.Flat.Ternary.MoveScanRAM.record, he, hr]
    cases crossRowFlag q i b <;> simp [Rubik.Flat.Ternary.MoveScanRAM.moveAt, scanLayout, encodeMove, GroupedRAM.encodeMove] <;> ring
  | cols b =>
    unfold Rubik.Flat.Ternary.MoveScanRAM.moves selected rowsAt
    rw [← Rubik.Flat.Ternary.GroupedRAM.finRange_values, List.flatMap_map, List.map_map, MovePlan.map_filter, List.map_flatMap]
    rw [show (scanLayout l m (q none none) (.cols b)).length = m from rfl]
    apply List.flatMap_congr
    intro j _
    have he : Rubik.Flat.Ternary.MoveScanRAM.sourceAt (scanLayout l m (q none none) (.cols b)) j.val =
        l.cols + 2 * j.val + (if q none none then !b else b).toNat := by
      simp [Rubik.Flat.Ternary.MoveScanRAM.sourceAt, scanLayout]
      ring
    rw [Rubik.Flat.Ternary.MoveScanRAM.record, he, hc']
    cases hc : q none none <;> cases b <;>
      simp [hc, Rubik.Flat.Ternary.MoveScanRAM.moveAt, scanLayout, crossColFlag] <;>
      split <;> simp_all [encodeMove, GroupedRAM.encodeMove] <;> ring
  | shiftRows | shiftCols => simp [crossScans] at hs

private theorem moves_match {m : ℕ} (l : Layout) (q : State m) (u : ℕ) (mem : ℕ → ℕ)
    (h : Memory l q u mem) (s : Scan) :
    Rubik.Flat.Ternary.MoveScanRAM.moves (scanLayout l m (q none none) s) mem = (selected q u s).map encodeMove := by
  cases s with
  | pivot | rows _ | cols _ => exact cross_moves_match l q u mem h.pivot h.rows h.cols _ (by simp [crossScans])
  | shiftRows =>
    unfold Rubik.Flat.Ternary.MoveScanRAM.moves selected rowsAt
    rw [← Rubik.Flat.Ternary.GroupedRAM.finRange_values, List.flatMap_map, List.map_map, MovePlan.map_filter, List.map_flatMap]
    rw [show (scanLayout l m (q none none) (.shiftRows)).length = m from rfl]
    apply List.flatMap_congr
    intro i _
    simp only [Rubik.Flat.Ternary.MoveScanRAM.record, Rubik.Flat.Ternary.MoveScanRAM.sourceAt, scanLayout, Nat.mul_one, h.parity]
    have hword : 18 + rowTag + i.val * 36 = 18 * (2 * i.val + 1) + rowTag := by ring
    simp only [Rubik.Flat.Ternary.MoveScanRAM.moveAt, hword]
    cases Conjugated.parity (i.val / wide u) <;> rfl
  | shiftCols =>
    unfold Rubik.Flat.Ternary.MoveScanRAM.moves selected rowsAt
    rw [← Rubik.Flat.Ternary.GroupedRAM.finRange_values, List.flatMap_map, List.map_map, MovePlan.map_filter, List.map_flatMap]
    rw [show (scanLayout l m (q none none) (.shiftCols)).length = m from rfl]
    apply List.flatMap_congr
    intro j _
    simp [Rubik.Flat.Ternary.MoveScanRAM.record, Rubik.Flat.Ternary.MoveScanRAM.sourceAt, scanLayout, h.zero, Rubik.Flat.Ternary.MoveScanRAM.moveAt,
      encodeMove, GroupedRAM.encodeMove]
    ring

theorem words_match {m : ℕ} (l : Layout) (q : State m) (u : ℕ) (mem : ℕ → ℕ)
    (h : Memory l q u mem) :
    Rubik.Flat.Ternary.MoveScanPass.words (layoutAt l m (q none none)) mem scans.length = (word q u).map encodeMove := by
  have he : (List.range scans.length).map (fun i => scans[i]?.getD .pivot) = scans := by decide
  rw [Rubik.Flat.Ternary.MoveScanPass.words, word, List.map_flatMap]
  have hh := congrArg (fun ss => ss.flatMap (fun s => (selected q u s).map encodeMove)) he
  rw [← hh, List.flatMap_map]
  exact List.flatMap_congr (fun i _ => moves_match l q u mem h _)


def bank (r : Fin 16) : Fin 22 := Fin.castLE (by decide) r
private theorem bank_inj : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev flag : Fin 22 := 16
abbrev zero : Fin 22 := 17
abbrev base0 : Fin 22 := 18
abbrev limit0 : Fin 22 := 19
abbrev base1 : Fin 22 := 20
abbrev limit1 : Fin 22 := 21
abbrev outRegister := bank Rubik.Flat.Ternary.MoveScanPass.dest
abbrev cursor := bank Rubik.Flat.Ternary.MoveScanPass.cursor
abbrev stop := bank Rubik.Flat.Ternary.MoveScanPass.stop
abbrev one := bank Rubik.Flat.Ternary.MoveScanPass.unit

def setup : Code .standard 22 := .branch (.eq flag zero)
  (ram[cursor ← base0; stop ← limit0]) (ram[cursor ← base1; stop ← limit1])

def code : Code .standard 22 := .seq setup (Rubik.Flat.Ternary.MoveScanPass.code.rename bank)

structure Input {m : ℕ} (l : Layout) (W u out : ℕ) (base : Bool → ℕ) (q : State m)
    (x : Data 22) : Prop where
  memory : Memory l q u x.mem
  flag_eq : x.regs flag = (q none none).toNat
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  out_eq : x.regs outRegister = out
  base0_eq : x.regs base0 = base false
  limit0_eq : x.regs limit0 = base false + 56
  base1_eq : x.regs base1 = base true
  limit1_eq : x.regs limit1 = base true + 56
  baseSpace : ∀ p, base p + 56 ≤ out
  rawSpace : l.rows + 2 * m ≤ out
  colSpace : l.cols + 2 * m ≤ out
  paritySpace : l.parity + m ≤ out
  pivotSpace : l.pivot < out
  zeroSpace : l.zero < out
  fit : Fits W (out + 7 * m)
  moveFit : ∀ i < 7, Fits W (Rubik.Flat.Ternary.MoveScanRAM.moveAt (layoutAt l m (q none none) i)
    (layoutAt l m (q none none) i).length)
  headers : ∀ i < 7, Block.HoldsList (base (q none none) + i * 8)
    ((Rubik.Flat.Ternary.MoveScanPass.fields (layoutAt l m (q none none) i)).map Prod.snd) x.mem

private theorem setup_exec {m W u out : ℕ} (l : Layout) (base : Bool → ℕ) (q : State m)
    (x : Data 22) (h : Input l W u out base q x) :
    ∃ y, ExecWithin W setup x y 4 ∧ y.mem = x.mem ∧
      y.regs cursor = base (q none none) ∧ y.regs stop = base (q none none) + 56 ∧
      y.regs one = 1 ∧ y.regs outRegister = out := by
  let body (b : Bool) : Code .standard 22 :=
    if b then ram[cursor ← base1; stop ← limit1] else ram[cursor ← base0; stop ← limit0]
  let finish (b : Bool) := (x.set cursor (base b)).set stop (base b + 56)
  have hd₀ : ExecWithin W (body false) x (finish false) 2 := by
    change ExecWithin W (ram[cursor ← base0; stop ← limit0]) x (finish false) 2
    ram_eval [finish, h.base0_eq, h.limit0_eq]
  have hd₁ : ExecWithin W (body true) x (finish true) 2 := by
    change ExecWithin W (ram[cursor ← base1; stop ← limit1]) x (finish true) 2
    ram_eval [finish, h.base1_eq, h.limit1_eq]
  have he0 : x.regs flag = x.regs zero ↔ q none none = false := by
    rw [h.flag_eq, h.zero_eq]
    cases q none none <;> decide
  have he : ExecWithin W setup x (finish (q none none)) 4 := by
    cases hb : q none none
    · exact (hd₀.branch_pos (cond := .eq flag zero) ((he0).mpr hb)
          (neg := body true)).mono (by decide)
    · exact hd₁.branch_neg (cond := .eq flag zero)
        (fun hn => Bool.false_ne_true ((he0.mp hn).symm.trans hb)) (pos := body false)
  exact ⟨_, he, rfl, by simp +decide [finish, Data.set_regs_of_ne], by simp [finish],
    by simp +decide [finish, Data.set_regs_of_ne, h.one_eq],
    by simp +decide [finish, Data.set_regs_of_ne, h.out_eq]⟩

theorem exec {m W u out : ℕ} (l : Layout) (base : Bool → ℕ) (q : State m) (x : Data 22)
    (h : Input l W u out base q x) (hm : 0 < m) :
    ∃ y, ExecWithin W code x y (77 * m + 153) ∧
      y.regs outRegister = out + (word q u).length ∧ Block.HoldsList out ((word q u).map encodeMove) y.mem ∧
      ∀ a < out, y.mem a = x.mem a := by
  obtain ⟨a, ha, haMem, hc, hs, h1, ho⟩ := setup_exec l base q x h
  have hn : ∀ i : ℕ, (layoutAt l m (q none none) i).length ≤ m := by
    intro i
    unfold layoutAt
    cases (scans[i]?.getD .pivot) <;> first | exact Nat.le_refl _ | exact hm
  have hsrc (i : ℕ) (_ : i < 7) (j : ℕ) (hj : j < (layoutAt l m (q none none) i).length) :
      Rubik.Flat.Ternary.MoveScanRAM.sourceAt (layoutAt l m (q none none) i) j < out := by
    have hj' := hj.trans_le (hn i)
    unfold layoutAt
    generalize hkind : scans[i]?.getD .pivot = k
    cases k with
    | pivot => simpa [scanLayout, Rubik.Flat.Ternary.MoveScanRAM.sourceAt] using h.pivotSpace
    | rows b =>
      have := h.rawSpace
      change l.rows + b.toNat + j * 2 < out
      cases b <;> simp <;> omega
    | cols b =>
      have := h.colSpace
      change l.cols + (if q none none then !b else b).toNat + j * 2 < out
      cases q none none <;> cases b <;> simp <;> omega
    | shiftRows => change l.parity + j * 1 < out; have := h.paritySpace; omega
    | shiftCols => simpa [scanLayout, Rubik.Flat.Ternary.MoveScanRAM.sourceAt] using h.zeroSpace
  obtain ⟨y, hy, ⟨hyOut, hyWords, hyMem⟩, _⟩ := ExecWithin.rename_post bank_inj
    (Rubik.Flat.Ternary.MoveScanPass.exec (layoutAt l m (q none none)) (a.comap bank) (fun i _ => hn i) hsrc h.moveFit
      (h.baseSpace _) h.fit (fun i hi => haMem.symm ▸ h.headers i hi) hc hs h1 ho)
  have he := words_match l q u a.mem (haMem.symm ▸ h.memory)
  change Rubik.Flat.Ternary.MoveScanPass.words (layoutAt l m (q none none)) a.mem 7 = _ at he
  simp only [Data.comap_mem, he, List.length_map] at hyOut hyWords
  exact ⟨y, (ha.seq hy).mono (by omega), hyOut, hyWords,
    fun p hp => (hyMem p hp).trans (congrFun haMem p)⟩

end Rubik.Flat.Odd.FourChoiceRAM.PrefixRAM
