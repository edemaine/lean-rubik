module

public import Rubik.FlatTernaryGroupedPatterns
import all Rubik.FlatTernaryGroupedPatterns
import all Rubik.FlatTernaryActions
import all Rubik.StripEmission

/-! Interpret the grouped emitter's records as physical flat-cube moves. -/

@[expose] public section

namespace Rubik.Flat.Ternary.GroupedRAM

open Finset Cube.StripEmission
open Cube

def rowTag : ℕ := ColumnTurnsRAM.turnTag .x false .half
def colTag (side : Bool) : ℕ := ColumnTurnsRAM.turnTag .y side .half

def encodeMove {m : ℕ} : Move (Fin m) (Fin m) → ℕ
  | .row i side => 18 * (2 * i.val + side.toNat + 1) + rowTag
  | .col j side => 18 * (j.val + 1) + colTag side
  | .face => 0

def rowPair {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows) (j : Fin (h * 2)) :
    Fin m × Bool :=
  let p := finProdFinEquiv.symm j
  ((enumerate p.1).val, decide (p.2.val = 1))

def rowPairs {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows) (mask : ℕ) :
    List (Fin m × Bool) :=
  ((List.finRange (h * 2)).filter fun j => mask.testBit j.val).map (rowPair enumerate)

def rowMoves {m : ℕ} (pairs : List (Fin m × Bool)) : List (Move (Fin m) (Fin m)) :=
  pairs.map fun p => Move.row p.1 p.2

def columnMoves {m : ℕ} (hm : 0 < m) (side : Bool) (r : Run) : List (Move (Fin m) (Fin m)) :=
  r.records.map fun n => Move.col ⟨n % m, Nat.mod_lt _ hm⟩ side

def runMoves {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows) (hm : 0 < m)
    (side : Bool) (r : Run) : List (Move (Fin m) (Fin m)) :=
  let rs := rowMoves (rowPairs enumerate (r.first / m))
  rs ++ columnMoves hm side r ++ rs

private theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

private theorem slot_val {h : ℕ} (j : Fin (h * 2)) :
    2 * (finProdFinEquiv.symm j).1.val + (decide ((finProdFinEquiv.symm j).2.val = 1)).toNat = j.val := by
  have h : ∀ b : Fin 2, (decide (b.val = 1)).toNat = b.val := by decide
  rw [h]
  have he := congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
  change (finProdFinEquiv.symm j).2.val + 2 * (finProdFinEquiv.symm j).1.val = j.val at he
  omega

private theorem encode_rowPairs {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (first mask : ℕ) (hstart : ∀ i : Fin h, (enumerate i).val.val = first + i.val) :
    (rowMoves (rowPairs enumerate mask)).map encodeMove =
      RowTurnsRAM.turns (2 * first) rowTag mask (h * 2) := by
  simp only [rowMoves, rowPairs, RowTurnsRAM.turns, List.map_map, ← finRange_values,
    List.filter_map, Function.comp_def]
  apply List.map_congr_left
  intro j _
  simp only [rowPair, encodeMove, RowTurnsRAM.packedRow, hstart]
  have he := slot_val j
  rw [show 2 * (first + (finProdFinEquiv.symm j).1.val) +
      (decide ((finProdFinEquiv.symm j).2.val = 1)).toNat = 2 * first + j.val by omega]

private theorem encode_columnMoves {m : ℕ} (hm : 0 < m) (side : Bool) (r : Run) :
    (columnMoves hm side r).map encodeMove = r.records.map (ColumnTurnsRAM.encodeColumn m (colTag side)) := by
  simp only [columnMoves, List.map_map, Function.comp_def, encodeMove]
  rfl

theorem encode_runMoves {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hm : 0 < m) (side : Bool) (l : Layout) (r : Run)
    (hcols : l.cols = m) (hheight : l.rows = h * 2)
    (first : ℕ) (hfirst : l.firstRow = 2 * first)
    (hstart : ∀ i : Fin h, (enumerate i).val.val = first + i.val) :
    (runMoves enumerate hm side r).map encodeMove =
      RunTurnsRAM.templateWords (StripTurnsRAM.runLayout (emitLayout l 0) 0 r) r.records (template side) := by
  simp only [runMoves, List.map_append, encode_rowPairs enumerate first _ hstart, encode_columnMoves,
    template, RunTurnsRAM.templateWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    RunTurnsRAM.turnWords, Fin.reduceEq, ite_false, ite_true, StripTurnsRAM.runLayout,
    emitLayout, hcols, hheight, hfirst, rowTag, colTag]
  rw [List.append_assoc]

private theorem rowPair_injective {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows) :
    Function.Injective (rowPair enumerate) := by
  intro i j he
  apply finProdFinEquiv.symm.injective
  have hr : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 :=
    enumerate.injective (Subtype.ext (congrArg Prod.fst he))
  have hs : ∀ a b : Fin 2, decide (a.val = 1) = decide (b.val = 1) → a = b := by decide
  exact Prod.ext hr (hs _ _ (congrArg Prod.snd he))

private noncomputable def canonicalRows {m : ℕ} {rows : Finset (Fin m)} (p : Pattern rows) :
    List (Fin m × Bool) :=
  ((rowsOf p 1).toList.map fun i => (i, false)) ++ ((rowsOf p 2).toList.map fun i => (i, true))

private theorem canonicalRows_nodup {m : ℕ} {rows : Finset (Fin m)} (p : Pattern rows) :
    (canonicalRows p).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨(nodup_toList _).map (fun _ _ h => congrArg Prod.fst h),
    (nodup_toList _).map (fun _ _ h => congrArg Prod.fst h), ?_⟩
  apply List.disjoint_left.mpr
  intro a ha hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, _, he⟩ := List.mem_map.mp hb
  cases congrArg Prod.snd he

private theorem rowPairs_perm {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 3) (j : Fin m) :
    (rowPairs enumerate (stripRecord (virtualBit enumerate hit) j / m)).Perm
      (canonicalRows (columnPattern hit rows j)) := by
  let mask := stripRecord (virtualBit enumerate hit) j / m
  have hbits (slot : Fin (h * 2)) : mask.testBit slot.val = virtualBit enumerate hit slot j := by
    rw [show mask = _ from stripRecord_mask _ _]
    exact Network.getLsbD_pack (fun a => virtualBit enumerate hit a j) slot
  have hn : (rowPairs enumerate mask).Nodup :=
    ((List.nodup_finRange _).filter _).map (rowPair_injective enumerate)
  apply (List.perm_ext_iff_of_nodup hn (canonicalRows_nodup _)).mpr
  rintro ⟨i, side⟩
  simp only [rowPairs, canonicalRows, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    List.mem_append, mem_toList, mem_rowsOf, columnPattern]
  constructor
  · rintro ⟨slot, hbit, he⟩
    have hrow := congrArg Prod.fst he
    have hside := congrArg Prod.snd he
    let p := finProdFinEquiv.symm slot
    have hrow' : (enumerate p.1).val = i := hrow
    have hsel : hit (enumerate p.1).val j = if p.2.val = 0 then 1 else 2 := by
      rw [hbits] at hbit
      exact of_decide_eq_true hbit
    have hb : decide (p.2.val = 1) = side := hside
    have hz : ∀ a : Fin 2, a.val = 0 ∨ a.val = 1 := by decide
    have hip : i ∈ rows := hrow' ▸ (enumerate p.1).property
    rw [hrow'] at hsel
    rcases hz p.2 with hp | hp <;> simp [hp] at hb hsel
    · exact Or.inl ⟨i, ⟨hip, hsel⟩, Prod.ext rfl hb.symm⟩
    · exact Or.inr ⟨i, ⟨hip, hsel⟩, Prod.ext rfl hb.symm⟩
  · rintro (⟨r, ⟨hr, hs⟩, he⟩ | ⟨r, ⟨hr, hs⟩, he⟩)
    · cases he
      let a := enumerate.symm ⟨i, hr⟩
      let slot := finProdFinEquiv (a, (0 : Fin 2))
      refine ⟨slot, ?_, ?_⟩
      · rw [hbits]
        simp [virtualBit, slot, a, hs]
      · simp [rowPair, slot, a]
    · cases he
      let a := enumerate.symm ⟨i, hr⟩
      let slot := finProdFinEquiv (a, (1 : Fin 2))
      refine ⟨slot, ?_, ?_⟩
      · rw [hbits]
        simp [virtualBit, slot, a, hs]
      · simp [rowPair, slot, a]

private theorem execute_rowMoves_perm {m : ℕ} {a b : List (Fin m × Bool)} (h : a.Perm b)
    (q : Board (Fin m) (Fin m)) : execute (rowMoves a) q = execute (rowMoves b) q := by
  unfold execute rowMoves
  simp only [List.foldl_map]
  apply h.foldl_eq' _ q
  intro x _ y _ state
  have hc : ∀ (u v : Bool) (o : Orbit), row u (row v o) = row v (row u o) := by decide
  funext i j
  simp only [applyMove]
  split_ifs with hx hy <;> first | rfl | exact hc _ _ _

private theorem execute_columns_perm {m : ℕ} {a b : List (Fin m)} (h : a.Perm b) (side : Bool)
    (q : Board (Fin m) (Fin m)) :
    execute (a.map fun j => Move.col j side) q = execute (b.map fun j => Move.col j side) q := by
  unfold execute
  simp only [List.foldl_map]
  apply h.foldl_eq' _ q
  intro x _ y _ state
  funext i j
  simp only [applyMove]
  split_ifs <;> rfl

private theorem run_column_list_perm {m w : ℕ} (bits : Fin w → Fin m → Bool) (hm : 0 < m)
    (keys : List ℕ) (hp : keys.Perm (stripRecords bits)) {r : Run} (hr : r ∈ runs m keys) :
    (r.records.map fun k => (⟨k % m, Nat.mod_lt _ hm⟩ : Fin m)).Perm (r.columns m).toList := by
  have hn := record_nodup bits keys hp
  obtain ⟨pre, post, hd⟩ := List.append_of_mem hr
  rw [← runs_flatten m keys, hd, List.flatMap_append, List.flatMap_cons] at hn
  have hrn : r.records.Nodup := hn.of_append_right.of_append_left
  have hmap : (r.records.map fun k => (⟨k % m, Nat.mod_lt _ hm⟩ : Fin m)).Nodup := by
    apply hrn.map_on
    intro a ha b hb he
    have hl : a % m = b % m := congrArg Fin.val he
    have h₁ := Nat.mod_add_div a m
    have h₂ := Nat.mod_add_div b m
    rw [runs_homogeneous hr ha] at h₁
    rw [runs_homogeneous hr hb] at h₂
    omega
  rw [Run.columns, dite_eq_left hm]
  exact (List.perm_ext_iff_of_nodup hmap (nodup_toList _)).mpr (by simp)

theorem execute_runMoves {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 3) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) {r : Run} (hr : r ∈ runs m keys)
    (q : Board (Fin m) (Fin m)) :
    execute (runMoves enumerate hm false r) q =
      execute (groupWord (columnPattern hit rows (representative hm r)) (r.columns m)) q := by
  let pat := columnPattern hit rows (representative hm r)
  let low := (rowsOf pat 1).toList.map fun i => (i, false)
  let high := (rowsOf pat 2).toList.map fun i => (i, true)
  let selected := rowPairs enumerate (r.first / m)
  have hpairs : selected.Perm (low ++ high) := by
    have hkey := first_key (virtualBit enumerate hit) hm keys hp hr
    change (rowPairs enumerate (r.first / m)).Perm (canonicalRows pat)
    rw [← hkey]
    exact rowPairs_perm enumerate hit (representative hm r)
  have hpairs' : selected.Perm (high ++ low) := hpairs.trans (List.perm_append_comm)
  have execBefore (state : Board (Fin m) (Fin m)) :
      execute (rowMoves selected) state =
        execute (rowWord true (rowsOf pat 2)) (execute (rowWord false (rowsOf pat 1)) state) := by
    simpa [rowMoves, low, high, rowWord, List.map_append, List.map_map, Function.comp_def]
      using execute_rowMoves_perm hpairs state
  have execAfter (state : Board (Fin m) (Fin m)) :
      execute (rowMoves selected) state =
        execute (rowWord false (rowsOf pat 1)) (execute (rowWord true (rowsOf pat 2)) state) := by
    simpa [rowMoves, low, high, rowWord, List.map_append, List.map_map, Function.comp_def]
      using execute_rowMoves_perm hpairs' state
  have execMiddle (state : Board (Fin m) (Fin m)) :
      execute (columnMoves hm false r) state = execute (colWord false (r.columns m)) state := by
    simpa only [columnMoves, colWord, List.map_map, Function.comp_def] using
      execute_columns_perm (run_column_list_perm (virtualBit enumerate hit) hm keys hp hr) false state
  change execute (rowMoves selected ++ columnMoves hm false r ++ rowMoves selected) q =
    execute (groupWord pat (r.columns m)) q
  simp only [groupWord, Conjugated.groupWord, execute_append]
  rw [execAfter, execMiddle, execBefore]

def passMoves {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows) (hm : 0 < m)
    (side : Bool) (keys : List ℕ) : List (Move (Fin m) (Fin m)) :=
  (runs m keys).flatMap (runMoves enumerate hm side)

theorem encode_passMoves {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hm : 0 < m) (side : Bool) (l : Layout) (keys : List ℕ) (first : ℕ)
    (hcols : l.cols = m) (hheight : l.rows = h * 2) (hfirst : l.firstRow = 2 * first)
    (hstart : ∀ i : Fin h, (enumerate i).val.val = first + i.val) :
    (passMoves enumerate hm side keys).map encodeMove =
      StripTurnsRAM.outputWords (emitLayout l 0) (template side) (runs l.cols keys) := by
  unfold passMoves StripTurnsRAM.outputWords
  rw [List.map_flatMap, hcols]
  apply List.flatMap_congr
  intro r _
  exact encode_runMoves enumerate hm side l r hcols hheight first hfirst hstart

theorem execute_passMoves {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 3) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) (hs : keys.Pairwise (· ≤ ·))
    (q : Board (Fin m) (Fin m)) :
    execute (passMoves enumerate hm false keys) q = execute (presentPass hit rows) q := by
  funext i j
  rw [execute_presentPass]
  let bits := virtualBit enumerate hit
  let test (r : Run) := decide (j ∈ r.columns m)
  let op := action (if i ∈ rows then hit i j else 0)
  have hany : (runs m keys).any test = true := by
    have hkey : stripRecord bits j ∈ keys := hp.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange j))
    rw [← runs_flatten m keys] at hkey
    obtain ⟨r, hr, hj⟩ := List.mem_flatMap.mp hkey
    exact List.any_eq_true.mpr ⟨r, hr, decide_eq_true ((mem_columns (r := r) (j := j)).mpr
      ⟨_, hj, stripRecord_column bits j⟩)⟩
  have huniq (r : Run) (hr : r ∈ runs m keys) (s : Run) (hs' : s ∈ runs m keys)
      (h₁ : test r = true) (h₂ : test s = true) : r = s := by
    have hrj : j ∈ r.columns m := of_decide_eq_true h₁
    have hsj : j ∈ s.columns m := of_decide_eq_true h₂
    rw [columns_eq enumerate hit hm keys hp hs hr] at hrj
    rw [columns_eq enumerate hit hm keys hp hs hs'] at hsj
    have he := ((mem_filter.mp hrj).2).symm.trans (mem_filter.mp hsj).2
    have hmask := (virtual_mask_eq enumerate hit _ _).mpr he
    rw [first_key bits hm keys hp hr, first_key bits hm keys hp hs'] at hmask
    exact run_of_equal_key keys hs hr hs' hmask
  have hn : (runs m keys).Nodup := (runs_masks_increasing m keys hs).imp
    (fun he h => he.ne (congrArg (fun r : Run => r.first / m) h))
  have hrun := RectangleStage.execute_unique (grid := grid) (runs m keys)
    (runMoves enumerate hm false) test op i j (by
      intro r hr state
      change execute _ state i j = _
      rw [execute_runMoves enumerate hit hm keys hp hr, execute_groupWord]
      have hcols := columns_eq enumerate hit hm keys hp hs hr
      by_cases h : j ∈ r.columns m
      · have hc : j ∈ colsOf hit (columnPattern hit rows (representative hm r)) := hcols ▸ h
        have hj := (mem_filter.mp hc).2
        rw [← hj]
        by_cases hi : i ∈ rows <;> simp [test, h, hi, op, columnPattern, grid]
      · simp [test, h, grid]) hn huniq q
  simpa only [passMoves, grid, id_eq, op, hany, ite_true] using hrun

end Rubik.Flat.Ternary.GroupedRAM
