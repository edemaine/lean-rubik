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

private noncomputable def groupSide {m : ℕ} {rows : Finset (Fin m)} (side : Bool)
    (pat : Pattern rows) (cols : Finset (Fin m)) : List (Move (Fin m) (Fin m)) :=
  rowWord false (rowsOf pat 1) ++ Conjugated.groupWord true side (rowsOf pat 2) cols ++
    rowWord false (rowsOf pat 1)

private theorem execute_runMoves_with {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 3) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) {r : Run} (hr : r ∈ runs m keys)
    (side : Bool) (q : Board (Fin m) (Fin m)) :
    execute (runMoves enumerate hm side r) q =
      execute (groupSide side (columnPattern hit rows (representative hm r)) (r.columns m)) q := by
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
      execute (columnMoves hm side r) state = execute (colWord side (r.columns m)) state := by
    simpa only [columnMoves, colWord, List.map_map, Function.comp_def] using
      execute_columns_perm (run_column_list_perm (virtualBit enumerate hit) hm keys hp hr) side state
  change execute (rowMoves selected ++ columnMoves hm side r ++ rowMoves selected) q =
    execute (groupSide side pat (r.columns m)) q
  simp only [groupSide, Conjugated.groupWord, execute_append]
  rw [execAfter, execMiddle, execBefore]

theorem execute_runMoves {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 3) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) {r : Run} (hr : r ∈ runs m keys)
    (q : Board (Fin m) (Fin m)) :
    execute (runMoves enumerate hm false r) q =
      execute (groupWord (columnPattern hit rows (representative hm r)) (r.columns m)) q :=
  execute_runMoves_with enumerate hit hm keys hp hr false q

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

private theorem execute_passMoves_action {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 3) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) (hs : keys.Pairwise (· ≤ ·))
    (side : Bool) (effect : Fin 3 → Orbit → Orbit) (q : Board (Fin m) (Fin m))
    (hword : ∀ (j : Fin m) (cols : Finset (Fin m)) (q : Board (Fin m) (Fin m)) (i k : Fin m),
      execute (groupSide side (columnPattern hit rows j) cols) q i k =
        if k ∈ cols then effect (if i ∈ rows then hit i j else 0) (q i k) else q i k)
    (i j : Fin m) :
    execute (passMoves enumerate hm side keys) q i j = effect (if i ∈ rows then hit i j else 0) (q i j) := by
  let bits := virtualBit enumerate hit
  let test (r : Run) := decide (j ∈ r.columns m)
  let op := effect (if i ∈ rows then hit i j else 0)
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
    (runMoves enumerate hm side) test op i j (by
      intro r hr state
      change execute _ state i j = _
      rw [execute_runMoves_with enumerate hit hm keys hp hr, hword]
      have hcols := columns_eq enumerate hit hm keys hp hs hr
      by_cases h : j ∈ r.columns m
      · have hc : j ∈ colsOf hit (columnPattern hit rows (representative hm r)) := hcols ▸ h
        have hj := (mem_filter.mp hc).2
        by_cases hi : i ∈ rows
        · have he : hit i (representative hm r) = hit i j := (congrFun hj ⟨i, hi⟩).symm
          simp [test, h, hi, op, he, grid]
        · simp [test, h, hi, op, grid]
      · simp [test, h, grid]) hn huniq q
  simpa only [passMoves, grid, id_eq, op, hany, ite_true] using hrun

theorem execute_passMoves {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 3) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) (hs : keys.Pairwise (· ≤ ·))
    (q : Board (Fin m) (Fin m)) :
    execute (passMoves enumerate hm false keys) q = execute (presentPass hit rows) q := by
  funext i j
  rw [execute_presentPass]
  apply execute_passMoves_action enumerate hit hm keys hp hs false action
  intro j cols state i k
  exact execute_groupWord _ cols state i k

def binarySymbol {m : ℕ} (hit : Fin m → Fin m → Bool) (i j : Fin m) : Fin 3 :=
  if hit i j then 1 else 0

/-- A binary pass uses the same grouping emitter with only the first
virtual slot in each row enabled. -/
theorem execute_binaryPassMoves {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Bool) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate (binarySymbol hit)))) (hs : keys.Pairwise (· ≤ ·))
    (side : Bool) (q : Board (Fin m) (Fin m)) :
    execute (passMoves enumerate hm side keys) q = execute (Sparse.presentPass side hit rows) q := by
  let effect (x : Fin 3) := Conjugated.action false side (decide (x = 1))
  have hw (j : Fin m) (cols : Finset (Fin m)) (st : Board (Fin m) (Fin m)) (i k : Fin m) :
      execute (groupSide side (columnPattern (binarySymbol hit) rows j) cols) st i k =
      if k ∈ cols then effect (if i ∈ rows then binarySymbol hit i j else 0) (st i k) else st i k := by
    have hempty : rowsOf (columnPattern (binarySymbol hit) rows j) 2 = ∅ := by
      ext r
      rw [mem_rowsOf]
      cases hh : hit r j <;> simp [columnPattern, binarySymbol, hh]
    have hrow : i ∈ rowsOf (columnPattern (binarySymbol hit) rows j) 1 ↔ i ∈ rows ∧ hit i j = true := by
      rw [mem_rowsOf]
      cases hh : hit i j <;> simp [columnPattern, binarySymbol, hh]
    rw [groupSide, hempty]
    have he : Conjugated.groupWord true side (∅ : Finset (Fin m)) cols = colWord side cols := by
      simp [Conjugated.groupWord, rowWord]
    rw [he, show rowWord false _ ++ colWord side cols ++ rowWord false _ =
      Conjugated.groupWord false side (rowsOf (columnPattern (binarySymbol hit) rows j) 1) cols from rfl,
      Conjugated.execute_groupWord]
    by_cases hi : i ∈ rows <;> cases hh : hit i j <;> simp [effect, binarySymbol, hrow, hi, hh]
  funext i j
  rw [Sparse.execute_presentPass, execute_passMoves_action enumerate (binarySymbol hit) hm keys hp hs side effect q hw]
  by_cases hi : i ∈ rows <;> cases hh : hit i j <;> simp [effect, binarySymbol, hi, hh]


/-- A binary pass turns each column once and uses at most one conjugator
per row for each of the at most 2ʰ distinct patterns. -/
theorem binaryPassMoves_length {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Bool) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate (binarySymbol hit)))) (hs : keys.Pairwise (· ≤ ·))
    (side : Bool) : (passMoves enumerate hm side keys).length ≤ m + 2 * h * 2 ^ h := by
  let bits := virtualBit enumerate (binarySymbol hit)
  let rs := runs m keys
  have hruns : rs.length ≤ 2 ^ h := by
    rw [show rs.length = _ from runs_length_eq_image bits keys hp hs]
    let encode (p : Fin h → Bool) := (Network.pack (fun i : Fin (h * 2) =>
      let a := finProdFinEquiv.symm i
      decide (a.2.val = 0) && p a.1)).toNat
    have he (j : Fin m) : stripRecord bits j / m = encode (fun i => hit (enumerate i).val j) := by
      rw [stripRecord_mask]
      unfold bits encode
      congr 2
      funext t
      unfold virtualBit binarySymbol
      dsimp only
      cases hh : hit (enumerate (finProdFinEquiv.symm t).1).val j
      · simp only [hh, Bool.false_eq_true, ite_false, Bool.and_false]
        split <;> decide
      · simp only [hh, ite_true, Bool.and_true]
        by_cases hz : (finProdFinEquiv.symm t).2.val = 0 <;>
          simp only [hz, ite_true, ite_false, decide_true, decide_false] <;> decide
    simp_rw [he]
    change ((univ : Finset (Fin m)).image (encode ∘ fun j i => hit (enumerate i).val j)).card ≤ _
    rw [← image_image]
    exact card_image_le.trans ((card_le_univ _).trans_eq (by simp))
  have hlen (r : Run) (hr : r ∈ rs) : (rowPairs enumerate (r.first / m)).length ≤ h := by
    let j := representative hm r
    let pat := columnPattern (binarySymbol hit) rows j
    have he := first_key bits hm keys hp hr
    have hperm : (rowPairs enumerate (r.first / m)).Perm (canonicalRows pat) := by
      rw [← he]
      exact rowPairs_perm enumerate (binarySymbol hit) j
    have hempty : rowsOf pat 2 = ∅ := by
      ext r
      rw [mem_rowsOf]
      cases hh : hit r j <;> simp [pat, columnPattern, binarySymbol, hh]
    have hsub : rowsOf pat 1 ⊆ rows := fun r hr => ((mem_rowsOf pat 1 r).mp hr).choose
    have hcard := card_le_card hsub
    have hrows := Fintype.card_congr enumerate
    rw [Fintype.card_fin, Fintype.card_coe] at hrows
    rw [hperm.length_eq, canonicalRows]
    simpa [hempty, ← hrows] using hcard
  have hrec : (rs.map fun r => r.records.length).sum = m := by
    rw [← List.length_flatMap, runs_flatten, hp.length_eq]
    simp [stripRecords]
  have hsum : (rs.map fun r => 2 * (rowPairs enumerate (r.first / m)).length).sum ≤ rs.length * (2 * h) := by
    have hh := List.sum_le_length_nsmul
      (rs.map fun r => 2 * (rowPairs enumerate (r.first / m)).length) (2 * h) (by
        intro v hv
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
        exact Nat.mul_le_mul_left _ (hlen r hr))
    simpa [nsmul_eq_mul] using hh
  have he : (passMoves enumerate hm side keys).length =
      (rs.map fun r => 2 * (rowPairs enumerate (r.first / m)).length).sum +
      (rs.map fun r => r.records.length).sum := by
    unfold passMoves
    rw [List.length_flatMap, ← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    simp [runMoves, rowMoves, columnMoves]
    omega
  rw [he, hrec]
  calc
    _ ≤ rs.length * (2 * h) + m := Nat.add_le_add_right hsum _
    _ ≤ 2 ^ h * (2 * h) + m := Nat.add_le_add_right (Nat.mul_le_mul_right _ hruns) _
    _ = _ := by ring

end Rubik.Flat.Ternary.GroupedRAM
