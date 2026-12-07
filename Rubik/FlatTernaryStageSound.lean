module

public import Rubik.FlatTernaryStageRAM
public import Rubik.FlatTernaryPlanesRAM
public import Rubik.FlatTernaryGroupedMoves
import all Rubik.FlatTernaryDeterministic
import Mathlib.Tactic

/-! Recover the actual strip words from the row-major lookup planes,
and prove their effects and move budgets. -/

@[expose] public section

namespace Rubik.Flat.Ternary.StageRAM

open Cslib.WordRAM GroupedRAM Finset RectangleStage
open Cslib.Algorithms.WordRAM.RadixSort (passes passes_perm passes_correct)

def firstRow (m w t : ℕ) : ℕ := min m (t * w)

def height (m w t : ℕ) : ℕ := min w (m - t * w)

theorem height_le (m w t : ℕ) : height m w t ≤ w := min_le_left ..

theorem firstRow_height_le (m w t : ℕ) : firstRow m w t + height m w t ≤ m := by
  unfold firstRow height
  omega

def rowOf {m w t : ℕ} (i : Fin (height m w t)) : Fin m :=
  ⟨firstRow m w t + i.val, by have := i.isLt; have := firstRow_height_le m w t; omega⟩

theorem row_mem {m w t : ℕ} (hw : 0 < w) (i : Fin (height m w t)) :
    rowOf i ∈ stripRows m w t := by
  have hi := i.isLt
  unfold height at hi
  have hv : firstRow m w t = t * w := by unfold firstRow; omega
  simp only [stripRows, mem_filter, mem_univ, true_and]
  change (firstRow m w t + i.val) / w = t
  rw [hv, Nat.mul_comm t w, Nat.mul_add_div hw, Nat.div_eq_of_lt (hi.trans_le (min_le_left ..)),
    Nat.add_zero]

noncomputable def rowOrder {m w t : ℕ} (hw : 0 < w) : Fin (height m w t) ≃ stripRows m w t :=
  Equiv.ofBijective (fun i => ⟨rowOf i, row_mem hw i⟩) (by
    constructor
    · intro i j h
      have he := congrArg (fun p : stripRows m w t => p.val.val) h
      change firstRow m w t + i.val = firstRow m w t + j.val at he
      exact Fin.ext (Nat.add_left_cancel he)
    · intro i
      have hi : i.val.val / w = t := (mem_filter.mp i.property).2
      have he := Nat.div_add_mod i.val.val w
      rw [hi, Nat.mul_comm w t] at he
      let k := i.val.val % w
      have hk := Nat.mod_lt i.val.val hw
      have hrow := i.val.isLt
      let j : Fin (height m w t) := ⟨k, by unfold k height; omega⟩
      refine ⟨j, Subtype.ext (Fin.ext ?_)⟩
      change firstRow m w t + k = i.val.val
      unfold firstRow k
      omega)

@[simp] theorem rowOrder_row {m w t : ℕ} (hw : 0 < w) (i : Fin (height m w t)) :
    (rowOrder (t := t) hw i).val.val = firstRow m w t + i.val := rfl

def layout (m w t planes scratch : ℕ) (p : Fin 3) : GroupedRAM.Layout :=
  { rows := height m w t * 2
    cols := m
    firstRow := 2 * firstRow m w t
    input := PlanesRAM.planeBase m planes p + 2 * firstRow m w t * m
    scratch := scratch
    keyBits := height m w t * 2 + (m.log2 + 1) }

noncomputable def stageHit {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u) (p : Fin 3) :
    Fin m → Fin m → Fin 3 :=
  if p = 0 then Deterministic.first q hu
  else GroupedRAM.binarySymbol (Deterministic.tail q hu (p.val - 1))

noncomputable def stripKeys {m w t : ℕ} (hw : 0 < w) (hit : Fin m → Fin m → Fin 3) : List ℕ :=
  passes (height m w t * 2 + (m.log2 + 1)) (stripRecords (virtualBit (rowOrder (t := t) hw) hit))

private theorem keys_perm {m w t : ℕ} (hw : 0 < w) (hit : Fin m → Fin m → Fin 3) :
    (stripKeys (t := t) hw hit).Perm (stripRecords (virtualBit (rowOrder (t := t) hw) hit)) := passes_perm .. 

private theorem keys_sorted {m w t : ℕ} (hw : 0 < w) (hit : Fin m → Fin m → Fin 3) :
    (stripKeys (t := t) hw hit).Pairwise (· ≤ ·) := by
  unfold stripKeys
  apply (passes_correct _ _ ?_).2
  intro a ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
  let p := (Network.pack fun i => virtualBit (rowOrder (t := t) hw) hit i j).toNat
  have hp : p < 2 ^ (height m w t * 2) := BitVec.isLt _
  have hm : m < 2 ^ (m.log2 + 1) := (Nat.log2_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))).mp (Nat.lt_succ_self _)
  change p * m + j.val < 2 ^ (height m w t * 2 + (m.log2 + 1))
  rw [Nat.pow_add]
  calc
    _ < (p + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
    _ ≤ 2 ^ (height m w t * 2) * m := Nat.mul_le_mul_right _ hp
    _ ≤ _ := Nat.mul_le_mul_left _ hm.le

noncomputable def stripMoves {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (hit : Fin m → Fin m → Fin 3) (side : Bool) (t : ℕ) : List (Move (Fin m) (Fin m)) :=
  passMoves (rowOrder (t := t) hw) hm side (stripKeys (t := t) hw hit)

noncomputable def stageMoves {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (hit : Fin m → Fin m → Fin 3) (side : Bool) : List (Move (Fin m) (Fin m)) :=
  (List.range (Sparse.oddStripCount m w)).flatMap (stripMoves hm hw hit side)


def PlaneExact {m : ℕ} (planes : ℕ) (p : Fin 3)
    (hit : Fin m → Fin m → Fin 3) (mem : ℕ → ℕ) : Prop :=
  ∀ (i j : Fin m) (b : Fin 2), mem (PlanesRAM.slot planes (p, b) i j) =
    (decide (hit i j = if b.val = 0 then 1 else 2)).toNat

theorem entry_eq_decide {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u)
    (i j : Fin m) (p : Fin 3) (b : Fin 2) (v : ℕ) (hv : RoutePassRAM.Label q hu i j v) :
    PlanesRAM.entry (p, b) v = (decide (stageHit q hu p i j = if b.val = 0 then 1 else 2)).toNat := by
  obtain ⟨_, hfirst, hlo, hhi⟩ := hv
  fin_cases p
  · fin_cases b <;> simp [PlanesRAM.entry, PlanesRAM.symbolBit, stageHit, hfirst, Fin.ext_iff]
  · fin_cases b <;>
      cases hh : Deterministic.tail q hu 0 i j <;>
      simp [PlanesRAM.entry, PlanesRAM.symbolBit, stageHit, GroupedRAM.binarySymbol, hlo, hh]
  · fin_cases b <;>
      cases hh : Deterministic.tail q hu 1 i j <;>
      simp [PlanesRAM.entry, PlanesRAM.symbolBit, stageHit, GroupedRAM.binarySymbol, hhi, hh]

theorem plane_hit {m w t planes scratch : ℕ} (hw : 0 < w) (stage : Fin 3)
    (hit : Fin m → Fin m → Fin 3) (mem : ℕ → ℕ) (h : PlaneExact planes stage hit mem) :
    StripRecordsRAM.hit (rows := (layout m w t planes scratch stage).rows)
      (cols := (layout m w t planes scratch stage).cols) mem (layout m w t planes scratch stage).input 0 =
        virtualBit (rowOrder (t := t) hw) hit := by
  funext i j
  let p := (finProdFinEquiv (m := height m w t) (n := 2)).symm i
  let r := (rowOrder (t := t) hw p.1).val
  have hrow : r.val = firstRow m w t + p.1.val := rfl
  have hp := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  change p.2.val + 2 * p.1.val = i.val at hp
  have he : (layout m w t planes scratch stage).input + j.val +
      i.val * (layout m w t planes scratch stage).cols = PlanesRAM.slot planes (stage, p.2) r j := by
    simp only [layout, PlanesRAM.slot, hrow]
    rw [← hp]
    ring
  change (mem _).testBit 0 = decide (hit r j = if p.2.val = 0 then 1 else 2)
  rw [he, h r j p.2]
  cases hb : decide (hit r j = if p.2.val = 0 then 1 else 2) <;> decide

theorem stripWords_match {m w t planes scratch : ℕ} (hm : 0 < m) (hw : 0 < w)
    (p : Fin 3) (hit : Fin m → Fin m → Fin 3) (mem : ℕ → ℕ) (side : Bool) (h : PlaneExact planes p hit mem) :
    word (layout m w t planes scratch p) side mem = (stripMoves hm hw hit side t).map encodeMove := by
  unfold word stripMoves
  rw [plane_hit hw p hit mem h]
  exact (encode_passMoves (rowOrder hw) hm side (layout m w t planes scratch p)
    (stripKeys hw hit) (firstRow m w t) rfl rfl rfl (rowOrder_row hw)).symm

theorem stageWords_match {m w planes scratch : ℕ} (hm : 0 < m) (hw : 0 < w)
    (p : Fin 3) (hit : Fin m → Fin m → Fin 3) (mem : ℕ → ℕ) (side : Bool) (h : PlaneExact planes p hit mem) :
    outputPrefix (fun t => layout m w t planes scratch p) side mem (Sparse.oddStripCount m w) =
      (stageMoves hm hw hit side).map encodeMove := by
  unfold outputPrefix stageMoves
  rw [List.map_flatMap]
  exact List.flatMap_congr (fun t _ => stripWords_match hm hw p hit mem side h)

private theorem execute_passes {m : ℕ} (left right : ℕ → List (Move (Fin m) (Fin m)))
    (h : ∀ t q, execute (left t) q = execute (right t) q)
    (n : ℕ) (q : Board (Fin m) (Fin m)) :
    execute ((List.range n).flatMap left) q = execute ((List.range n).flatMap right) q := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, execute_append]
    rw [ih, h]

theorem execute_stageMoves {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (hit : Fin m → Fin m → Fin 3) (q : Board (Fin m) (Fin m)) :
    execute (stageMoves hm hw hit false) q = execute (phase hit w) q := by
  apply execute_passes
  intro t q
  exact execute_passMoves (rowOrder (t := t) hw) hit hm (stripKeys hw hit)
    (keys_perm hw hit) (keys_sorted hw hit) q

theorem execute_stageMoves_binary {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (hit : Fin m → Fin m → Bool) (side : Bool) (q : Board (Fin m) (Fin m)) :
    execute (stageMoves hm hw (binarySymbol hit) side) q = execute (Sparse.phase side hit w) q := by
  apply execute_passes
  intro t q
  exact execute_binaryPassMoves (rowOrder (t := t) hw) hit hm (stripKeys hw (binarySymbol hit))
    (keys_perm hw _) (keys_sorted hw _) side q


theorem firstMoves_length {m u : ℕ} (q : Board (Fin m) (Fin m))
    (hm : 0 < m) (hu : 0 < u) (hu64 : 64 ≤ u) (h : ∀ i j, valid (q i j) = true)
    (hw : 0 < wide u) :
    ((stageMoves hm hw (Deterministic.first (Deterministic.prepared q u) hu) false).length : ℝ) ≤
      (m / (wide u : ℝ) + 2) * (m + 4 * wide u * ((2 : ℝ) ^ dense u + 3 * m * decay ^ u)) := by
  apply Deterministic.sum_strips_le _ _ (by unfold decay; positivity)
  intro t
  let l := layout m (wide u) t 0 0 0
  let hit := Deterministic.first (Deterministic.prepared q u) hu
  let keys := stripKeys (t := t) hw hit
  have henc := encode_passMoves (rowOrder (t := t) hw) hm false l keys
    (firstRow m (wide u) t) rfl rfl rfl (rowOrder_row hw)
  have hb := wide_output_length_le q t h hu hu64 (rowOrder hw) l keys
    rfl rfl (keys_perm hw hit) (keys_sorted hw hit)
  rw [← henc, List.length_map] at hb
  exact hb

theorem binaryMoves_length {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (hit : Fin m → Fin m → Bool) (side : Bool) :
    ((stageMoves hm hw (binarySymbol hit) side).length : ℝ) ≤
      (m / (w : ℝ) + 2) * (m + 2 * w * (2 : ℝ) ^ w) := by
  apply Deterministic.sum_strips_le _ _ (by positivity)
  intro t
  have h := binaryPassMoves_length (rowOrder (t := t) hw) hit hm (stripKeys hw (binarySymbol hit))
    (keys_perm hw _) (keys_sorted hw _) side
  have hb : m + 2 * height m w t * 2 ^ height m w t ≤ m + 2 * w * 2 ^ w := by
    have hh := height_le m w t
    gcongr
  exact_mod_cast h.trans hb

/-- The output of a full timed emitter pass is the corresponding sequence
of physical row and column moves. -/
theorem exec_moves {W m w planes base scratch out : ℕ} (p : Fin 3) (side : Bool)
    (hit : Fin m → Fin m → Fin 3) (x : Data 65)
    (hm : 0 < m) (hw : 0 < w) (hw' : w ≤ m) (hb : m.log2 + 1 ≤ 2 * w)
    (hplane : PlaneExact planes p hit x.mem)
    (hdesc : base + Sparse.oddStripCount m w * 17 ≤ scratch) (hdis : scratch + 2 * m ≤ out)
    (hheaders : ∀ i < Sparse.oddStripCount m w,
      Block.HoldsList (base + i * 17) ((fields (layout m w i planes scratch p)).map Prod.snd) x.mem)
    (hf : ∀ i < Sparse.oddStripCount m w, FitsStrip W (layout m w i planes scratch p) x.mem)
    (hspace : Fits W (out + roomPrefix (fun t => layout m w t planes scratch p) (Sparse.oddStripCount m w)))
    (hstart : x.regs descriptor = base) (hstop : x.regs descriptorEnd = base + Sparse.oddStripCount m w * 17)
    (h1 : x.regs one = 1) (ho : x.regs output = out) :
    let moves := stageMoves hm hw hit side
    ∃ y, ExecWithin W (code side) x y (1221 * m ^ 2 + 2) ∧
      y.regs output = out + moves.length ∧ Block.HoldsList out (moves.map encodeMove) y.mem ∧
      ∀ a, a < scratch ∨ (scratch + 2 * m ≤ a ∧ a < out) → y.mem a = x.mem a := by
  have hrows (i : ℕ) (_ : i < Sparse.oddStripCount m w) : (layout m w i planes scratch p).rows ≤ 2 * w := by
    have := height_le m w i
    change height m w i * 2 ≤ 2 * w
    omega
  have hbits (i : ℕ) (_ : i < Sparse.oddStripCount m w) : (layout m w i planes scratch p).keyBits ≤ 4 * w := by
    have := height_le m w i
    change height m w i * 2 + (m.log2 + 1) ≤ 4 * w
    omega
  obtain ⟨y, hy, hyOut, hyWord, hyMem⟩ := exec (fun t => layout m w t planes scratch p) side x
    le_rfl hm hw hw' (fun _ _ => rfl) hrows hbits (fun _ _ => rfl) hdesc hdis hheaders hf hspace hstart hstop h1 ho
  have he := stageWords_match (scratch := scratch) hm hw p hit x.mem side hplane
  rw [he] at hyOut hyWord
  rw [List.length_map] at hyOut
  exact ⟨y, hy, hyOut, hyWord, hyMem⟩

end Rubik.Flat.Ternary.StageRAM
