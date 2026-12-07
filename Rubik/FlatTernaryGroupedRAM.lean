module

public import Rubik.StripTurnsRAM
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Group a strip by its packed column patterns and emit the conjugated
column turns. The two sides of each physical row occupy separate bits of
the pattern, so the existing binary rectangle emitter can scan both. -/

@[expose] public section

namespace Rubik.Flat.Ternary.GroupedRAM

open Cslib.WordRAM
open Cube
open Cube.StripEmission (runs)
open Cslib.Algorithms.WordRAM.RadixSort (len src dst bits timeBound passes)

structure Layout where
  rows : ℕ
  cols : ℕ
  firstRow : ℕ
  input : ℕ
  scratch : ℕ
  keyBits : ℕ

def sortBank (i : Fin 28) : Fin 62 := Fin.castLE (by decide) i
def emitBank (i : Fin 34) : Fin 62 := Fin.natAdd 28 i

private theorem sortBank_injective : Function.Injective sortBank := Fin.castLE_injective (by decide)

private theorem emitBank_injective : Function.Injective emitBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem sort_ne_emit (i : Fin 28) (j : Fin 34) : sortBank i ≠ emitBank j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = 28 + j.val at he
  omega

/-- The tags distinguish physical rows from the two sides of a column. -/
def template (side : Bool) : List (Cube.Move 2) :=
  [(.x, (1, false), .half), (.y, (2, side), .half), (.x, (1, false), .half)]

def setSource : Code .standard 62 :=
  .op (.copy (emitBank StripTurnsRAM.source) (sortBank (StripRecordsRAM.Sorted.sortBank src)))

def code (side : Bool) : Code .standard 62 :=
  .seq (StripRecordsRAM.Sorted.code.rename sortBank)
    (.seq setSource ((StripTurnsRAM.code (template side)).rename emitBank))

def emitLayout (l : Layout) (source : ℕ) : StripTurnsRAM.Layout :=
  ⟨l.rows, l.firstRow, l.cols, source, l.cols, 2 ^ l.rows⟩

def time (l : Layout) : ℕ :=
  StripRecordsRAM.prepareTime l.rows l.cols + timeBound l.cols l.keyBits +
    (100 + 39 * l.rows) * l.cols + 3

open StripRecordsRAM (column input output bank constOne)
open StripRecordsRAM.Sorted (prepareBank)

def sortInput (l : Layout) (x : Data 28) : Prop :=
  x.regs (prepareBank column) = 0 ∧ x.regs (prepareBank input) = l.input ∧
  x.regs (prepareBank output) = l.scratch ∧ x.regs (prepareBank (bank StripMaskRAM.limit)) = l.rows ∧
  x.regs (prepareBank StripRecordsRAM.columns) = l.cols ∧ x.regs (prepareBank (bank StripMaskRAM.stage)) = 0 ∧
  x.regs (prepareBank constOne) = 1 ∧
  x.regs (StripRecordsRAM.Sorted.sortBank len) = l.cols ∧
  x.regs (StripRecordsRAM.Sorted.sortBank src) = l.scratch ∧
  x.regs (StripRecordsRAM.Sorted.sortBank dst) = l.scratch + l.cols ∧
  x.regs (StripRecordsRAM.Sorted.sortBank bits) = l.keyBits

structure EmitInput (l : Layout) (x : Data 34) (out : ℕ) : Prop where
  height_eq : x.regs StripTurnsRAM.height = l.rows
  first_eq : x.regs StripTurnsRAM.firstRow = l.firstRow
  cols_eq : x.regs StripTurnsRAM.cols = l.cols
  limit_eq : x.regs StripTurnsRAM.limit = l.cols
  sentinel_eq : x.regs StripTurnsRAM.sentinel = 2 ^ l.rows
  cursor_eq : x.regs StripTurnsRAM.cursor = 0
  dest_eq : x.regs StripTurnsRAM.dest = out

theorem exec {W out : ℕ} (l : Layout) (x : Data 62) (side : Bool)
    (hr : sortInput l (x.comap sortBank)) (he : EmitInput l (x.comap emitBank) out)
    (hcols : 0 < l.cols) (habove : l.input + l.rows * l.cols ≤ l.scratch)
    (hdis : l.scratch + 2 * l.cols ≤ out)
    (hind : Fits W (l.input + (l.rows + 1) * l.cols))
    (hout : Fits W (out + 3 * ((l.rows + 2) * l.cols)))
    (hwidth : Fits W (2 ^ l.rows)) (hkey : Fits W (2 ^ l.rows * l.cols))
    (hkeyBits : 2 ^ l.rows * l.cols ≤ 2 ^ l.keyBits) (hbfit : Fits W l.keyBits)
    (htwo : Fits W 2) (hrow : Fits W (18 * (l.firstRow + l.rows + 1)))
    (hcol : Fits W (18 * (l.cols + 1)))
    (hdata : ∀ a, l.input ≤ a → a < l.input + l.rows * l.cols → Fits W (x.mem a)) :
    let hit := StripRecordsRAM.hit (rows := l.rows) (cols := l.cols) x.mem l.input 0
    let keys := passes l.keyBits (stripRecords hit)
    let word := StripTurnsRAM.outputWords (emitLayout l 0) (template side) (runs l.cols keys)
    ∃ y, ExecWithin W (code side) x y (time l) ∧
      keys.Perm (stripRecords hit) ∧ keys.Pairwise (· ≤ ·) ∧
      y.regs (emitBank StripTurnsRAM.dest) = out + word.length ∧
      Block.HoldsList out word y.mem ∧
      ∀ a, a < l.scratch ∨ (l.scratch + 2 * l.cols ≤ a ∧
        (a < out ∨ out + word.length ≤ a)) → y.mem a = x.mem a := by
  obtain ⟨hc₀, hs, hd, hrows, hm, ht, h₁, hn, hsrc, hdst, hb⟩ := hr
  let hit := StripRecordsRAM.hit (rows := l.rows) (cols := l.cols) x.mem l.input 0
  let keys := passes l.keyBits (stripRecords hit)
  have hspace : Fits W (l.scratch + 2 * l.cols) := hout.of_le (by omega)
  obtain ⟨a, ha, ⟨hkeys, hp, hsorted, hwhere, hmod⟩, hframe⟩ :=
    ExecWithin.rename_post sortBank_injective
      (StripRecordsRAM.Sorted.exec (x.comap sortBank) hc₀ hs hd hrows hm ht h₁ hn hsrc hdst hb
        habove hind hspace hwidth hkey hkeyBits hbfit htwo hdata)
  let ptr := a.regs (sortBank (StripRecordsRAM.Sorted.sortBank src))
  have hptr : ptr + l.cols ≤ l.scratch + 2 * l.cols := by
    change ptr = l.scratch ∨ ptr = l.scratch + l.cols at hwhere
    rcases hwhere with h | h <;> omega
  let b := a.set (emitBank StripTurnsRAM.source) ptr
  have hab : ExecWithin W setSource a b 1 := ExecWithin.copy
  have hreg (j : Fin 34) (hj : j ≠ StripTurnsRAM.source) :
      (b.comap emitBank).regs j = (x.comap emitBank).regs j :=
    (Data.set_regs_of_ne (x := a) (fun h => hj (emitBank_injective h)) ptr).trans
      (hframe (emitBank j) (fun i => sort_ne_emit i j))
  let L := emitLayout l ptr
  have hL : StripTurnsRAM.Registers L (b.comap emitBank) :=
    ⟨(hreg _ (by decide)).trans he.height_eq, (hreg _ (by decide)).trans he.first_eq,
      (hreg _ (by decide)).trans he.cols_eq, by simp [b, L, emitLayout, Data.comap],
      (hreg _ (by decide)).trans he.limit_eq, (hreg _ (by decide)).trans he.sentinel_eq⟩
  change keys.Perm (stripRecords hit) at hp
  have hl : keys.length = l.cols := hp.length_eq.trans (by simp [stripRecords])
  have hsize : ∀ k ∈ keys, k / l.cols < L.sentinel := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hk)
    rw [stripRecord_mask]
    exact (Network.pack (fun i => hit i j)).isLt
  have hroom := StripTurnsRAM.room_le L (template side) keys
  have hfit : Fits W (out + StripTurnsRAM.room L (template side) (runs l.cols keys)) := by
    apply hout.of_le
    exact Nat.add_le_add_left (by simpa [L, emitLayout, template, hl] using hroom) out
  have hbfit : StripTurnsRAM.FitsLayout W L :=
    ⟨hcols, hspace.of_le hptr, hrow, hcol, hwidth⟩
  obtain ⟨y, hy, ⟨_, _, hyout, hymem, hyframe⟩, _⟩ :=
    ExecWithin.rename_post emitBank_injective
      (StripTurnsRAM.exec L (template side) (b.comap emitBank) keys hL
        ((hreg _ (by decide)).trans he.cursor_eq) ((hreg _ (by decide)).trans he.dest_eq)
        hl hkeys hsorted hsize hbfit (hptr.trans hdis) hfit)
  have htime := StripTurnsRAM.budget_le_of_length L (template side) keys
    (cap := 3) (by simp [template])
  have hword : StripTurnsRAM.outputWords L (template side) (runs L.cols keys) =
      StripTurnsRAM.outputWords (emitLayout l 0) (template side) (runs l.cols keys) := rfl
  rw [hword] at hyout hymem hyframe
  refine ⟨y, (ha.seq (hab.seq hy)).mono ?_, hp, hsorted, hyout, hymem, ?_⟩
  · simp only [hl, L, emitLayout, time] at htime ⊢
    rw [show 31 + 23 * 3 + 13 * 3 * l.rows = 100 + 39 * l.rows by omega] at htime
    omega
  · intro p h
    have houtside : p < out ∨ out +
        (StripTurnsRAM.outputWords (emitLayout l 0) (template side) (runs l.cols keys)).length ≤ p := by
      rcases h with h | ⟨_, h⟩
      · exact Or.inl (lt_of_lt_of_le h (by omega))
      · exact h
    have hkeep : y.mem p = a.mem p := hyframe p houtside
    rw [hkeep]
    exact hmod p (by
      simp only [Block.mem_footprint, Block.Owns]
      rcases h with h | ⟨h, _⟩ <;> omega)


/-- The emitter adds one column turn per record and two row passes per run. -/
theorem output_length_le (l : Layout) (side : Bool) (keys : List ℕ) :
    (StripTurnsRAM.outputWords (emitLayout l 0) (template side) (runs l.cols keys)).length ≤
      keys.length + 2 * l.rows * (runs l.cols keys).length := by
  let L := emitLayout l 0
  let word := StripTurnsRAM.outputWords L (template side)
  have h (rs : List StripEmission.Run) :
      (word rs).length ≤ (rs.flatMap StripEmission.Run.records).length + 2 * l.rows * rs.length := by
    induction rs with
    | nil => simp [word, StripTurnsRAM.outputWords]
    | cons r rs ih =>
      have hl : (RunTurnsRAM.templateWords (StripTurnsRAM.runLayout L 0 r) r.records
          (template side)).length ≤ r.records.length + 2 * l.rows := by
        have hr := RowTurnsRAM.turns_length_le l.firstRow
          (ColumnTurnsRAM.turnTag .x false .half) (r.first / l.cols) l.rows
        simp only [template, RunTurnsRAM.templateWords, List.flatMap_cons, List.flatMap_nil,
          RunTurnsRAM.turnWords, Fin.reduceEq, ite_false, ite_true, List.append_nil,
          List.length_append, List.length_map, StripTurnsRAM.runLayout, L, emitLayout]
        omega
      simp only [word, StripTurnsRAM.stepWords, List.flatMap_cons, List.length_append,
        List.length_cons, Nat.mul_succ] at ih ⊢
      omega
  simpa only [word, L, StripEmission.runs_flatten] using h (runs l.cols keys)

/-- A sorted list has one output run per packed column mask. -/
theorem runs_length_eq_image {m w : ℕ} (hit : Fin w → Fin m → Bool) (keys : List ℕ)
    (hp : keys.Perm (stripRecords hit)) (hs : keys.Pairwise (· ≤ ·)) :
    (runs m keys).length = ((Finset.univ : Finset (Fin m)).image
      fun j => stripRecord hit j / m).card := by
  classical
  let masks := (runs m keys).map fun r => r.first / m
  have hn : masks.Nodup :=
    (List.pairwise_map.mpr (StripEmission.runs_masks_increasing m keys hs)).imp
      (fun a => (ne_of_lt a : _ ≠ _))
  have he : masks.toFinset = Finset.univ.image fun j => stripRecord hit j / m := by
    ext mask
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and, masks]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hkey : r.first ∈ keys := by
        rw [← StripEmission.runs_flatten m keys]
        exact List.mem_flatMap.mpr ⟨r, hr, by simp [StripEmission.Run.records]⟩
      obtain ⟨j, _, hj⟩ := List.mem_map.mp (hp.mem_iff.mp hkey)
      exact ⟨j, congrArg (· / m) hj⟩
    · rintro ⟨j, rfl⟩
      have hkey : stripRecord hit j ∈ keys := hp.mem_iff.mpr
        (List.mem_map_of_mem (List.mem_finRange j))
      rw [← StripEmission.runs_flatten m keys] at hkey
      obtain ⟨r, hr, hk⟩ := List.mem_flatMap.mp hkey
      exact ⟨r, hr, (StripEmission.runs_homogeneous hr hk).symm⟩
  rw [← he, List.toFinset_card_of_nodup hn, List.length_map]

end Rubik.Flat.Ternary.GroupedRAM
