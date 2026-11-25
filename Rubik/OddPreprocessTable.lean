module

public import Rubik.OddPreprocessReference
public import Rubik.PreprocessSelectRAM
import Mathlib.Tactic

/-! Fixed-size tables for selecting odd-cube preprocessing packets. -/

@[expose] public section

namespace Rubik.Cube.Odd.PreprocessTable

open Cube Cslib.WordRAM

def colorDigits {n : ℕ} (e : Sticker 1 ≃ Fin n) (q : State 1) : List ℕ :=
  List.ofFn fun k => (faceIndex (q (e.symm k))).val

def colorKey {n : ℕ} (e : Sticker 1 ≃ Fin n) (q : State 1) : ℕ :=
  Nat.ofDigits 6 (colorDigits e q)

private theorem colorDigits_lt {n : ℕ} (e : Sticker 1 ≃ Fin n) (q : State 1)
    (d : ℕ) (hd : d ∈ colorDigits e q) : d < 6 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  exact (faceIndex (q (e.symm i))).isLt

theorem colorKey_lt {n : ℕ} (e : Sticker 1 ≃ Fin n) (q : State 1) :
    colorKey e q < 6 ^ n := by
  simpa only [colorKey, colorDigits, List.length_ofFn] using
    Nat.ofDigits_lt_base_pow_length (b := 6) (by decide) (colorDigits_lt e q)

def colorOfKey {n : ℕ} (e : Sticker 1 ≃ Fin n) (key : ℕ) : State 1 :=
  fun s => speffzFace ((Nat.digitsAppend 6 n key)[(e s).val]?.getD 0)

private theorem speffzFace_faceIndex (f : Face) : speffzFace (faceIndex f).val = f := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem colorOfKey_key {n : ℕ} (e : Sticker 1 ≃ Fin n) (q : State 1) :
    colorOfKey e (colorKey e q) = q := by
  have hd : Nat.digitsAppend 6 n (colorKey e q) = colorDigits e q :=
    (Nat.setInvOn_digitsAppend_ofDigits (b := 6) (by decide) n).1
      ⟨List.length_ofFn, colorDigits_lt e q⟩
  funext s
  simp only [colorOfKey, hd, colorDigits, List.getElem?_ofFn, (e s).isLt, dite_true,
    Option.getD_some, Fin.eta, Equiv.symm_apply_apply, speffzFace_faceIndex]

def referenceCoords : List (Coord 1) :=
  none :: (List.finRange 2).flatMap fun d => [some (d, false), some (d, true)]

theorem mem_referenceCoords (c : Coord 1) : c ∈ referenceCoords := by
  rcases c with _ | ⟨d, b⟩
  · simp [referenceCoords]
  · apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    exact ⟨d, List.mem_finRange d, by cases b <;> simp⟩

def referenceTurns : List (Move 1) := do
  let a ← [Axis.x, .y, .z]
  let c ← referenceCoords
  let angle ← [Angle.positive, .half, .negative]
  return (a, c, angle)

theorem mem_referenceTurns (t : Move 1) : t ∈ referenceTurns := by
  rcases t with ⟨a, c, angle⟩
  exact List.mem_flatMap.mpr ⟨a, by cases a <;> simp,
    List.mem_flatMap.mpr ⟨c, mem_referenceCoords c,
      List.mem_flatMap.mpr ⟨angle, by cases angle <;> simp, by simp⟩⟩⟩

def referenceWords : ℕ → List (List (Move 1))
  | 0 => [[]]
  | n + 1 => [] :: referenceTurns.flatMap fun t => (referenceWords n).map (t :: ·)

theorem mem_referenceWords (w : List (Move 1)) (n : ℕ) :
    w ∈ referenceWords n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [referenceWords]
  | succ n ih =>
    cases w with
    | nil => simp [referenceWords]
    | cons t v =>
      simp [referenceWords, mem_referenceTurns, ih]

def checkPacket {n : Nat} (e : Sticker 1 ≃ Fin n) (p : Equiv.Perm (Sticker 1))
    (q : State 1) (packet : List (Move 1)) : Bool :=
  let shared := eval (localAction none) packet
  let action := eval permutation packet * p
  (List.finRange n).all fun i =>
    ((shared (e.symm i)).val == (e.symm i).val) &&
      decide (q (action.symm (e.symm i)) = solved (e.symm i))

theorem checkPacket_iff {n : Nat} (e : Sticker 1 ≃ Fin n) (p : Equiv.Perm (Sticker 1))
    (q : State 1) (packet : List (Move 1)) :
    checkPacket e p q packet = true ↔ refPrepCheck p q packet := by
  constructor
  · intro h
    have atSticker (s : Sticker 1) :
        eval (localAction none) packet s = s ∧
          q ((eval permutation packet * p).symm s) = solved s := by
      have hi := List.all_eq_true.mp h (e s) (List.mem_finRange (e s))
      simpa only [Equiv.symm_apply_apply, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq, Subtype.ext_iff] using hi
    exact ⟨Equiv.ext fun s => (atSticker s).1, funext fun s => (atSticker s).2⟩
  · rintro ⟨common, solvedColors⟩
    apply List.all_eq_true.mpr
    intro i _
    have fixed : eval (localAction none) packet (e.symm i) = e.symm i := by rw [common]; rfl
    exact Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr (congrArg Subtype.val fixed),
        decide_eq_true (congrFun solvedColors (e.symm i))⟩

def commonWords (bound : Nat) : List (List (Move 1)) :=
  (referenceWords bound).filter fun w => w.all fun t => scope t == none

def commonPacket (bound i : Nat) : List (Move 1) :=
  (commonWords bound)[i]?.getD []

def localPacket (bound i : Nat) : List (Move 1) :=
  (referenceWords bound)[i - 1]?.getD []

def entry {n : Nat} (e : Sticker 1 ≃ Fin n) (bound i key : Nat) : Nat :=
  ((referenceWords bound).findFinIdx?
    (checkPacket e (eval permutation (commonPacket bound i)) (colorOfKey e key))).map
    (fun j => j.val + 1) |>.getD 0

theorem commonPacket_spec {bound i : Nat} (hi : i < (commonWords bound).length) :
    (commonPacket bound i).length ≤ bound ∧ ∀ t ∈ commonPacket bound i, scope t = none := by
  have h : commonPacket bound i ∈ commonWords bound := by
    simpa only [commonPacket, List.getElem?_eq_getElem hi, Option.getD_some] using List.getElem_mem hi
  obtain ⟨hw, hc⟩ := List.mem_filter.mp h
  exact ⟨(mem_referenceWords _ _).mp hw, fun t ht => beq_iff_eq.mp (List.all_eq_true.mp hc t ht)⟩

theorem entry_spec {n bound i : Nat} (e : Sticker 1 ≃ Fin n) (q : State 1)
    (h : entry e bound i (colorKey e q) ≠ 0) :
    let id := entry e bound i (colorKey e q)
    id ≤ (referenceWords bound).length ∧ (localPacket bound id).length ≤ bound ∧
      refPrepCheck (eval permutation (commonPacket bound i)) q (localPacket bound id) := by
  simp only [entry, colorOfKey_key] at h ⊢
  generalize he : (referenceWords bound).findFinIdx?
      (checkPacket e (eval permutation (commonPacket bound i)) q) = o at h ⊢
  cases o with
  | none => simp at h
  | some j =>
    have hc := (List.findFinIdx?_eq_some_iff.mp he).1
    have hl : localPacket bound (j.val + 1) = (referenceWords bound)[j] := by simp [localPacket]
    simp only [Option.map_some, Option.getD_some, hl]
    exact ⟨j.isLt, (mem_referenceWords _ _).mp (List.getElem_mem j.isLt),
      (checkPacket_iff _ _ _ _).mp hc⟩

theorem entry_ne_zero {n bound i : Nat} (e : Sticker 1 ≃ Fin n) (q : State 1)
    (packet : List (Move 1)) (hlen : packet.length ≤ bound)
    (valid : refPrepCheck (eval permutation (commonPacket bound i)) q packet) :
    entry e bound i (colorKey e q) ≠ 0 := by
  intro hz
  simp only [entry, colorOfKey_key] at hz
  generalize he : (referenceWords bound).findFinIdx?
      (checkPacket e (eval permutation (commonPacket bound i)) q) = o at hz
  cases o with
  | some j => simp at hz
  | none =>
    have absent := List.findFinIdx?_eq_none_iff.mp he
    have hm := (mem_referenceWords _ _).mpr hlen
    have found := (checkPacket_iff e _ q packet).mpr valid
    exact absent packet hm found

theorem good_exists {n m bound : Nat} (e : Sticker 1 ≃ Fin n)
    (l : PreprocessSelectRAM.Layout) (x : Data 18)
    (hcount : l.count = (commonWords bound).length) (hdepth : l.depthCount = m)
    (scramble : List (Move m)) (hb : exceptionalConstant ≤ bound)
    (hraw : ∀ j : Fin m, x.mem (l.keys + j.val) =
      colorKey e (refColors j.succ (execute scramble solved)))
    (hentries : ∀ i < l.count, ∀ key < 6 ^ n,
      x.mem (l.table + i * l.tableSize + key) = entry e bound i key) :
    ∃ i < l.count, PreprocessSelectRAM.Good l x i := by
  obtain ⟨common, packets, hc, hs, hl, hv⟩ := referencePreprocess_exists scramble
  have hmem : common ∈ commonWords bound := List.mem_filter.mpr
    ⟨(mem_referenceWords _ _).mpr (hc.trans hb),
      List.all_eq_true.mpr (fun t ht => beq_iff_eq.mpr (hs t ht))⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  have hpos : i.val < l.count := hcount.symm ▸ i.isLt
  have hcommon : commonPacket bound i.val = common := by
    simpa only [commonPacket, List.getElem?_eq_getElem i.isLt, Option.getD_some,
      List.get_eq_getElem] using hi
  refine ⟨i, hpos, ?_⟩
  intro j hj
  let a : Fin m := ⟨j, hdepth ▸ hj⟩
  change x.mem (l.table + i.val * l.tableSize + x.mem (l.keys + a.val)) ≠ 0
  rw [hraw a, hentries _ hpos _ (colorKey_lt _ _)]
  exact entry_ne_zero e _ (packets a) ((hl a).trans hb) (hcommon.symm ▸ hv a)

/-- Given the fixed reference table and the input colors, select a shared
word and a valid local packet at each depth in linear time. -/
theorem exec {W n m bound : Nat} (e : Sticker 1 ≃ Fin n)
    (l : PreprocessSelectRAM.Layout) (x : Data 18) (hr : PreprocessSelectRAM.Registers l x)
    (hc : x.regs PreprocessSelectRAM.candidate = 0)
    (hw : x.regs PreprocessSelectRAM.winner = l.count)
    (hcount : l.count = (commonWords bound).length) (hsize : l.tableSize = 6 ^ n)
    (hdepth : l.depthCount = m) (hkeys : l.keys + l.depthCount ≤ l.dest)
    (hspace : l.table + l.count * l.tableSize ≤ l.dest)
    (hfit : Fits W (l.dest + l.depthCount)) (hcounter : Fits W l.count)
    (scramble : List (Move m)) (hb : exceptionalConstant ≤ bound)
    (hraw : ∀ j : Fin m, x.mem (l.keys + j.val) =
      colorKey e (refColors j.succ (execute scramble solved)))
    (hentries : ∀ i < l.count, ∀ key < 6 ^ n,
      x.mem (l.table + i * l.tableSize + key) = entry e bound i key) :
    ∃ y, ExecWithin W PreprocessSelectRAM.code x y (l.count * (12 * m + 17) + 12 * m + 14) ∧
      (let common := commonPacket bound (y.regs PreprocessSelectRAM.winner)
       let packets := fun j : Fin m => localPacket bound (y.mem (l.dest + j.val))
       common.length ≤ bound ∧ (∀ t ∈ common, scope t = none) ∧
          ∀ j, (packets j).length ≤ bound ∧
            refPrepCheck (eval permutation common) (refColors j.succ (execute scramble solved))
              (packets j)) ∧
      y.regs PreprocessSelectRAM.winner < l.count ∧
      (∀ j : Fin m, 0 < y.mem (l.dest + j.val) ∧
        y.mem (l.dest + j.val) ≤ (referenceWords bound).length) ∧
      ∀ a, a < l.dest ∨ l.dest + m ≤ a → y.mem a = x.mem a := by
  have hv (j : Nat) (hj : j < l.depthCount) : x.mem (l.keys + j) < l.tableSize := by
    rw [hraw ⟨j, hdepth ▸ hj⟩, hsize]
    exact colorKey_lt _ _
  obtain ⟨y, hy, hywin, hygood, hyout, hyframe⟩ :=
    PreprocessSelectRAM.exec l x hr hc hw hkeys hspace hfit hcounter hv
      (good_exists e l x hcount hdepth scramble hb hraw hentries)
  let i := y.regs PreprocessSelectRAM.winner
  let q := execute scramble solved
  have common := commonPacket_spec (hcount ▸ hywin)
  have idEq (j : Fin m) : y.mem (l.dest + j.val) =
      entry e bound i (colorKey e (refColors j.succ q)) := by
    rw [hyout _ (hdepth.symm ▸ j.isLt), hraw j, hentries _ hywin _ (colorKey_lt _ _)]
  have positive (j : Fin m) : y.mem (l.dest + j.val) ≠ 0 := by
    rw [hyout _ (hdepth.symm ▸ j.isLt)]
    exact hygood j.val (hdepth.symm ▸ j.isLt)
  have spec (j : Fin m) := entry_spec e (refColors j.succ q) (idEq j ▸ positive j)
  refine ⟨y, by simpa only [hdepth] using hy, ⟨common.1, common.2, ?_⟩,
    hywin, ?_, by simpa only [hdepth] using hyframe⟩
  · intro j
    change (localPacket bound (y.mem (l.dest + j.val))).length ≤ bound ∧
      refPrepCheck (eval permutation (commonPacket bound i)) (refColors j.succ q)
        (localPacket bound (y.mem (l.dest + j.val)))
    rw [idEq j]
    exact (spec j).2
  · intro j
    exact ⟨Nat.pos_of_ne_zero (positive j), (idEq j).symm ▸ (spec j).1⟩

end Rubik.Cube.Odd.PreprocessTable
