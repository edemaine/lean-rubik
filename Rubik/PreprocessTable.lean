module

public import Rubik.PreprocessSelectRAM
public import Rubik.OrbitRAM
import Mathlib.Tactic

/-! A fixed lookup table for bounded preprocessing, keyed by the
encoded colors at one local reference depth. -/

@[expose] public section

namespace Rubik.Cube.PreprocessTable

open Cslib.WordRAM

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

/-- Only outer words are scanned as common prefixes. The local corrections
are selected from the full list of bounded words. -/
def prefixes (bound : ℕ) : List (List (Move 1)) :=
  (referenceWords bound).filter (fun pre => pre.all (fun t => t.2.1.1 == 0))

def outerPacket (bound i : ℕ) : List (Move 1) := (prefixes bound)[i]?.getD []

def correction (bound id : ℕ) : List (Move 1) :=
  (referenceWords bound)[id - 1]?.getD []

def entry {n : ℕ} (e : Sticker 1 ≃ Fin n) (bound i key : ℕ) : ℕ :=
  PreprocessLookupRAM.referencePacketID (referenceWords bound) (eval permutation (outerPacket bound i))
    (colorOfKey e key)

theorem prefix_spec {bound i : ℕ} (hi : i < (prefixes bound).length) :
    (outerPacket bound i).length ≤ bound ∧ ∀ t ∈ outerPacket bound i, t.2.1.1 = 0 := by
  have h : outerPacket bound i ∈ prefixes bound := by
    simpa only [outerPacket, List.getElem?_eq_getElem hi, Option.getD_some] using List.getElem_mem hi
  unfold prefixes at h
  obtain ⟨hw, ho⟩ := List.mem_filter.mp h
  exact ⟨(mem_referenceWords _ _).mp hw, fun t ht => beq_iff_eq.mp (List.all_eq_true.mp ho t ht)⟩

theorem entry_spec {n bound i : ℕ} (e : Sticker 1 ≃ Fin n) (q : State 1)
    (h : entry e bound i (colorKey e q) ≠ 0) :
    let id := entry e bound i (colorKey e q)
    id ≤ (referenceWords bound).length ∧ (correction bound id).length ≤ bound ∧
      refPrepCheck (eval permutation (outerPacket bound i)) q (correction bound id) := by
  rw [entry, colorOfKey_key] at h
  simp only [entry, colorOfKey_key]
  unfold PreprocessLookupRAM.referencePacketID at h ⊢
  generalize he : (referenceWords bound).findFinIdx? (referenceCheck (eval permutation (outerPacket bound i)) q) = o at h ⊢
  cases o with
  | none => simp at h
  | some j =>
    have hcheck := (List.findFinIdx?_eq_some_iff.mp he).1
    have hc : correction bound (j.val + 1) = (referenceWords bound)[j] := by
      simp [correction]
    simp only [Option.map_some, Option.getD_some, hc]
    exact ⟨j.isLt, (mem_referenceWords _ _).mp (List.getElem_mem j.isLt),
      (referenceCheck_iff _ _ _).mp hcheck⟩

theorem good_exists {n m bound : ℕ} (e : Sticker 1 ≃ Fin n)
    (l : PreprocessSelectRAM.Layout) (x : Data 18)
    (hcount : l.count = (prefixes bound).length)
    (hdepth : l.depthCount = m)
    (scramble : List (Move m)) (hb : exceptionalConstant ≤ bound)
    (hkeys : ∀ j : Fin m, x.mem (l.keys + j.val) =
      colorKey e (refColors j.succ (execute scramble solved)))
    (hentries : ∀ i < l.count, ∀ key < 6 ^ n,
      x.mem (l.table + i * l.tableSize + key) = entry e bound i key) :
    ∃ i < l.count, PreprocessSelectRAM.Good l x i := by
  obtain ⟨pre, blocks, hpre, hout, hlen, hsol⟩ := referencePreprocess_exists scramble
  have hmem : pre ∈ prefixes bound := List.mem_filter.mpr
    ⟨(mem_referenceWords _ _).mpr (hpre.trans hb),
      List.all_eq_true.mpr (fun t ht => beq_iff_eq.mpr (hout t ht))⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  have hpos : i.val < l.count := hcount.symm ▸ i.isLt
  have hp : outerPacket bound i.val = pre := by
    simpa only [outerPacket, List.getElem?_eq_getElem i.isLt, Option.getD_some, List.get_eq_getElem] using hi
  refine ⟨i, hpos, ?_⟩
  intro j hj
  let a : Fin m := ⟨j, hdepth ▸ hj⟩
  change x.mem (l.table + i.val * l.tableSize + x.mem (l.keys + a.val)) ≠ 0
  rw [hkeys a, hentries _ hpos _ (colorKey_lt _ _), entry, colorOfKey_key, hp,
    PreprocessLookupRAM.referencePacketID_spec]
  exact ⟨blocks a, (mem_referenceWords _ _).mpr ((hlen a).trans hb), hsol a⟩

set_option maxHeartbeats 800000 in
/-- From the local raw colors, find a bounded common prefix and one
outer-neutral bounded packet for each depth. -/
theorem exec {W n m bound : ℕ} (e : Sticker 1 ≃ Fin n)
    (l : PreprocessSelectRAM.Layout) (x : Data 18) (hr : PreprocessSelectRAM.Registers l x)
    (hc : x.regs PreprocessSelectRAM.candidate = 0)
    (hw : x.regs PreprocessSelectRAM.winner = l.count)
    (hcount : l.count = (prefixes bound).length) (hsize : l.tableSize = 6 ^ n)
    (hdepth : l.depthCount = m)
    (hkeys : l.keys + l.depthCount ≤ l.dest) (hspace : l.table + l.count * l.tableSize ≤ l.dest)
    (hfit : Fits W (l.dest + l.depthCount)) (hcounter : Fits W l.count)
    (scramble : List (Move m)) (hb : exceptionalConstant ≤ bound)
    (hraw : ∀ j : Fin m, x.mem (l.keys + j.val) =
      colorKey e (refColors j.succ (execute scramble solved)))
    (hentries : ∀ i < l.count, ∀ key < 6 ^ n,
      x.mem (l.table + i * l.tableSize + key) = entry e bound i key) :
    ∃ y, ExecWithin W PreprocessSelectRAM.code x y (l.count * (12 * m + 17) + 12 * m + 14) ∧
      (let pre := outerPacket bound (y.regs PreprocessSelectRAM.winner)
       let blocks := fun j : Fin m => correction bound (y.mem (l.dest + j.val))
       (pre.length ≤ bound ∧ (∀ j, (blocks j).length ≤ bound) ∧
        (∀ j, eval (projectMove 0) (blocks j) = 1) ∧
        ∀ (j : Fin m) (s : Sticker m), OneDepth j.succ s →
          execute (localPreprocess (depthWord 0 pre) fun a => depthWord a.succ (blocks a))
            (execute scramble solved) s = solved s)) ∧
      y.regs PreprocessSelectRAM.winner < l.count ∧
      (∀ j : Fin m, 0 < y.mem (l.dest + j.val) ∧
        y.mem (l.dest + j.val) ≤ (referenceWords bound).length) ∧
      ∀ a, a < l.dest ∨ l.dest + m ≤ a → y.mem a = x.mem a := by
  have hv (j : ℕ) (hj : j < l.depthCount) : x.mem (l.keys + j) < l.tableSize := by
    rw [hraw ⟨j, hdepth ▸ hj⟩, hsize]
    exact colorKey_lt _ _
  obtain ⟨y, hy, hywin, hygood, hyout, hyframe⟩ :=
    PreprocessSelectRAM.exec l x hr hc hw hkeys hspace hfit hcounter hv
      (good_exists e l x hcount hdepth scramble hb hraw hentries)
  let i := y.regs PreprocessSelectRAM.winner
  let pre := outerPacket bound i
  let q := execute scramble solved
  let blocks := fun j : Fin m => correction bound (y.mem (l.dest + j.val))
  have hw' := prefix_spec (hcount ▸ hywin)
  have hyId (j : Fin m) : y.mem (l.dest + j.val) =
      entry e bound i (colorKey e (refColors j.succ q)) := by
    rw [hyout _ (hdepth.symm ▸ j.isLt), hraw j, hentries _ hywin _ (colorKey_lt _ _)]
  have hyPos (j : Fin m) : y.mem (l.dest + j.val) ≠ 0 := by
    rw [hyout _ (hdepth.symm ▸ j.isLt)]
    exact hygood j.val (hdepth.symm ▸ j.isLt)
  have hs (j : Fin m) : y.mem (l.dest + j.val) ≤ (referenceWords bound).length ∧
      (blocks j).length ≤ bound ∧ refPrepCheck (eval permutation pre) (refColors j.succ q) (blocks j) := by
    have he := hyPos j
    rw [hyId j] at he
    simpa only [blocks, hyId j] using entry_spec e (refColors j.succ q) he
  have hp := (refPrepCheck_iff q pre hw'.2 blocks).mp (fun j => (hs j).2.2)
  refine ⟨y, by simpa only [hdepth] using hy, ⟨hw'.1, fun j => (hs j).2.1,
    fun j => ((hs j).2.2).1, ?_⟩, hywin, fun j => ⟨Nat.pos_of_ne_zero (hyPos j), (hs j).1⟩, ?_⟩
  · exact (localPreprocess_correct q (depthWord 0 pre) (fun j => depthWord j.succ (blocks j))
      (fun j => depthWord_scope j.succ (blocks j)) hp.1).mp hp.2
  · simpa only [hdepth] using hyframe

end Rubik.Cube.PreprocessTable
