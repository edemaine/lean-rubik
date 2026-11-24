module

public import Rubik.OrbitStripRAM
public import Rubik.StripRecordsRAM
import Mathlib.Tactic

/-! From raw orbit colors to sorted rectangle records in one execution. -/

@[expose] public section

namespace Rubik.Cube.Permnet61StripRAM

open Cslib.WordRAM Network

structure Layout where
  rows : ℕ
  cols : ℕ
  colors : ℕ
  masks : ℕ
  table : ℕ
  stage : ℕ
  keyBits : ℕ

def Layout.count (l : Layout) : ℕ := l.rows * l.cols

def Layout.records (l : Layout) : ℕ := l.masks + l.count

def Layout.workspace (l : Layout) : ℕ := l.count + 2 * l.cols

def Layout.cost (l : Layout) : ℕ :=
  (187 * l.count + 2) + (StripRecordsRAM.prepareTime l.rows l.cols +
    Cslib.Algorithms.WordRAM.RadixSort.timeBound l.cols l.keyBits)

def routeBank (r : Fin 17) : Fin 45 := Fin.castLE (by decide) r

def recordsBank (r : Fin 28) : Fin 45 := Fin.natAdd 17 r

private theorem routeBank_injective : Function.Injective routeBank := Fin.castLE_injective (by decide)

private theorem recordsBank_injective : Function.Injective recordsBank := by
  intro a b he
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

private theorem banks_disjoint (r : Fin 17) (s : Fin 28) : routeBank r ≠ recordsBank s := by
  intro he
  have h := congrArg Fin.val he
  change r.val = 17 + s.val at h
  omega

def RoutingRegisters (l : Layout) (x : Data 17) : Prop :=
  x.regs OrbitStripRAM.orbit = 0 ∧ x.regs OrbitStripRAM.limit = l.count ∧
  x.regs OrbitStripRAM.source = l.colors ∧ x.regs OrbitStripRAM.dest = l.masks ∧
  x.regs OrbitStripRAM.tableBase = l.table ∧ x.regs OrbitStripRAM.one = 1 ∧
  x.regs OrbitStripRAM.blockSize = 24

open StripRecordsRAM (column input output constOne)
open StripRecordsRAM.Sorted (prepareBank sortBank)
open Cslib.Algorithms.WordRAM.RadixSort (len src dst bits passes)

def RecordRegisters (l : Layout) (x : Data 28) : Prop :=
  x.regs (prepareBank column) = 0 ∧ x.regs (prepareBank input) = l.masks ∧
  x.regs (prepareBank output) = l.records ∧
  x.regs (prepareBank (StripRecordsRAM.bank StripMaskRAM.limit)) = l.rows ∧
  x.regs (prepareBank StripRecordsRAM.columns) = l.cols ∧
  x.regs (prepareBank (StripRecordsRAM.bank StripMaskRAM.stage)) = l.stage ∧
  x.regs (prepareBank constOne) = 1 ∧ x.regs (sortBank len) = l.cols ∧
  x.regs (sortBank src) = l.records ∧ x.regs (sortBank dst) = l.records + l.cols ∧
  x.regs (sortBank bits) = l.keyBits

def stageMask (l : Layout) (q : ℕ → Fin 24 → Color) (i : Fin l.rows) (j : Fin l.cols) : Bool :=
  (physical61Mask (q (i.val * l.cols + j.val)))[l.stage]?.getD false

def code : Code .standard 45 := .seq
  (OrbitStripRAM.code.rename routeBank) (StripRecordsRAM.Sorted.code.rename recordsBank)

private theorem maskWidth {q : Fin 24 → Color} (hq : Reorders orbitTarget q) :
    orbitMaskWord q < 2 ^ 61 := by
  have hlen : (physical61Mask q).length = 61 := by
    rw [(physical61Mask_correct q hq).1, ← physical61Swaps_eq]
    simp [colorNetwork, physical61Templates_length]
  simpa only [orbitMaskWord, hlen] using (BitVec.ofBoolListLE (physical61Mask q)).isLt

/-- From row-major orbit colors and the fixed routing table, route a strip
and return its sorted column records for the requested stage. The strip's
mask buffer and the two radix arrays are the only writable memory. -/
theorem exec_with_location {W : ℕ} (l : Layout) (x : Data 45) (q : ℕ → Fin 24 → Color)
    (hr : RoutingRegisters l (x.comap routeBank)) (hc : RecordRegisters l (x.comap recordsBank))
    (hcolorEnd : l.colors + 24 * l.count ≤ l.masks) (hspace : l.masks + l.workspace ≤ l.table)
    (htableFit : Fits W (l.table + 6 ^ 24)) (hwidth : Fits W (2 ^ l.rows))
    (hkey : Fits W (2 ^ l.rows * l.cols)) (hcompare : 2 ^ l.rows * l.cols ≤ 2 ^ l.keyBits)
    (hkeyBits : Fits W l.keyBits)
    (hcolor : ∀ j < l.count, ∀ k : Fin 24, x.mem (l.colors + 24 * j + k.val) = (q j k).val)
    (htable : ∀ k < 6 ^ 24, x.mem (l.table + k) = orbitRoutingTable k)
    (hq : ∀ j < l.count, Reorders orbitTarget (q j)) :
    let records := stripRecords (stageMask l q)
    ∃ y : Data 45, ExecWithin W code x y l.cost ∧
      Block.HoldsList (y.regs (recordsBank (sortBank src))) (passes l.keyBits records) y.mem ∧
      (passes l.keyBits records).Perm records ∧ (passes l.keyBits records).Pairwise (· ≤ ·) ∧
      (y.regs (recordsBank (sortBank src)) = l.records ∨
        y.regs (recordsBank (sortBank src)) = l.records + l.cols) ∧
      (∀ j < l.count, y.mem (l.masks + j) = orbitMaskWord (q j)) ∧
      ∀ a, a < l.masks ∨ l.masks + l.workspace ≤ a → y.mem a = x.mem a := by
  have hrecSpace : l.records + 2 * l.cols ≤ l.table := by
    simpa only [Layout.records, Layout.workspace, Nat.add_assoc] using hspace
  obtain ⟨hr₀, hr₁, hr₂, hr₃, hr₄, hr₅, hr₆⟩ := hr
  obtain ⟨u, hu, ⟨huMask, huFrame⟩, huRegs⟩ := ExecWithin.rename_post routeBank_injective
    (OrbitStripRAM.exec (x.comap routeBank) q hr₀ hr₁ hr₂ hr₃ hr₄ hr₅ hr₆ hcolorEnd
      (by have := hrecSpace; unfold Layout.records at this; omega) htableFit hcolor htable hq)
  have hregs : (u.comap recordsBank).regs = (x.comap recordsBank).regs := by
    funext r
    exact huRegs _ (fun k => banks_disjoint k r)
  have hc' : RecordRegisters l (u.comap recordsBank) := by
    unfold RecordRegisters at hc ⊢
    rwa [hregs]
  obtain ⟨hc₀, hc₁, hc₂, hc₃, hc₄, hc₅, hc₆, hc₇, hc₈, hc₉, hc₁₀⟩ := hc'
  have hrow : Fits W (l.masks + (l.rows + 1) * l.cols) := htableFit.of_le (by
    rw [Nat.add_mul, Nat.one_mul]
    have := hrecSpace
    unfold Layout.records Layout.count at this
    omega)
  have hout : Fits W (l.records + 2 * l.cols) := htableFit.of_le (by omega)
  have htwo : Fits W 2 := htableFit.of_le (by omega)
  have hread (a : ℕ) (hlo : l.masks ≤ a) (hhi : a < l.masks + l.rows * l.cols) :
      Fits W ((u.comap recordsBank).mem a) := by
    let j := a - l.masks
    have hj : j < l.count := by unfold Layout.count; omega
    have he : l.masks + j = a := by dsimp [j]; omega
    have hm := huMask j hj
    change u.mem (l.masks + j) = _ at hm
    change Fits W (u.mem a)
    rw [← he, hm]
    exact htableFit.of_le (by have := maskWidth (hq j hj); omega)
  have hh : StripRecordsRAM.hit (rows := l.rows) (cols := l.cols)
      (u.comap recordsBank).mem l.masks l.stage = stageMask l q := by
    funext i j
    have hlt : i.val * l.cols + j.val < l.count := by
      calc
        _ < (i.val + 1) * l.cols := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
    have hm := huMask _ hlt
    change u.mem (l.masks + (i.val * l.cols + j.val)) = _ at hm
    change (u.mem (l.masks + j.val + i.val * l.cols)).testBit _ = _
    rw [show l.masks + j.val + i.val * l.cols = l.masks + (i.val * l.cols + j.val) by omega, hm]
    exact orbitMaskWord_testBit _ _
  obtain ⟨y, hy, hyQ, _⟩ := ExecWithin.rename_post recordsBank_injective
    (StripRecordsRAM.Sorted.exec (u.comap recordsBank) hc₀ hc₁ hc₂ hc₃ hc₄ hc₅ hc₆ hc₇ hc₈ hc₉ hc₁₀
      (by rfl) hrow hout hwidth hkey hcompare hkeyBits htwo hread)
  rw [hh] at hyQ
  obtain ⟨hym, hyp, hys, hyLocation, hyFrame⟩ := hyQ
  have haf (a : ℕ) (h : a < l.records ∨ l.records + 2 * l.cols ≤ a) : y.mem a = u.mem a := by
    apply hyFrame
    simp only [Block.mem_footprint, Block.Owns]
    omega
  refine ⟨y, hu.seq hy, hym, hyp, hys, hyLocation, ?_, ?_⟩
  · intro j hj
    exact (haf _ (Or.inl (by unfold Layout.records; omega))).trans (huMask j hj)
  · intro a ha
    have hA : a < l.records ∨ l.records + 2 * l.cols ≤ a := by
      unfold Layout.workspace at ha
      unfold Layout.records
      omega
    exact (haf a hA).trans (huFrame a (by unfold Layout.workspace at ha; omega))

theorem exec {W : ℕ} (l : Layout) (x : Data 45) (q : ℕ → Fin 24 → Color)
    (hr : RoutingRegisters l (x.comap routeBank)) (hc : RecordRegisters l (x.comap recordsBank))
    (hcolorEnd : l.colors + 24 * l.count ≤ l.masks) (hspace : l.masks + l.workspace ≤ l.table)
    (htableFit : Fits W (l.table + 6 ^ 24)) (hwidth : Fits W (2 ^ l.rows))
    (hkey : Fits W (2 ^ l.rows * l.cols)) (hcompare : 2 ^ l.rows * l.cols ≤ 2 ^ l.keyBits)
    (hkeyBits : Fits W l.keyBits)
    (hcolor : ∀ j < l.count, ∀ k : Fin 24, x.mem (l.colors + 24 * j + k.val) = (q j k).val)
    (htable : ∀ k < 6 ^ 24, x.mem (l.table + k) = orbitRoutingTable k)
    (hq : ∀ j < l.count, Reorders orbitTarget (q j)) :
    let records := stripRecords (stageMask l q)
    ∃ y : Data 45, ExecWithin W code x y l.cost ∧
      Block.HoldsList (y.regs (recordsBank (sortBank src))) (passes l.keyBits records) y.mem ∧
      (passes l.keyBits records).Perm records ∧ (passes l.keyBits records).Pairwise (· ≤ ·) ∧
      (∀ j < l.count, y.mem (l.masks + j) = orbitMaskWord (q j)) ∧
      ∀ a, a < l.masks ∨ l.masks + l.workspace ≤ a → y.mem a = x.mem a := by
  obtain ⟨y, hy, hm, hp, hs, _, hmask, hframe⟩ :=
    exec_with_location l x q hr hc hcolorEnd hspace htableFit hwidth hkey hcompare hkeyBits hcolor htable hq
  exact ⟨y, hy, hm, hp, hs, hmask, hframe⟩

/-- Route and sort every strip of a center stage within a quadratic charge.
The same mask-and-sort buffers can be reused between strips. -/
theorem stageCost_le (l : Layout) (hw : 0 < l.rows) (hwm : l.rows ≤ l.cols)
    (hlog : Nat.log 2 (l.cols + 1) + 1 ≤ 4 * l.rows)
    (hbits : l.keyBits = stripWordWidth l.cols l.rows) :
    (l.cols / l.rows + 1) * l.cost ≤ 1486 * l.cols ^ 2 := by
  let m := l.cols
  let w := l.rows
  have hm : 0 < m := hw.trans_le hwm
  have hstage := StripRecordsRAM.stageTime_le m w hw hwm hlog
  have hstrip : (m / w + 1) * w ≤ 2 * m := by
    have hdiv := Nat.div_mul_le_self m w
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hroute : (m / w + 1) * (187 * (w * m) + 2) ≤ 378 * m ^ 2 := by
    have hb : 187 * (w * m) + 2 ≤ 189 * w * m := by
      have h := Nat.le_mul_of_pos_right w hm
      rw [show 189 * w * m = 187 * (w * m) + 2 * (w * m) by ring]
      omega
    calc
      _ ≤ (m / w + 1) * (189 * w * m) := Nat.mul_le_mul_left _ hb
      _ = (189 * m) * ((m / w + 1) * w) := by ring
      _ ≤ (189 * m) * (2 * m) := Nat.mul_le_mul_left _ hstrip
      _ = _ := by ring
  unfold Layout.cost Layout.count
  rw [Nat.mul_add, hbits]
  dsimp [m, w] at hstage hroute
  omega

/-- Records with the same row mask form a consecutive block in the sorted array. -/
theorem sameMask_between (cols : ℕ) (records : List ℕ) (hsorted : records.Pairwise (· ≤ ·))
    {a b c : Fin records.length} (hab : a ≤ b) (hbc : b ≤ c)
    (h : records[a.val] / cols = records[c.val] / cols) :
    records[b.val] / cols = records[a.val] / cols := by
  have h₁ : records[a.val] / cols ≤ records[b.val] / cols :=
    Nat.div_le_div_right (hsorted.rel_get_of_le hab)
  have h₂ : records[b.val] / cols ≤ records[c.val] / cols :=
    Nat.div_le_div_right (hsorted.rel_get_of_le hbc)
  exact le_antisymm (h₂.trans_eq h.symm) h₁

/-- Reading the matching column and row bit from the returned records gives
exactly the stage's selective mask on the original color input. -/
theorem record_hits (l : Layout) (q : ℕ → Fin 24 → Color) (records : List ℕ)
    (hp : records.Perm (stripRecords (stageMask l q))) (i : Fin l.rows) (j : Fin l.cols) :
    stageMask l q i j = true ↔
      ∃ k ∈ records, k % l.cols = j.val ∧ (k / l.cols).testBit i.val = true := by
  have hcols (k : Fin l.cols) : stripRecord (stageMask l q) k % l.cols = k.val := stripRecord_column _ _
  have hrows (k : Fin l.cols) : (stripRecord (stageMask l q) k / l.cols).testBit i.val = stageMask l q i k := by
    rw [stripRecord_mask]
    exact Network.getLsbD_pack (fun r => stageMask l q r k) i
  constructor
  · intro hi
    refine ⟨stripRecord (stageMask l q) j, hp.mem_iff.mpr ?_, hcols j, (hrows j).trans hi⟩
    exact List.mem_map_of_mem (List.mem_finRange j)
  · rintro ⟨v, hv, hc, hi⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hv)
    have hk : k = j := Fin.ext ((hcols k).symm.trans hc)
    subst k
    exact (hrows j).symm.trans hi

end Rubik.Cube.Permnet61StripRAM
