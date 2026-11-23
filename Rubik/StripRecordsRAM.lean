module

public import Rubik.StripMaskRAM
public import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Produce and sort all packed column records of one stage in a strip. -/

@[expose] public section

namespace Rubik.StripRecordsRAM

open Cslib.WordRAM
open StripMaskRAM (row limit base stride stage one packed addr bit)

def bank (r : Fin 9) : Fin 12 := Fin.castLE (by decide) r

abbrev column : Fin 12 := 9
abbrev input : Fin 12 := 10
abbrev output : Fin 12 := 11

abbrev packRow : Fin 12 := bank row
abbrev packBase : Fin 12 := bank base
abbrev packValue : Fin 12 := bank packed
abbrev scratch : Fin 12 := bank addr
abbrev record : Fin 12 := bank bit
abbrev columns : Fin 12 := bank stride
abbrev constOne : Fin 12 := bank one

private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

def init : Code .standard 12 := ram[
  packBase ← input + column;
  packRow ← #0;
  packValue ← #0 ]

def save : Code .standard 12 := ram[
  record ← packValue * columns;
  record ← record + column;
  scratch ← output + column;
  *scratch ← record;
  column ← column + constOne ]

def step : Code .standard 12 := .seq init (.seq (StripMaskRAM.code.rename bank) save)

def code : Code .standard 12 := .loop (.lt column columns) step

def prepareTime (rows cols : ℕ) : ℕ := (10 * rows + 12) * cols + 2

def hit {rows cols : ℕ} (mem : ℕ → ℕ) (start t : ℕ) (i : Fin rows) (j : Fin cols) : Bool :=
  (mem (start + j.val + i.val * cols)).testBit t

private theorem bank_ne_of_ge (r : Fin 9) {k : Fin 12} (hk : 9 ≤ k.val) : bank r ≠ k := by
  intro h
  have he := congrArg Fin.val h
  change r.val = k.val at he
  omega

private theorem address_lt {rows cols i j : ℕ} (hi : i < rows) (hj : j < cols) :
    j + i * cols < rows * cols := by
  calc
    _ < (i + 1) * cols := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hi

/-- Read the row-major orbit masks and write one combined mask and column
index per column. The input interval is below the output buffer. -/
theorem exec {W rows cols start dest t : ℕ} (x : Data 12)
    (hc : x.regs column = 0) (hi : x.regs input = start) (ho : x.regs output = dest)
    (hl : x.regs (bank limit) = rows) (hs : x.regs columns = cols)
    (ht : x.regs (bank stage) = t) (h1 : x.regs constOne = 1)
    (habove : start + rows * cols ≤ dest)
    (hind : Fits W (start + (rows + 1) * cols)) (hout : Fits W (dest + cols))
    (hwidth : Fits W (2 ^ rows)) (hkey : Fits W (2 ^ rows * cols))
    (hdata : ∀ a, start ≤ a → a < start + rows * cols → Fits W (x.mem a)) :
    ∃ y : Data 12, ExecWithin W code x y (prepareTime rows cols) ∧
      (∀ j : Fin cols, y.mem (dest + j.val) = stripRecord (hit (rows := rows) x.mem start t) j) ∧
      ∀ a, a < dest ∨ dest + cols ≤ a → y.mem a = x.mem a := by
  let P (j : ℕ) (y : Data 12) : Prop :=
    y.regs columns = cols ∧ y.regs input = start ∧ y.regs output = dest ∧
    y.regs (bank limit) = rows ∧ y.regs (bank stage) = t ∧ y.regs constOne = 1 ∧
    (∀ k : Fin cols, k.val < j → y.mem (dest + k.val) = stripRecord (hit (rows := rows) x.mem start t) k) ∧
    ∀ a, a < dest ∨ dest + j ≤ a → y.mem a = x.mem a
  have hbody (y : Data 12) (hy : P (y.regs column) y) (hyj : y.regs column < cols) :
      ∃ z, ExecWithin W step y z (10 * rows + 10) ∧ P (y.regs column + 1) z ∧
        z.regs column = y.regs column + 1 := by
    obtain ⟨hys, hyi, hyo, hyl, hyt, hy1, hyp, hyf⟩ := hy
    let j := y.regs column
    let col : Fin cols := ⟨j, hyj⟩
    let startCol := start + j
    let v := ((y.set packBase startCol).set packRow 0).set packValue 0
    have hCol : Fits W (startCol + rows * cols) := hind.of_le (by
      simp only [Nat.add_mul, Nat.one_mul, startCol]
      omega)
    have hbase : Fits W startCol := hCol.of_le (Nat.le_add_right _ _)
    have hzero : Fits W 0 := hwidth.of_le (Nat.zero_le _)
    have hv : ExecWithin W init y v 3 := by
      unfold init
      ram_eval [v, j, startCol, hyi, hbase, hzero]
    have hread (i : ℕ) (hii : i < rows) : v.mem (startCol + i * cols) = x.mem (startCol + i * cols) :=
      hyf _ (Or.inl (by have := address_lt hii hyj; dsimp [startCol]; omega))
    have hfits (i : ℕ) (hii : i < rows) : Fits W ((v.comap bank).mem (startCol + i * cols)) := by
      change Fits W (v.mem (startCol + i * cols))
      rw [hread i hii]
      exact hdata _ (by dsimp [startCol]; omega) (by have := address_lt hii hyj; dsimp [startCol]; omega)
    have hlim : (v.comap bank).regs limit = rows := by simpa +decide [v, Data.comap, bank] using hyl
    have hstride : (v.comap bank).regs stride = cols := by simpa +decide [v, Data.comap, bank] using hys
    have hstage : (v.comap bank).regs stage = t := by simpa +decide [v, Data.comap, bank] using hyt
    have hone : (v.comap bank).regs one = 1 := by simpa +decide [v, Data.comap, bank] using hy1
    obtain ⟨u, hu, hw, hframe⟩ := ExecWithin.rename_post bank_injective
      (StripMaskRAM.exec_with_frame (v.comap bank)
        (by simp +decide [v, Data.comap, bank]) hlim
        (by simp +decide [v, Data.comap, bank]) hstride hstage hone
        (by simp +decide [v, Data.comap, bank]) hCol hwidth hfits)
    obtain ⟨hum, hup, hul, hus, hut, hu1⟩ := hw
    change u.mem = y.mem at hum
    have hui : u.regs input = start := (hframe input (fun r => bank_ne_of_ge r (by decide))).trans
      (by simpa +decide [v, bank] using hyi)
    have huo : u.regs output = dest := (hframe output (fun r => bank_ne_of_ge r (by decide))).trans
      (by simpa +decide [v, bank] using hyo)
    have huj : u.regs column = j := (hframe column (fun r => bank_ne_of_ge r (by decide))).trans
      (by simp +decide [v, bank, j])
    let mask := Network.pack (fun i : Fin rows => hit (rows := rows) x.mem start t i col)
    have hup' : u.regs packValue = mask.toNat := by
      change _ = _ at hup
      have he : (fun i : Fin rows => ((v.comap bank).mem (startCol + i.val * cols)).testBit t) =
          fun i => hit (rows := rows) x.mem start t i col := by
        funext i
        exact congrArg (fun a : ℕ => a.testBit t) (hread i.val i.isLt)
      rw [he] at hup
      exact hup
    let scaled := mask.toNat * cols
    let key := scaled + j
    have hscaled : Fits W scaled := hkey.of_le (Nat.mul_le_mul_right _ mask.isLt.le)
    have hrecord : Fits W key := hkey.of_le (by
      have hlt : key < (mask.toNat + 1) * cols := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left hyj _
      exact hlt.le.trans (Nat.mul_le_mul_right _ mask.isLt))
    have hdest : Fits W (dest + j) := hout.of_le (by omega)
    have hnext : Fits W (j + 1) := hout.of_le (by omega)
    let z := ((u.set record scaled).set record key).set scratch (dest + j)
      |>.write (dest + j) key |>.set column (j + 1)
    change u.regs columns = cols at hus
    change u.regs constOne = 1 at hu1
    have hz : ExecWithin W save u z 5 := by
      unfold save
      ram_eval [z, j, key, scaled, hup', hus, hu1, huj, huo, hscaled, hrecord, hdest, hnext]
    have hzm : z.mem = Function.update u.mem (dest + j) key := rfl
    have hstep : ExecWithin W step y z (10 * rows + 10) := by
      rw [show 10 * rows + 10 = 3 + ((10 * rows + 2) + 5) by omega]
      exact hv.seq (hu.seq hz)
    refine ⟨z, hstep, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa +decide [z, bank] using hus
    · simpa +decide [z, bank] using hui
    · simpa +decide [z, bank] using huo
    · simpa +decide [z, bank, Data.comap] using hul
    · simpa +decide [z, bank, Data.comap] using hut
    · simpa +decide [z, bank] using hu1
    · intro k hk
      rw [hzm, hum]
      by_cases hkj : k.val = j
      · have he : k = col := Fin.ext hkj
        subst k
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega : dest + k.val ≠ dest + j)]
        exact hyp k (by omega)
    · intro a ha
      rw [hzm, Function.update_of_ne (by omega : a ≠ dest + j), hum]
      exact hyf a (by omega)
    · simp +decide [z, j]
  have hinit : P (x.regs column) x := ⟨hs, hi, ho, hl, ht, h1, by simp [hc], fun a _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count P (fun _ h => h.1) hbody (by omega) hinit
  exact ⟨y, by simpa [code, prepareTime, hc, Nat.mul_comm] using he,
    fun j => hy.2.2.2.2.2.2.1 j j.isLt, hy.2.2.2.2.2.2.2⟩

namespace Sorted

open Cslib.Algorithms.WordRAM.RadixSort (len src dst bits timeBound passes)

def prepareBank (r : Fin 12) : Fin 28 := Fin.castLE (by decide) r

def sortBank (r : Fin 16) : Fin 28 := Fin.natAdd 12 r

private theorem prepareBank_injective : Function.Injective prepareBank := Fin.castLE_injective (by decide)

private theorem sortBank_injective : Function.Injective sortBank := by
  intro i j he
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

private theorem prepareBank_ne_sortBank (r : Fin 12) (s : Fin 16) : prepareBank r ≠ sortBank s := by
  intro h
  have he := congrArg Fin.val h
  change r.val = 12 + s.val at he
  omega

def code : Code .standard 28 := .seq
  (StripRecordsRAM.code.rename prepareBank)
  (Cslib.Algorithms.WordRAM.RadixSort.code.rename sortBank)

/-- Build and radix-sort the records in the same machine execution. Two
length-`cols` arrays suffice, and the row-major orbit masks remain unchanged. -/
theorem exec {W rows cols start dest t keyBits : ℕ} (x : Data 28)
    (hc : x.regs (prepareBank column) = 0) (hi : x.regs (prepareBank input) = start)
    (ho : x.regs (prepareBank output) = dest)
    (hl : x.regs (prepareBank (bank limit)) = rows) (hs : x.regs (prepareBank columns) = cols)
    (ht : x.regs (prepareBank (bank stage)) = t) (h1 : x.regs (prepareBank constOne) = 1)
    (hsortLen : x.regs (sortBank len) = cols) (hsrc : x.regs (sortBank src) = dest)
    (hdst : x.regs (sortBank dst) = dest + cols) (hbits : x.regs (sortBank bits) = keyBits)
    (habove : start + rows * cols ≤ dest)
    (hind : Fits W (start + (rows + 1) * cols)) (hout : Fits W (dest + 2 * cols))
    (hwidth : Fits W (2 ^ rows)) (hkey : Fits W (2 ^ rows * cols))
    (hkeyBits : 2 ^ rows * cols ≤ 2 ^ keyBits) (hbfit : Fits W keyBits) (htwo : Fits W 2)
    (hdata : ∀ a, start ≤ a → a < start + rows * cols → Fits W (x.mem a)) :
    let records := stripRecords (hit (rows := rows) (cols := cols) x.mem start t)
    ∃ y : Data 28, ExecWithin W code x y (prepareTime rows cols + timeBound cols keyBits) ∧
      Block.HoldsList (y.regs (sortBank src)) (passes keyBits records) y.mem ∧
      (passes keyBits records).Perm records ∧ (passes keyBits records).Pairwise (· ≤ ·) ∧
      (y.regs (sortBank src) = dest ∨ y.regs (sortBank src) = dest + cols) ∧
      Modifies (Block.mk dest (2 * cols)).footprint x.mem y.mem := by
  let h := hit (rows := rows) (cols := cols) x.mem start t
  let records := stripRecords h
  have hlen : records.length = cols := by simp [records, stripRecords]
  have hrec (n : ℕ) (hn : n ∈ records) : n < 2 ^ rows * cols := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
    let p := (Network.pack (fun j => h j i)).toNat
    change p * cols + i.val < _
    have hp : p < 2 ^ rows := (Network.pack (fun j => h j i)).isLt
    calc
      _ < (p + 1) * cols := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left i.isLt _
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  obtain ⟨a, ha, ⟨ham, haf⟩, hframe⟩ := ExecWithin.rename_post prepareBank_injective
    (StripRecordsRAM.exec (x.comap prepareBank) hc hi ho hl hs ht h1 habove hind
      (hout.of_le (by omega)) hwidth hkey hdata)
  have hreg (s : Fin 16) : a.regs (sortBank s) = x.regs (sortBank s) :=
    hframe _ (fun r => prepareBank_ne_sortBank r s)
  have hmem : Block.HoldsList dest records (a.comap sortBank).mem := by
    intro i
    have hii : i.val < records.length := i.isLt
    let j : Fin cols := ⟨i.val, by rwa [← hlen]⟩
    change a.mem (dest + j.val) = records[i.val]
    have hj := ham j
    change a.mem (dest + j.val) = stripRecord h j at hj
    rw [hj]
    simp [records, stripRecords, j]
  obtain ⟨y, hy, hyQ, _⟩ := ExecWithin.rename_post sortBank_injective
    (Cslib.Algorithms.WordRAM.RadixSort.exec records (a.comap sortBank)
      ((hreg len).trans (hsortLen.trans hlen.symm)) ((hreg src).trans hsrc)
      ((hreg dst).trans (hdst.trans (by rw [hlen]))) ((hreg bits).trans hbits) hmem
      (fun n hn => (hrec n hn).trans_le hkeyBits) (fun n hn => hkey.of_le (hrec n hn).le)
      (by simpa only [hlen] using hout) hbfit htwo)
  obtain ⟨hym, hyp, hys, hySrc, hyf⟩ := hyQ
  simp only [hlen] at hySrc hyf hy
  refine ⟨y, ha.seq hy, hym, hyp, hys, hySrc, ?_⟩
  intro k hk
  exact (hyf k hk).trans (haf k (by
    have hp : ¬ (dest ≤ k ∧ k < dest + 2 * cols) := by
      simpa [Block.mem_footprint, Block.Owns] using hk
    omega))

end Sorted

/-- Charge one radix pass sequence for each strip of a center stage. The
matrix size is `m²`, and the last partial strip is charged at full width. -/
theorem stageTime_le (m w : ℕ) (hw : 0 < w) (hwm : w ≤ m)
    (hlog : Nat.log 2 (m + 1) + 1 ≤ 4 * w) :
    (m / w + 1) * (prepareTime w m +
      Cslib.Algorithms.WordRAM.RadixSort.timeBound m (stripWordWidth m w)) ≤ 1108 * m ^ 2 := by
  have hm : 0 < m := hw.trans_le hwm
  have hc : prepareTime w m ≤ 24 * w * m := by
    unfold prepareTime
    have h₁ := Nat.mul_le_mul_right m (show 10 * w + 12 ≤ 22 * w by omega)
    have h₂ : 2 ≤ (2 * w) * m := Nat.le_mul_of_pos_right _ hm |>.trans' (by omega)
    rw [show 24 * w * m = 22 * w * m + 2 * w * m by ring]
    omega
  have hstrips : (m / w + 1) * w ≤ 2 * m := by
    rw [Nat.add_mul, Nat.one_mul]
    have hd := Nat.div_mul_le_self m w
    omega
  have hprepare : (m / w + 1) * prepareTime w m ≤ 48 * m ^ 2 := by
    calc
      _ ≤ (m / w + 1) * (24 * w * m) := Nat.mul_le_mul_left _ hc
      _ = (24 * m) * ((m / w + 1) * w) := by ring
      _ ≤ (24 * m) * (2 * m) := Nat.mul_le_mul_left _ hstrips
      _ = _ := by ring
  have hsort : Cslib.Algorithms.WordRAM.RadixSort.timeBound m (stripWordWidth m w) ≤
      stripSortCost m w := by
    unfold Cslib.Algorithms.WordRAM.RadixSort.timeBound stripSortCost
    omega
  rw [Nat.mul_add]
  have hs := (Nat.mul_le_mul_left (m / w + 1) hsort).trans (stageSortCost_le m w hw hwm hlog)
  omega

end Rubik.StripRecordsRAM
