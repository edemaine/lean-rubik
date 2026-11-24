module

public import Rubik.NetworkColor
public import Rubik.Asymptotics
public import CslibFrontier.Algorithms.WordRAM.RadixSort
import Mathlib.Tactic

/-! Word-RAM sorting of columns by their strip masks. -/

@[expose] public section

namespace Rubik

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.RadixSort

/-- The high part names the participating rows. The low part retains the
column index, so equal masks become contiguous without losing columns. -/
def stripRecord {w m : ℕ} (hit : Fin w → Fin m → Bool) (j : Fin m) : ℕ :=
  (Network.pack (fun i => hit i j)).toNat * m + j.val

def stripRecords {w m : ℕ} (hit : Fin w → Fin m → Bool) : List ℕ :=
  (List.finRange m).map (stripRecord hit)

theorem stripRecord_column {w m : ℕ} (hit : Fin w → Fin m → Bool) (j : Fin m) :
    stripRecord hit j % m = j.val := by
  simp [stripRecord, Nat.add_mod, Nat.mod_eq_of_lt j.isLt]

theorem stripRecord_mask {w m : ℕ} (hit : Fin w → Fin m → Bool) (j : Fin m) :
    stripRecord hit j / m = (Network.pack (fun i => hit i j)).toNat := by
  have hm := Nat.zero_lt_of_lt j.isLt
  rw [stripRecord, Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, zero_add]

/-- Mask equality is exactly the equivalence relation used to form rectangles. -/
theorem stripRecord_mask_eq {w m : ℕ} (hit : Fin w → Fin m → Bool) (j k : Fin m) :
    stripRecord hit j / m = stripRecord hit k / m ↔ ∀ i, hit i j = hit i k := by
  rw [stripRecord_mask, stripRecord_mask, BitVec.toNat_inj]
  constructor
  · intro h i
    have hh := congrArg (fun (x : BitVec w) => x.getLsbD i.val) h
    rwa [Network.getLsbD_pack, Network.getLsbD_pack] at hh
  · intro h
    exact congrArg Network.pack (funext h)

def stripWordWidth (m w : ℕ) : ℕ := w + layoutWidth m

def stripSortCost (m w : ℕ) : ℕ :=
  stripWordWidth m w * (22 * m + 15) + 29 * m + 20

private theorem stripRecords_inputFits {w m : ℕ} (hit : Fin w → Fin m → Bool) :
    InputFits (stripWordWidth m w) (stripRecords hit) := by
  have hbase := (layout_fits m).1
  have hm : Fits (layoutWidth m) m := hbase.of_le (by omega)
  refine ⟨?_, ?_⟩
  · simpa [stripRecords] using hm.mono (show layoutWidth m ≤ stripWordWidth m w by
      unfold stripWordWidth; omega)
  · intro k hk
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
    let p := (Network.pack (fun i => hit i j)).toNat
    have hp : p < 2 ^ w := (Network.pack (fun i => hit i j)).isLt
    rw [fits_iff, stripWordWidth, Nat.pow_add]
    calc
      p * m + j.val < (p + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left j.isLt _
      _ ≤ 2 ^ w * m := Nat.mul_le_mul_right _ hp
      _ < 2 ^ w * 2 ^ layoutWidth m := Nat.mul_lt_mul_of_pos_left hm (by positivity)

/-- For a strip of `w` rows and `m` columns, the verified native radix
program returns the records in mask order in `O(m * (w + log m))` instructions.
Its writes are confined to the four length-`m` arrays after the input header. -/
theorem sortStripColumns {w m : ℕ} (hit : Fin w → Fin m → Bool) :
    ∃ (y : Data 16) (records : List (ℕ × ℕ)) (steps : ℕ),
      Executes (stripWordWidth m w) program (State.init (stripRecords hit)) records.length steps ∧
      steps ≤ stripSortCost m w ∧
      Block.HoldsList (1 + 2 * m) (records.map Prod.fst) y.mem ∧
      (records.map Prod.fst).Pairwise (· < ·) ∧
      (∀ k, k ∈ records.map Prod.fst ↔ ∃ j : Fin m, stripRecord hit j = k) ∧
      Modifies (Block.mk 1 (4 * m)).footprint (Data.init (stripRecords hit) : Data 16).mem y.mem := by
  have hlen : (stripRecords hit).length = m := by simp [stripRecords]
  have hw : layoutWidth m ≤ stripWordWidth m w := by unfold stripWordWidth; omega
  obtain ⟨hfit, htwo⟩ := layout_fits m
  obtain ⟨y, records, steps, _, hexec, hsteps, hstored, _, _, horder, hkeys, _, hframe⟩ :=
    input_exec (stripRecords hit) (stripRecords_inputFits hit)
      (by rw [hlen]; exact hfit.mono hw) (htwo.mono hw)
  refine ⟨y, records, steps + 1, hexec, ?_, ?_, horder, ?_, ?_⟩
  · simp only [hlen, deduplicateTime] at hsteps
    unfold stripSortCost
    omega
  · simpa only [hlen] using hstored
  · intro k
    rw [hkeys, stripRecords, List.mem_map]
    simp
  · simpa only [hlen] using hframe

/-- The total radix-sorting charge for one stage is quadratic in the grid
side length when the maximum strip width is comparable to the word width. -/
theorem stageSortCost_le (m w : ℕ) (hw : 0 < w) (hwm : w ≤ m)
    (hlog : Nat.log 2 (m + 1) + 1 ≤ 4 * w) :
    (m / w + 1) * stripSortCost m w ≤ 1060 * m ^ 2 := by
  have hwidth : stripWordWidth m w ≤ 13 * w := by
    simp only [stripWordWidth, layoutWidth, logWidth]
    omega
  have hm : 1 ≤ m := by omega
  have hsort : stripSortCost m w ≤ 530 * w * m := by
    calc
      _ ≤ (13 * w) * (37 * m) + 49 * m := by
        unfold stripSortCost
        have h := Nat.mul_le_mul hwidth (show 22 * m + 15 ≤ 37 * m by omega)
        omega
      _ ≤ (13 * w) * (37 * m) + 49 * m * w := by
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right (49 * m) hw) _
      _ = _ := by ring
  have hstrip : (m / w + 1) * w ≤ 2 * m := by
    rw [Nat.add_mul, Nat.one_mul]
    have hd := Nat.div_mul_le_self m w
    omega
  calc
    _ ≤ (m / w + 1) * (530 * w * m) := Nat.mul_le_mul_left _ hsort
    _ = 530 * m * ((m / w + 1) * w) := by ring
    _ ≤ 530 * m * (2 * m) := Nat.mul_le_mul_left _ hstrip
    _ = _ := by ring

open Filter
open scoped Topology

/-- The width used in the move bound also gives the size needed by the
word-RAM loop and bounds its workspace. -/
theorem stripWidth_admissible_eventually :
    ∀ᶠ m : ℕ in atTop,
      let w := stripWidth ((m : ℝ) + 1)
      0 < w ∧ w ≤ m ∧ Nat.log 2 (m + 1) + 1 ≤ 4 * w ∧ w ≤ Nat.log2 (m + 1) := by
  have hsmall : ∀ᶠ x : ℝ in atTop, lg x / x < 1 / 2 :=
    (tendsto_order.mp
      (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero).2 _ (by norm_num)
  have hlarge : ∀ᶠ x : ℝ in atTop, 1 / 2 < (stripWidth x : ℝ) / lg x :=
    (tendsto_order.mp stripWidth_div_lg_tendsto).1 _ (by norm_num)
  have hshift : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro r
    filter_upwards [tendsto_atTop.mp tendsto_natCast_atTop_atTop r] with m hm
    linarith
  filter_upwards [hshift.eventually hsmall, hshift.eventually hlarge,
    hshift.eventually stripWidth_le_lg, hshift.eventually stripWidth_eventually_pos,
    eventually_ge_atTop (1 : ℕ)] with m hsm hlg hle hpos hm
  let x : ℝ := (m : ℝ) + 1
  let w := stripWidth x
  change 0 < w at hpos
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < x := by dsimp [x]; linarith
  have hx' : 1 < x := by dsimp [x]; linarith
  have hlog : 0 < lg x := Real.logb_pos (by norm_num) hx'
  have hwb : (w : ℝ) ≤ m := by
    have hb : lg x < 1 / 2 * x := (div_lt_iff₀ hx).mp hsm
    change (w : ℝ) ≤ lg x at hle
    dsimp [x] at hb
    linarith
  have hlow : 1 / 2 * lg x < (w : ℝ) := (lt_div_iff₀ hlog).mp hlg
  have hnatlog : (Nat.log 2 (m + 1) : ℝ) ≤ lg x := by
    rw [← Nat.log2_eq_log_two]
    simpa only [lg, x, Nat.cast_add, Nat.cast_one] using Real.log2_le_logb (m + 1)
  have hwp : (1 : ℝ) ≤ w := by exact_mod_cast (Nat.succ_le_of_lt hpos)
  have hcap : w ≤ Nat.log2 (m + 1) := by
    have he : ((m + 1 : ℕ) : ℝ) = x := by simp [x]
    have hb : (w : ℝ) ≤ lg ((m + 1 : ℕ) : ℝ) := by rwa [he]
    have hn := Nat.le_floor hb
    have hf : ⌊lg ((m + 1 : ℕ) : ℝ)⌋₊ = Nat.log2 (m + 1) :=
      (Real.natFloor_logb_natCast 2 (m + 1)).trans Nat.log2_eq_log_two.symm
    rwa [hf] at hn
  change 0 < w ∧ w ≤ m ∧ Nat.log 2 (m + 1) + 1 ≤ 4 * w ∧ w ≤ Nat.log2 (m + 1)
  exact ⟨hpos, by exact_mod_cast hwb, by
    exact_mod_cast (show (Nat.log 2 (m + 1) : ℝ) + 1 ≤ 4 * (w : ℝ) by linarith), hcap⟩

/-- The word-RAM sorting cost of all strips of one stage is linear in the
number of orbits for the same widths as the move-count proof. -/
theorem stageSortCost_eventually :
    ∀ᶠ m : ℕ in atTop,
      let w := stripWidth ((m : ℝ) + 1)
      (m / w + 1) * stripSortCost m w ≤ 1060 * m ^ 2 := by
  filter_upwards [stripWidth_admissible_eventually] with m hm
  exact stageSortCost_le _ _ hm.1 hm.2.1 hm.2.2.1

end Rubik
