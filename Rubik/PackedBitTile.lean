module

public import Rubik.PackedBitPerm
import Mathlib.Tactic

/-! Apply the same switch network to many bitmap rows at once. Each
layer's mask is repeated by doubling, so grouping rows is independent of
the number of lanes that the switches actually use. -/

@[expose] public section

namespace Rubik.PackedBitPerm

def join (lowWidth low high : Nat) : Nat :=
  low ||| (high <<< lowWidth)

private theorem testBit_join_left (width low high i : Nat) (hi : i < width) :
    (join width low high).testBit i = low.testBit i := by
  simp [join, Nat.testBit_shiftLeft, Nat.not_le_of_lt hi]

private theorem testBit_join_right (width low high i : Nat) (hi : width ≤ i)
    (loff : low.testBit i = false) : (join width low high).testBit i = high.testBit (i - width) := by
  simp [join, Nat.testBit_shiftLeft, hi, loff]

/-- Repeat a row word by doubling. The base word has at most the given width. -/
def tile (width : Nat) (count : Nat) (mask : Nat) : Nat :=
  if count = 0 then 0 else if count = 1 then mask else
    let half := count / 2
    let even := join (width * half) (tile width half mask) (tile width half mask)
    if count % 2 = 0 then even else join (width * (half + half)) even mask
termination_by count
decreasing_by omega

private theorem testBit_tile_join (w a b m low high : Nat)
    (hlo : ∀ i, low.testBit i = (decide (i < w * a) && m.testBit (i % w)))
    (hhi : ∀ i, high.testBit i = (decide (i < w * b) && m.testBit (i % w)))
    (i : Nat) :
    (join (w * a) low high).testBit i = (decide (i < w * (a + b)) && m.testBit (i % w)) := by
  rw [Nat.mul_add]
  by_cases h : i < w * a
  · have hh : i < w * a + w * b := by omega
    rw [testBit_join_left _ _ _ _ h, hlo]
    simp [h, hh]
  · have h' : w * a ≤ i := by omega
    have h0 : low.testBit i = false := by simp [hlo, h]
    rw [testBit_join_right _ _ _ _ h' h0, hhi, Nat.sub_mul_mod h']
    have he : i - w * a < w * b ↔ i < w * a + w * b := by omega
    simp only [he]

private theorem testBit_single (width mask : Nat) (bound : mask < 2 ^ width) (i : Nat) :
    mask.testBit i = (decide (i < width) && mask.testBit (i % width)) := by
  by_cases h : i < width
  · simp [h, Nat.mod_eq_of_lt h]
  · have hp : 2 ^ width ≤ (2 : Nat) ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [h, Nat.testBit_lt_two_pow (bound.trans_le hp)]

theorem testBit_tile (width count mask : Nat) (bound : mask < 2 ^ width) (i : Nat) :
    (tile width count mask).testBit i = (decide (i < width * count) && mask.testBit (i % width)) := by
  induction count using Nat.strong_induction_on generalizing i with
  | ind count ih =>
    rw [tile]
    by_cases h0 : count = 0
    · simp [h0]
    by_cases h1 : count = 1
    · simpa [h0, h1] using testBit_single width mask bound i
    let half := count / 2
    have hh : half < count := by dsimp [half]; omega
    have hpair (j : Nat) := testBit_tile_join width half half mask _ _
      (ih half hh) (ih half hh) j
    simp only [h0, h1, ite_false]
    change (if count % 2 = 0 then
      join (width * half) (tile width half mask) (tile width half mask) else _).testBit i = _
    split
    · have he : half + half = count := by dsimp [half]; omega
      simpa only [he] using hpair i
    · have he : half + half + 1 = count := by dsimp [half]; omega
      simpa only [he] using testBit_tile_join width (half + half) 1 mask _ _
        hpair (fun j => by simpa only [Nat.mul_one] using testBit_single width mask bound j) i

theorem tile_shift (width count mask d : Nat) :
    tile width count (mask <<< d) = tile width count mask <<< d := by
  induction count using Nat.strong_induction_on with
  | ind count ih =>
    rw [tile, tile]
    by_cases h0 : count = 0
    · simp [h0]
    by_cases h1 : count = 1
    · simp [h1]
    have hh : count / 2 < count := by omega
    simp only [h0, h1, ite_false, ih _ hh]
    split <;> simp [join, Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.add_comm d]

def Layer.tile (layer : Layer) (width count : Nat) : Layer :=
  ⟨layer.distance, PackedBitPerm.tile width count layer.lower⟩

private theorem lower_lt (s : Layer) (width : Nat) (h : s.within width) :
    s.lower < 2 ^ width := by
  have he : s.lower ≤ s.lower <<< s.distance := by
    rw [Nat.shiftLeft_eq]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact he.trans_lt h

theorem Layer.tile_valid (s : Layer) (width count : Nat) (h : s.valid) (hw : s.within width) :
    (s.tile width count).valid := by
  unfold Layer.valid Layer.tile
  dsimp only
  rw [← tile_shift]
  apply Nat.eq_of_testBit_eq
  intro i
  have hz := congrArg (fun x => Nat.testBit x (i % width)) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at hz
  simp only [Nat.testBit_and, Nat.zero_testBit, testBit_tile _ _ _ (lower_lt s width hw),
    testBit_tile _ _ _ hw]
  by_cases hi : i < width * count
  · simp only [hi, decide_true, Bool.true_and, hz]
  · simp only [hi, decide_false, Bool.false_and]

private theorem source_eq_upper (s : Layer) (i : Nat) :
    s.source i = if s.lower.testBit i then i + s.distance
      else if (s.lower <<< s.distance).testBit i then i - s.distance else i := by
  simp only [Layer.source, Nat.testBit_shiftLeft]

theorem Layer.tile_source (s : Layer) (width count row column : Nat)
    (hw : s.within width) (hr : row < count) (hc : column < width) :
    (s.tile width count).source (width * row + column) = width * row + s.source column := by
  let i := width * row + column
  have hi : i < width * count := by
    have hle := Nat.mul_le_mul_left width (Nat.succ_le_of_lt hr)
    rw [Nat.mul_succ] at hle
    dsimp [i]
    omega
  have hmod : i % width = column := by
    dsimp [i]
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  rw [source_eq_upper, source_eq_upper]
  change (if (PackedBitPerm.tile width count s.lower).testBit i then i + s.distance
    else if (PackedBitPerm.tile width count s.lower <<< s.distance).testBit i then i - s.distance else i) = _
  rw [← tile_shift, testBit_tile _ _ _ hw, testBit_tile _ _ _ (lower_lt s width hw)]
  simp only [hi, hmod, decide_true, Bool.true_and]
  split
  · simp [i, Nat.add_assoc]
  · split
    · rename_i hp
      have hh : s.distance ≤ column := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hp
        exact of_decide_eq_true hp.1
      dsimp [i]
      omega
    · rfl

/-- Apply checked switches to all row packets in a packed block. -/
def applyTiled (width count : Nat) (ss : List Layer) (bits : Nat) : Nat :=
  apply (ss.map fun s => s.tile width count) bits

theorem testBit_applyTiled (width count : Nat) (ss : List Layer)
    (hv : ∀ s ∈ ss, s.valid) (hw : ∀ s ∈ ss, s.within width)
    (bits row column : Nat) (hr : row < count) (hc : column < width) :
    (applyTiled width count ss bits).testBit (width * row + column) =
      (apply ss (bits >>> (width * row))).testBit column := by
  induction ss generalizing column with
  | nil => simp [applyTiled, apply, Nat.testBit_shiftRight]
  | cons s ss ih =>
    simp only [applyTiled, List.map_cons, apply]
    rw [(s.tile width count).testBit_apply (s.tile_valid width count (hv s List.mem_cons_self)
      (hw s List.mem_cons_self)), s.tile_source width count row column (hw s List.mem_cons_self) hr hc,
      s.testBit_apply (hv s List.mem_cons_self)]
    exact ih (fun t ht => hv t (List.mem_cons_of_mem _ ht)) (fun t ht => hw t (List.mem_cons_of_mem _ ht))
      _ (s.source_lt (hw s List.mem_cons_self) hc)

end Rubik.PackedBitPerm
