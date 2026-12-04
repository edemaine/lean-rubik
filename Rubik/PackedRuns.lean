module

public import Rubik.PackedFieldPerm
public import Rubik.PackedPlaneCounts
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! A link bit connects its lane with the preceding lane. A doubling scan
can fill attributes from run starts and count each run in parallel. -/

@[expose] public section

namespace Rubik.Network

open PackedDigits Finset

/-- There are at least `distance` consecutive links ending at this lane. -/
def connectedBack (links distance lane : Nat) : Prop :=
  distance ≤ lane ∧ ∀ offset < distance, links.testBit (lane - offset) = true

private theorem connectedBack_split (links a b lane : Nat) :
    connectedBack links (a + b) lane ↔
      connectedBack links a lane ∧ connectedBack links b (lane - a) := by
  unfold connectedBack
  constructor
  · rintro ⟨bound, all⟩
    refine ⟨⟨by omega, fun j hj => all j (by omega)⟩, by omega, fun j hj => ?_⟩
    rw [Nat.sub_sub]
    exact all (a + j) (by omega)
  · rintro ⟨⟨ha, left⟩, hb, right⟩
    refine ⟨by omega, fun j hj => ?_⟩
    by_cases before : j < a
    · exact left j before
    · have take := right (j - a) (by omega)
      simpa only [Nat.sub_sub, Nat.add_sub_of_le (Nat.le_of_not_gt before)] using take

/-- Advance the link mask from a span of `2 ^ depth` to twice that span. -/
def doubleLinks (depth : Nat) (bits : Nat) : Nat :=
  bits &&& (bits <<< (2 ^ depth))

/-- Shift packed values along a link bitmap. -/
def alongLinks (depth links data : Nat) : Nat :=
  links &&& (data <<< (2 ^ depth))

theorem alongLinks_testBit (depth links data lane : Nat) :
    (alongLinks depth links data).testBit lane =
      (links.testBit lane && decide (2 ^ depth ≤ lane) && data.testBit (lane - 2 ^ depth)) := by
  simp only [alongLinks, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_assoc]

private theorem firstLink (links i : Nat) :
    (links ^^^ (links &&& 1)).testBit i = true ↔ connectedBack links 1 i := by
  have one : (1 : Nat).testBit i = decide (0 = i) := by
    change ((2 : Nat) ^ 0).testBit i = _
    exact Nat.testBit_two_pow
  simp only [connectedBack, Nat.testBit_xor, Nat.testBit_and, one]
  cases i with
  | zero => simp
  | succ i => simp

private theorem doubleLinks_connected {base bits depth : Nat}
    (h : ∀ lane, bits.testBit lane = true ↔ connectedBack base (2 ^ depth) lane)
    (lane : Nat) :
    (doubleLinks depth bits).testBit lane = true ↔ connectedBack base (2 ^ (depth + 1)) lane := by
  simp only [doubleLinks, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, h, pow_succ, Nat.mul_two, connectedBack_split]
  exact ⟨fun p => ⟨p.1, p.2.2⟩, fun p => ⟨p.1, p.1.1, p.2⟩⟩

/-- Spread a bit from its row to the following rows in the same run. -/
def fillRun (depth links src : Nat) : Nat :=
  let rec loop : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, data => data
    | fuel + 1, step, current, data =>
      forceNat (doubleLinks step current) fun next =>
        forceNat (data ||| alongLinks step current data) fun data =>
          loop fuel (step + 1) next data
  loop depth 0 (links ^^^ (links &&& 1)) src

def runReaches (links src span lane : Nat) : Prop :=
  ∃ d < span, connectedBack links d lane ∧ src.testBit (lane - d) = true

private theorem double_reaches (links src depth lane : Nat) :
    runReaches links src (2 ^ (depth + 1)) lane ↔
      runReaches links src (2 ^ depth) lane ∨
        (connectedBack links (2 ^ depth) lane ∧
          runReaches links src (2 ^ depth) (lane - 2 ^ depth)) := by
  rw [pow_succ, Nat.mul_two]
  constructor
  · rintro ⟨d, hd, joined, bit⟩
    by_cases low : d < 2 ^ depth
    · exact Or.inl ⟨d, low, joined, bit⟩
    · have he : 2 ^ depth + (d - 2 ^ depth) = d := by omega
      have step := (connectedBack_split links (2 ^ depth) (d - 2 ^ depth) lane).mp
        (by rw [he]; exact joined)
      refine Or.inr ⟨step.1, d - 2 ^ depth, by omega, step.2, ?_⟩
      simpa only [Nat.sub_sub, he] using bit
  · rintro (⟨d, hd, joined, bit⟩ | ⟨main, d, hd, joined, bit⟩)
    · exact ⟨d, by omega, joined, bit⟩
    · exact ⟨2 ^ depth + d, by omega,
        (connectedBack_split _ _ _ _).mpr ⟨main, joined⟩, by simpa only [Nat.sub_sub] using bit⟩

theorem fillRun_testBit (depth links src lane : Nat) :
    (fillRun depth links src).testBit lane = true ↔ runReaches links src (2 ^ depth) lane := by
  have loop (fuel step current data : Nat)
      (hlink : ∀ i, current.testBit i = true ↔ connectedBack links (2 ^ step) i)
      (hdata : ∀ i, data.testBit i = true ↔ runReaches links src (2 ^ step) i) :
      (fillRun.loop fuel step current data).testBit lane = true ↔
        runReaches links src (2 ^ (step + fuel)) lane := by
    induction fuel generalizing step current data with
    | zero => simpa only [fillRun.loop, Nat.add_zero] using hdata lane
    | succ fuel ih =>
      simp only [fillRun.loop, forceNat_eq]
      rw [ih (step + 1) (doubleLinks step current) (data ||| alongLinks step current data)
        (doubleLinks_connected hlink)]
      · rw [show step + 1 + fuel = step + (fuel + 1) by omega]
      · intro i
        rw [Nat.testBit_or, Bool.or_eq_true, alongLinks_testBit, double_reaches]
        simp only [Bool.and_eq_true, decide_eq_true_eq, hlink, hdata]
        exact or_congr Iff.rfl ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.1.1⟩, h.2⟩⟩
  unfold fillRun
  rw [loop depth 0]
  · rw [Nat.zero_add]
  · intro i
    simpa only [pow_zero] using firstLink links i
  · intro i
    simp [runReaches, connectedBack]

/-- Mark the rows connected to the row exactly `distance` places back. -/
def boundedLinks (width links : Nat) : Nat → Nat
  | 0 => (1 <<< width) - 1
  | distance + 1 => boundedLinks width links distance &&&
      ((links ^^^ (links &&& 1)) <<< distance)

theorem boundedLinks_testBit (width links distance lane : Nat) :
    (boundedLinks width links distance).testBit lane = true ↔
      lane < width ∧ connectedBack links distance lane := by
  induction distance with
  | zero =>
    simp [boundedLinks, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, connectedBack]
  | succ d ih =>
    simp only [boundedLinks, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, ih, firstLink, connectedBack_split]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h =>
      ⟨⟨h.1, h.2.1⟩, h.2.1.1, h.2.2⟩⟩

/-- Length of the run through its current row, truncated at `limit`. -/
def runLengthPlanes (width links limit : Nat) : List Nat :=
  let rec loop : Nat → Nat → Nat → List Nat
    | 0, _, _ => []
    | n + 1, distance, current =>
      forceNat (current &&& ((links ^^^ (links &&& 1)) <<< distance)) fun next =>
        incrementPlanes current (loop n (distance + 1) next)
  loop limit 0 ((1 <<< width) - 1)

open Classical in
theorem runLengthPlanes_count (width links limit lane : Nat) :
    planeCount lane (runLengthPlanes width links limit) =
      ((List.range limit).map fun d => if lane < width ∧ connectedBack links d lane then 1 else 0).sum := by
  classical
  have loop (n d : Nat) :
      planeCount lane (runLengthPlanes.loop links n d (boundedLinks width links d)) =
        ((List.range n).map fun k => if lane < width ∧ connectedBack links (d + k) lane
          then 1 else 0).sum := by
    induction n generalizing d with
    | zero => rfl
    | succ n ih =>
      have next : boundedLinks width links d &&& ((links ^^^ (links &&& 1)) <<< d) =
          boundedLinks width links (d + 1) := rfl
      rw [runLengthPlanes.loop, forceNat_eq, planeCount_incrementPlanes, next, ih]
      have tail :
          ((List.range n).map fun k =>
            if lane < width ∧ connectedBack links (d + 1 + k) lane then 1 else 0).sum =
          ((List.range n).map fun k =>
            if lane < width ∧ connectedBack links (d + k.succ) lane then 1 else 0).sum := by
        congr 1
        apply List.map_congr_left
        intro k _
        rw [show d + 1 + k = d + k.succ by omega]
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons,
        Nat.add_zero, Function.comp_def]
      rw [tail]
      have bit : (boundedLinks width links d).testBit lane =
          decide (lane < width ∧ connectedBack links d lane) := by
        apply Bool.eq_iff_iff.mpr
        rw [boundedLinks_testBit, decide_eq_true_eq]
      rw [bit]
      split <;> rename_i h <;> simp [h]
  simpa only [runLengthPlanes, boundedLinks, Nat.shiftLeft_zero, Nat.zero_add] using loop limit 0

/-- In sorted data, the interval between two equal keys lies in one run. -/
theorem connectedBack_iff_key {width links : Nat} {key : Nat → Nat}
    (sorted : ∀ i j, i ≤ j → j < width → key i ≤ key j)
    (adjacent : ∀ j < width, 0 < j → (links.testBit j = true ↔ key (j - 1) = key j))
    {lane distance : Nat} (hlane : lane < width) (hd : distance ≤ lane) :
    connectedBack links distance lane ↔ key (lane - distance) = key lane := by
  constructor
  · intro connected
    induction distance with
    | zero => rfl
    | succ d ih =>
      have parts := (connectedBack_split links d 1 lane).mp connected
      have prev := (adjacent (lane - d) (by omega) (by omega)).mp (parts.2.2 0 (by decide))
      rw [Nat.sub_succ]
      exact prev.trans (ih (by omega) parts.1)
  · intro eq
    refine ⟨hd, fun offset ho => (adjacent (lane - offset) (by omega) (by omega)).mpr ?_⟩
    have left := sorted (lane - distance) (lane - offset - 1) (by omega) (by omega)
    have right := sorted (lane - offset) lane (by omega) hlane
    rw [eq] at left
    exact Nat.le_antisymm (sorted (lane - offset - 1) (lane - offset) (by omega) (by omega))
      (right.trans left)

/-- The backward offsets at the end of a run enumerate all copies of its
key in a sorted table. -/
def runEndEquiv {width links : Nat} {key : Nat → Nat}
    (sorted : ∀ i j, i ≤ j → j < width → key i ≤ key j)
    (adjacent : ∀ j < width, 0 < j → (links.testBit j = true ↔ key (j - 1) = key j))
    (lane : Fin width) (last : lane.val + 1 < width → links.testBit (lane.val + 1) = false) :
    {j : Fin width // key j.val = key lane.val} ≃
      {d : Fin (lane.val + 1) // connectedBack links d.val lane.val} := by
  have before (j : Fin width) (h : key j.val = key lane.val) : j.val ≤ lane.val := by
    by_contra! late
    have bound : lane.val + 1 < width := lt_of_le_of_lt late j.isLt
    have eq : key lane.val = key (lane.val + 1) :=
      Nat.le_antisymm (sorted lane.val (lane.val + 1) (by omega) bound)
        (h ▸ sorted (lane.val + 1) j.val late j.isLt)
    have yes := (adjacent _ bound (by omega)).mpr (by simpa using eq)
    rw [last bound] at yes
    exact Bool.noConfusion yes
  refine {
    toFun := fun j => ⟨⟨lane.val - j.val.val, by omega⟩,
      (connectedBack_iff_key sorted adjacent lane.isLt (by omega)).mpr (by
        rw [Nat.sub_sub_self (before j.val j.property)]; exact j.property)⟩
    invFun := fun d => ⟨⟨lane.val - d.val.val, by have := lane.isLt; omega⟩,
      (connectedBack_iff_key sorted adjacent lane.isLt (Nat.le_of_lt_succ d.val.isLt)).mp d.property⟩
    left_inv := fun j => Subtype.ext (Fin.ext (Nat.sub_sub_self (before j.val j.property)))
    right_inv := fun d => Subtype.ext (Fin.ext (Nat.sub_sub_self (Nat.le_of_lt_succ d.val.isLt)))
  }

/-- If each run is covered by its header, filling copies the header's value
to every row with that key. -/
theorem fillRun_key {width links : Nat} {key : Nat → Nat}
    (sorted : ∀ i j, i ≤ j → j < width → key i ≤ key j)
    (adjacent : ∀ j < width, 0 < j → (links.testBit j = true ↔ key (j - 1) = key j))
    (depth headers data lane : Nat) (inBounds : lane < width)
    (covered : (fillRun depth links headers).testBit lane = true)
    (value : Nat → Bool)
    (source : ∀ j < width, data.testBit j = (headers.testBit j && value (key j))) :
    (fillRun depth links data).testBit lane = value (key lane) := by
  apply Bool.eq_iff_iff.mpr
  rw [fillRun_testBit]
  have eq (d : Nat) (h : connectedBack links d lane) : key (lane - d) = key lane :=
    (connectedBack_iff_key sorted adjacent inBounds h.1).mp h
  constructor
  · rintro ⟨d, _, joined, accepted⟩
    rw [source _ (lt_of_le_of_lt (Nat.sub_le _ _) inBounds), eq _ joined, Bool.and_eq_true] at accepted
    exact accepted.2
  · intro yes
    obtain ⟨d, hd, joined, marked⟩ := (fillRun_testBit depth links headers lane).mp covered
    exact ⟨d, hd, joined, by
      rw [source _ (lt_of_le_of_lt (Nat.sub_le _ _) inBounds), eq _ joined, marked, yes]
      rfl⟩

/-- If the scanner covers the whole run, its count is the multiplicity of
the last row's key. -/
theorem runLengthPlanes_runEnd {width links : Nat} {key : Nat → Nat}
    (sorted : ∀ i j, i ≤ j → j < width → key i ≤ key j)
    (adjacent : ∀ j < width, 0 < j → (links.testBit j = true ↔ key (j - 1) = key j))
    (lane : Fin width) (last : lane.val + 1 < width → links.testBit (lane.val + 1) = false)
    (limit : Nat) (short : ¬ connectedBack links limit lane.val) :
    planeCount lane.val (runLengthPlanes width links limit) =
      Nat.card {j : Fin width // key j.val = key lane.val} := by
  classical
  have under (d : Nat) (h : connectedBack links d lane.val) : d < limit := by
    by_contra! he
    exact short ⟨he.trans h.1, fun j hj => h.2 j (hj.trans_le he)⟩
  let e : {d : Fin (lane.val + 1) // connectedBack links d.val lane.val} ≃
      {d : Fin limit // connectedBack links d.val lane.val} := {
    toFun := fun d => ⟨⟨d.val.val, under _ d.property⟩, d.property⟩
    invFun := fun d => ⟨⟨d.val.val, Nat.lt_succ_of_le d.property.1⟩, d.property⟩
    left_inv := fun _ => Subtype.ext (Fin.ext rfl)
    right_inv := fun _ => Subtype.ext (Fin.ext rfl)
  }
  rw [Nat.card_congr ((runEndEquiv sorted adjacent lane last).trans e), runLengthPlanes_count]
  let offsets := (univ : Finset (Fin limit)).filter fun d => connectedBack links d.val lane.val
  rw [Nat.card_eq_fintype_card,
    Fintype.card_of_subtype offsets (fun i => by simp [offsets]), card_filter]
  rw [show List.range limit = (List.finRange limit).map Fin.val by simp, List.map_map,
    ← List.ofFn_eq_map, List.sum_ofFn]
  exact sum_congr rfl fun i _ => by simp [lane.isLt]

/-- Select the last row of each supported key in a sorted stream. -/
theorem sum_at_run_ends {width : Nat} {X M : Type*} [AddCommMonoid M]
    (key : Fin width → Nat) (sorted : ∀ i j, i.val ≤ j.val → key i ≤ key j)
    (selected : Nat → Bool) (flag : Fin width → Bool) (decode : Fin width → X)
    (encode : X → Nat) (injective : Function.Injective encode) (support : Finset X)
    (flag_spec : ∀ i, flag i = true ↔ selected (key i) = true ∧
      ∀ h : i.val + 1 < width, key ⟨i.val + 1, h⟩ ≠ key i)
    (read : ∀ i, flag i = true → key i = encode (decode i))
    (support_spec : ∀ x, x ∈ support ↔ selected (encode x) = true ∧ ∃ i, key i = encode x)
    (value : X → M) :
    (∑ i ∈ univ with flag i = true, value (decode i)) = ∑ x ∈ support, value x := by
  classical
  have stop (i j : Fin width) (last : flag i = true) (same : key i = key j) : j.val ≤ i.val := by
    by_contra! later
    have next := Nat.succ_le_of_lt later
    have bound := next.trans_lt j.isLt
    apply ((flag_spec i).mp last).2 bound
    exact Nat.le_antisymm ((sorted ⟨i.val + 1, bound⟩ j next).trans_eq same.symm)
      (sorted i ⟨i.val + 1, bound⟩ (Nat.le_succ _))
  apply sum_bij (fun i _ => decode i)
  · intro i hi
    have h := (mem_filter.mp hi).2
    exact (support_spec _).mpr ⟨read i h ▸ ((flag_spec i).mp h).1, i, read i h⟩
  · intro i hi j hj same
    have h := (mem_filter.mp hi).2
    have h' := (mem_filter.mp hj).2
    have eq := (read i h).trans ((congrArg encode same).trans (read j h').symm)
    exact Fin.ext (le_antisymm (stop j i h' eq.symm) (stop i j h eq))
  · intro x hx
    obtain ⟨selectedKey, i, keyEq⟩ := (support_spec x).mp hx
    let group := (univ : Finset (Fin width)).filter fun j => key j = encode x
    have live : group.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, keyEq⟩⟩
    let last := group.max' live
    have eq := (mem_filter.mp (group.max'_mem live)).2
    have h : flag last = true := (flag_spec last).mpr ⟨eq.symm ▸ selectedKey, fun bound next => by
      have inGroup : (⟨last.val + 1, bound⟩ : Fin width) ∈ group :=
        mem_filter.mpr ⟨mem_univ _, next.trans eq⟩
      exact Nat.not_succ_le_self _ (group.le_max' _ inGroup)⟩
    exact ⟨last, mem_filter.mpr ⟨mem_univ last, h⟩, injective ((read last h).symm.trans eq)⟩
  · intro i _
    rfl

end Rubik.Network
