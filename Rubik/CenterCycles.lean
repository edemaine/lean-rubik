module

public import Rubik.BatchCertificate
public import Rubik.CenterLocality
public import Rubik.CenterCycleRecipes
public import Rubik.MergeSliceTurns
public meta import Rubik.MergeSliceTurns
public import Rubik.Physical61Data
public meta import Rubik.Physical61Data
public meta import Rubik.BatchCertificate
public meta import Rubik.Greedy
import Mathlib.Tactic

/-! Generation and certification of the usable 3-cycles of Table 4.1. -/

@[expose] public section

namespace Rubik.Cube

abbrev CenterTriple := Fin 24 × Fin 24 × Fin 24

def usableTriple (t : CenterTriple) : Bool :=
  decide (t.1 < t.2.1) && decide (t.1 < t.2.2) && (t.2.1 != t.2.2) &&
    !(t.1.val / 4 == t.2.1.val / 4 && t.1.val / 4 == t.2.2.val / 4)

def usableCenterTriples : List CenterTriple := do
  let a ← List.finRange 24
  let b ← List.finRange 24
  let c ← List.finRange 24
  let t := (a, b, c)
  if usableTriple t then [t] else []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem usableCenterTriples_length : usableCenterTriples.length = 4000 := by
  decide +kernel

def canonicalTriple (a b c : Fin 24) : CenterTriple :=
  if a ≤ b ∧ a ≤ c then (a, b, c)
  else if b ≤ c then (b, c, a) else (c, a, b)

def axisNumber : Axis → ℕ
  | .x => 0
  | .y => 1
  | .z => 2

def numberAxis : ℕ → Axis
  | 0 => .x
  | 1 => .y
  | _ => .z

/-- All signed permutations of the cube axes. For a reflection the two
depth labels are exchanged to return the image to the same center orbit. -/
def centerVariantsUsing (bases : List (List (Move 2))) : List (List (Move 2)) := do
  let axes ← ([0, 1, 2] : List ℕ).permutations
  let nx ← [false, true]
  let ny ← [false, true]
  let nz ← [false, true]
  let flipped := #[nx, ny, nz]
  let x := axes[0]?.getD 0
  let y := axes[1]?.getD 1
  let z := axes[2]?.getD 2
  let odd := (decide (x > y) ^^ decide (x > z)) ^^ decide (y > z)
  let mirror := ((nx ^^ ny) ^^ nz) ^^ odd
  let faces := ((List.range 6).map fun i =>
    let (axis, side) := speffzFace i
    let k := axisNumber axis
    (faceIndex (numberAxis (axes[k]?.getD 0), side ^^ flipped[k]?.getD false)).val).toArray
  let base ← bases
  let word := base.map fun move =>
    let (a, (d, side), q) := reorient faces move
    if mirror then
      inverse (a, (if d = 0 then 0 else if d = 1 then 2 else 1, side), q)
    else (a, (d, side), q)
  [word, undo inverse word]

def centerVariants : List (List (Move 2)) := centerVariantsUsing representatives

def centerOuterTurns : List (Move 2) := do
  let face ← (List.range 6).map speffzFace
  let suffix ← [Suffix.clockwise, Suffix.half, Suffix.counterclockwise]
  [singmaster face 0 suffix]

def centerSetups : List (List (Move 2)) :=
  [[]] ++ centerOuterTurns.map List.singleton ++
    centerOuterTurns.flatMap (fun a => centerOuterTurns.map (fun b => [a, b]))

def referenceAction (p : Equiv.Perm (Sticker 2)) (i : Fin 24) : Fin 24 :=
  let s := p (speffz 1 2 i)
  ((List.finRange 24).find? (fun j => (speffz 1 2 j).val == s.val)).getD i

def isTargetOrbit (s : Sticker 4) : Bool :=
  (List.finRange 24).any (fun i => s.val == (speffz 1 2 i).val)

def checkCenterCycle (t : CenterTriple) (w : List (Move 2)) (limit : ℕ := 12) : Bool :=
  let p := cycle t.1 t.2.1 t.2.2
  let largeWord := w.map (mapMove (instantiateDepth (m := 4) 1 2))
  decide (w.length ≤ limit) &&
    (List.finRange 24).all (fun i =>
      (eval permutation w (speffz 1 2 i)).val == (speffz (m := 2) 1 2 (p i)).val) &&
    (((moved largeWord).filter fun s => isTargetOrbit s = false).card == 0)

def frameCenterQuarterIndex (a : Axis) (i : Fin 24) : Fin 24 :=
  let digits : Nat := match a with
    | .x => 0x8c272080627358fbdab421cc55a928
    | .y => 0xa5ed5398a49ca307b9ac5a92810403
    | .z => 0x7358f84e51104035250bb569731487
  Fin.ofNat 24 ((digits >>> (5 * i.val)) % 32)

theorem frameCenterQuarterIndex_four (a : Axis) (i : Fin 24) :
    frameCenterQuarterIndex a (frameCenterQuarterIndex a
      (frameCenterQuarterIndex a (frameCenterQuarterIndex a i))) = i := by
  cases a <;> fin_cases i <;> decide +kernel

def frameCenterQuarter (a : Axis) : Equiv.Perm (Fin 24) where
  toFun := frameCenterQuarterIndex a
  invFun i := frameCenterQuarterIndex a (frameCenterQuarterIndex a (frameCenterQuarterIndex a i))
  left_inv := frameCenterQuarterIndex_four a
  right_inv := frameCenterQuarterIndex_four a

theorem frameQuarter_speffz {m : Nat} (d e : Fin (m + 1)) (a : Axis) (i : Fin 24) :
    frameQuarter a (speffz d e i) = speffz d e (frameCenterQuarter a i) := by
  cases a <;> fin_cases i <;> rfl

def frameCenterWord (axes : List Axis) : Equiv.Perm (Fin 24) :=
  eval frameCenterQuarter axes

theorem frameWord_speffz {m : Nat} (d e : Fin (m + 1)) (axes : List Axis) (i : Fin 24) :
    frameWord axes (speffz d e i) = speffz d e (frameCenterWord axes i) := by
  induction axes generalizing i with
  | nil => rfl
  | cons r axes ih =>
    simp only [frameWord, frameCenterWord, eval_cons, Equiv.Perm.mul_apply]
    rw [frameQuarter_speffz]
    exact ih _

private theorem rotateMoveWord_mapMove {m n : Nat} (axes : List Axis)
    (f : Fin (m + 1) → Fin (n + 1)) (v : Move m) :
    rotateMoveWord axes (mapMove f v) = mapMove f (rotateMoveWord axes v) := by
  have h (a : Axis) (u : Move m) : rotateMove a (mapMove f u) = mapMove f (rotateMove a u) := by
    obtain ⟨r, ⟨d, side⟩, q⟩ := u
    cases q <;> rfl
  induction axes generalizing v with
  | nil => rfl
  | cons a axes ih =>
    change rotateMoveWord axes (rotateMove a (mapMove f v)) = _
    rw [h, ih]
    rfl

private theorem frameWord_mappedMoves {m n : Nat} (axes : List Axis)
    (f : Fin (m + 1) → Fin (n + 1)) (v : List (Move m)) :
    frameWord axes * eval permutation (v.map (mapMove f)) =
      eval permutation ((v.map (rotateMoveWord axes)).map (mapMove f)) * frameWord axes := by
  have h : ((v.map (rotateMoveWord axes)).map (mapMove f)) =
    (v.map (mapMove f)).map (rotateMoveWord axes) := by
    simp only [List.map_map, Function.comp_def, rotateMoveWord_mapMove]
  rw [h]
  exact frameWord_eval axes _

theorem centers_on_orbit_reference (word : List (Move 2)) (i : Fin 24) :
    eval permutation word (speffz 1 2 i) =
      speffz 1 2 (referenceAction (eval permutation word) i) := by
  obtain ⟨j, hj⟩ := word_preserves_orbit 1 2 word i
  rw [hj]
  unfold referenceAction
  rw [hj]
  have hp (k : Fin 24) :
      ((speffz (m := 2) 1 2 k).val == (speffz (m := 2) 1 2 j).val) = (k == j) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    exact ⟨fun e => speffz_injective 1 2 (Subtype.ext e), congrArg (fun index => (speffz (m := 2) 1 2 index).val)⟩
  simp only [hp]
  cases h : (List.finRange 24).find? (· == j) with
  | none =>
    have hnone := List.find?_eq_none.mp h j (List.mem_finRange j)
    simp at hnone
  | some k =>
    have hp : (k == j) = true := List.find?_some (p := fun x => x == j) (a := k) h
    have he : k = j := beq_iff_eq.mp hp
    simp [he]


def centerWordPermutation (w : List (Move 2)) : Equiv.Perm (Fin 24) where
  toFun := referenceAction (eval permutation w)
  invFun := referenceAction (eval permutation (undo inverse w))
  left_inv i := by
    apply speffz_injective (m := 2) 1 2
    rw [← centers_on_orbit_reference, ← centers_on_orbit_reference, eval_undo _ _ inverse_perm]
    exact (eval permutation w).symm_apply_apply _
  right_inv i := by
    apply speffz_injective (m := 2) 1 2
    rw [← centers_on_orbit_reference, ← centers_on_orbit_reference, eval_undo _ _ inverse_perm]
    exact (eval permutation w).apply_symm_apply _

private theorem eval_mapMoves {m n : Nat} (f : Fin (m + 1) → Fin (n + 1))
    (w : List (Move m)) : eval permutation (w.map (mapMove f)) =
      eval (permutation ∘ mapMove f) w := by
  simp only [eval, ← List.map_reverse, List.map_map]

private theorem eval_mapMoves_undo {m n : Nat} (f : Fin (m + 1) → Fin (n + 1))
    (w : List (Move m)) : eval permutation ((undo inverse w).map (mapMove f)) =
      (eval permutation (w.map (mapMove f)))⁻¹ := by
  rw [eval_mapMoves, eval_mapMoves]
  apply eval_undo
  intro u
  have h : mapMove f (inverse u) = inverse (mapMove f u) := by
    obtain ⟨a, c, q⟩ := u
    cases q <;> rfl
  exact (congrArg permutation h).trans (inverse_perm _)

private theorem eval_mapMoves_setup {m n : Nat} (f : Fin (m + 1) → Fin (n + 1))
    (w u : List (Move m)) :
    eval permutation ((undo inverse u ++ w ++ u).map (mapMove f)) =
      eval permutation (u.map (mapMove f)) * eval permutation (w.map (mapMove f)) *
        (eval permutation (u.map (mapMove f)))⁻¹ := by
  simp only [List.map_append, eval_append, eval_mapMoves_undo, mul_assoc]

private theorem centerWordPermutation_apply_lift
    (w : List (Move 2)) (i : Fin 24) :
    eval permutation (w.map (mapMove (instantiateDepth (m := 4) 1 2))) (speffz 1 2 i) =
      speffz 1 2 (centerWordPermutation w i) := by
  have hinj : Function.Injective (instantiateDepth (m := 4) 1 2) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [instantiateDepth] at h ⊢
  have h := mapSticker_word (instantiateDepth (m := 4) 1 2) rfl w
    (fun _ _ _ he => hinj he) (speffz (m := 2) 1 2 i)
  rw [centers_on_orbit_reference, mapSpeffz, mapSpeffz] at h
  exact h.symm

private theorem cycle_image {P : Type} [DecidableEq P] (r : Equiv.Perm P) (a b c i : P) :
    r (cycle a b c i) = cycle (r a) (r b) (r c) (r i) := by
  simp only [cycle, Equiv.Perm.mul_apply]
  have h (x y z : P) : r (Equiv.swap x y z) = Equiv.swap (r x) (r y) (r z) := by
    simp only [Equiv.swap_apply_def, Equiv.apply_eq_iff_eq]
    split_ifs <;> rfl
  rw [h, h]

theorem moved_filter_zero_iff {m : Nat} (w : List (Move m))
    (filter : Sticker m → Prop) [DecidablePred filter] :
    ((moved w).filter filter).card = 0 ↔
      ∀ s, filter s → eval permutation w s = s := by
  constructor
  · exact fixes_of_moved_filter_empty w filter
  · intro h
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hmove, hp⟩ := Finset.mem_filter.mp hs
    exact (mem_moved _ _).mp hmove (h _ hp)

private theorem cycle_rotate {a b c : Fin 24} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cycle b c a = cycle a b c := by
  apply Equiv.ext
  intro k
  rcases eq_or_ne k a with rfl | ha
  · simp [cycle, Equiv.swap_apply_of_ne_of_ne, hab, hab.symm, hac, hbc]
  rcases eq_or_ne k b with rfl | hb
  · simp [cycle, Equiv.swap_apply_of_ne_of_ne, hac.symm, hbc.symm]
  rcases eq_or_ne k c with rfl | hc
  · simp [cycle, Equiv.swap_apply_of_ne_of_ne, hac.symm, hbc.symm]
  · simp [cycle, Equiv.swap_apply_of_ne_of_ne, ha, hb, hc]

theorem canonicalTriple_cycle (a b c : Fin 24)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let t := canonicalTriple a b c
    cycle t.1 t.2.1 t.2.2 = cycle a b c := by
  dsimp only
  unfold canonicalTriple
  split
  · rfl
  · split
    · exact cycle_rotate hab hac hbc
    · exact (cycle_rotate hbc hab.symm hac.symm).trans (cycle_rotate hab hac hbc)


private def CenterCycleAction (w : List (Move 2)) (p : Equiv.Perm (Fin 24)) : Prop :=
  (∀ i, eval permutation w (speffz 1 2 i) = speffz 1 2 (p i)) ∧
  ∀ s : Sticker 4, (∀ i : Fin 24, speffz 1 2 i ≠ s) →
    eval permutation (w.map (mapMove (instantiateDepth 1 2))) s = s

private theorem center_targetOrbit_iff (s : Sticker 4) :
    isTargetOrbit s = false ↔ ∀ i : Fin 24, speffz 1 2 i ≠ s := by
  simp only [← Bool.not_eq_true, isTargetOrbit, List.any_eq_true, List.mem_finRange,
    true_and, beq_iff_eq]
  push Not
  exact ⟨fun h i he => h i (congrArg Subtype.val he.symm),
    fun h i he => h i (Subtype.ext he.symm)⟩

private theorem checkCenterCycle_iff (t : CenterTriple) (w : List (Move 2)) (limit : Nat) :
    checkCenterCycle t w limit = true ↔
      w.length ≤ limit ∧ CenterCycleAction w (cycle t.1 t.2.1 t.2.2) := by
  simp only [checkCenterCycle, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_finRange, true_implies, moved_filter_zero_iff,
    center_targetOrbit_iff, CenterCycleAction, Subtype.ext_iff, and_assoc]

private theorem centerCycleAction_conj (w v : List (Move 2)) (p r : Equiv.Perm (Fin 24))
    (f : Equiv.Perm (Sticker 2)) (g : Equiv.Perm (Sticker 4))
    (hf : ∀ i, f (speffz 1 2 i) = speffz 1 2 (r i))
    (hg : ∀ i, g (speffz 1 2 i) = speffz 1 2 (r i))
    (hv : f * eval permutation w = eval permutation v * f)
    (hv' : g * eval permutation (w.map (mapMove (instantiateDepth 1 2))) =
      eval permutation (v.map (mapMove (instantiateDepth 1 2))) * g)
    (h : CenterCycleAction w p) :
    CenterCycleAction v (r * p * r⁻¹) := by
  constructor
  · intro i
    let j := r.symm i
    have hj : r j = i := r.apply_symm_apply i
    have he := congrArg (fun f : Equiv.Perm (Sticker 2) => f (speffz 1 2 j)) hv.symm
    change eval permutation v (f (speffz 1 2 j)) = f (eval permutation w (speffz 1 2 j)) at he
    rw [hf, h.1, hf, hj] at he
    exact he
  · intro s hs
    obtain ⟨t, rfl⟩ := g.surjective s
    have haway (i : Fin 24) : speffz 1 2 i ≠ t := by
      intro hi
      apply hs (r i)
      rw [← hg, hi]
    have he := congrArg (fun f : Equiv.Perm (Sticker 4) => f t) hv'.symm
    change eval permutation (v.map (mapMove (instantiateDepth 1 2))) (g t) =
      g (eval permutation (w.map (mapMove (instantiateDepth 1 2))) t) at he
    rw [h.2 t haway] at he
    exact he

private theorem centerCycleAction_rotate (w : List (Move 2)) (p : Equiv.Perm (Fin 24))
    (axes : List Axis) (h : CenterCycleAction w p) :
    CenterCycleAction (w.map (rotateMoveWord axes))
      (frameCenterWord axes * p * (frameCenterWord axes)⁻¹) := by
  apply centerCycleAction_conj w _ p _ (frameWord axes) (frameWord axes)
    (frameWord_speffz 1 2 axes) (frameWord_speffz 1 2 axes) (frameWord_eval axes w)
    (frameWord_mappedMoves axes (instantiateDepth 1 2) w) h

private theorem centerCycleAction_undo (w : List (Move 2)) (p : Equiv.Perm (Fin 24))
    (h : CenterCycleAction w p) :
    CenterCycleAction (undo inverse w) p⁻¹ := by
  constructor
  · intro i
    rw [eval_undo _ _ inverse_perm]
    have he := h.1 (p.symm i)
    rw [Equiv.apply_symm_apply] at he
    exact (Equiv.symm_apply_eq _).mpr he.symm
  · intro s hs
    rw [eval_mapMoves_undo]
    exact (Equiv.symm_apply_eq _).mpr (h.2 s hs).symm

private theorem centerCycleAction_setup (u w : List (Move 2)) (p : Equiv.Perm (Fin 24))
    (h : CenterCycleAction w p) :
    CenterCycleAction (undo inverse u ++ w ++ u)
      (centerWordPermutation u * p * (centerWordPermutation u)⁻¹) := by
  refine centerCycleAction_conj w _ p _ (eval permutation u)
    (eval permutation (u.map (mapMove (instantiateDepth 1 2))))
    (centers_on_orbit_reference u) (centerWordPermutation_apply_lift u) ?_ ?_ h
  · simp [eval_append, eval_undo _ _ inverse_perm, mul_assoc]
  · rw [eval_mapMoves_setup, mul_assoc, inv_mul_cancel, mul_one]

private theorem centerCycleAction_merge (w : List (Move 2)) (p : Equiv.Perm (Fin 24))
    (h : CenterCycleAction w p) : CenterCycleAction (mergeSliceTurns w) p := by
  constructor
  · intro i
    have hi : (instantiateDepth (m := 2) 1 2) = id := by
      funext d
      fin_cases d <;> rfl
    have hm := eval_mergeSliceTurns (instantiateDepth (m := 2) 1 2) w
    rw [hi] at hm
    have hId : (permutation ∘ mapMove (id : Fin 3 → Fin 3)) = permutation := by
      funext a
      obtain ⟨b, ⟨c,s⟩, q⟩ := a
      rfl
    rw [hId] at hm
    rw [hm]
    exact h.1 i
  · intro s hs
    rw [eval_mapMoves, eval_mergeSliceTurns, ← eval_mapMoves]
    exact h.2 s hs



def mirrorCenterTurn (v : Move 2) : Move 2 :=
  let d := instantiateDepth 2 1 v.2.1.1
  if v.1 = .x then (.x, (d, !v.2.1.2), v.2.2)
  else inverse (v.1, (d, v.2.1.2), v.2.2)

/-- The eleven-turn opposite-face seed from supplementary bigseed.algs
(rokicki/brob-paper-data, 41343d6). -/
def oppositeDiagonalSeed : List (Move 2) := unpackReferenceWord 11 0x1a4dc05e95c05e05a

def centerCycleSeeds : List (List (Move 2)) :=
  representatives ++ [oppositeDiagonalSeed]

def centerSeedWord (seeds : List (List (Move 2))) (i : Fin 14) : List (Move 2) :=
  let w := seeds[i.val % 7]?.getD []
  if i.val < 7 then w else w.map mirrorCenterTurn

private def centerSeedTriples : Vector CenterTriple 14 := #v[
  (2, 11, 10), (2, 23, 22), (0, 2, 12), (0, 22, 2),
  (0, 12, 8), (2, 17, 10), (4, 13, 15), (3, 10, 11),
  (3, 22, 23), (1, 3, 5), (1, 23, 3), (1, 5, 9),
  (3, 16, 11), (4, 6, 13)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem centerSeeds_check (i : Fin 14) :
    checkCenterCycle centerSeedTriples[i] (centerSeedWord centerCycleSeeds i) = true := by
  fin_cases i <;> decide +kernel



theorem cycle_conjugate (p : Equiv.Perm (Fin 24)) (a b c : Fin 24) :
    p * cycle a b c * p⁻¹ = cycle (p a) (p b) (p c) := by
  apply Equiv.ext
  intro i
  change p (cycle a b c (p.symm i)) = _
  have h := cycle_image p a b c (p.symm i)
  simpa only [Equiv.apply_symm_apply] using h

theorem cycle_inverse (a b c : Fin 24) :
    (cycle a b c)⁻¹ = cycle a c b := by
  simp [cycle, mul_inv_rev]

def centerSetupMoves (idx : Fin 343) : List (Fin 18) :=
  if idx.val = 0 then [] else
  if idx.val ≤ 18 then [Fin.ofNat 18 (idx.val - 1)]
  else [Fin.ofNat 18 ((idx.val - 19) / 18), Fin.ofNat 18 (idx.val - 19)]

def centerSetupMove (idx : Fin 18) : Move 2 :=
  let suffix := match idx.val % 3 with
    | 0 => Suffix.clockwise
    | 1 => Suffix.half
    | _ => Suffix.counterclockwise
  singmaster (speffzFace (idx.val / 3)) 0 suffix

def centerRecipeSetup (code : Nat) : List (Move 2) :=
  (centerSetupMoves (centerRecipeSetupIndex code)).map centerSetupMove

def centerOuterLabelRows : Vector Nat 18 := #v[
  0xbdab49ca307b9ac5a928398a400c41, 0xbdab49ca307b9ac5a928398a408062, 0xbdab49ca307b9ac5a928398a410403,
  0xbdab49ca307b9ac5a92821cc518820, 0xbdab49ca307b9ac5a928290e618820, 0xbdab49ca307b9ac5a9283148718820,
  0xbdab49ca307b9ac42d49398a418820, 0xbdab49ca307b9ac4a16a398a418820, 0xbdab49ca307b9ac5250b398a418820,
  0xbdab49ca3063dcd5a928398a418820, 0xbdab49ca306b1ee5a928398a418820, 0xbdab49ca307358f5a928398a418820,
  0xbdab484e517b9ac5a928398a418820, 0xbdab48c2727b9ac5a928398a418820, 0xbdab4946137b9ac5a928398a418820,
  0xa5ed59ca307b9ac5a928398a418820, 0xad2f69ca307b9ac5a928398a418820, 0xb56979ca307b9ac5a928398a418820
]

def centerOuterLabel (u : Fin 18) (k : Fin 24) : Fin 24 :=
  Fin.ofNat 24 ((centerOuterLabelRows[u] >>> (5 * k.val)) % 32)

def centerSetupLabel (code : Nat) (k : Fin 24) : Fin 24 :=
  (centerSetupMoves (centerRecipeSetupIndex code)).foldl (fun i u => centerOuterLabel u i) k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem centerOuterLabel_spec (u : Fin 18) (k : Fin 24) :
    centerOuterLabel u k = centerWordPermutation [centerSetupMove u] k := by
  fin_cases u <;> fin_cases k <;> decide +kernel

private theorem centerWordPermutation_cons (u : Move 2) (w : List (Move 2)) (i : Fin 24) :
    centerWordPermutation (u :: w) i = centerWordPermutation w (centerWordPermutation [u] i) := by
  apply speffz_injective (m := 2) 1 2
  calc
    _ = eval permutation (u :: w) (speffz 1 2 i) := (centers_on_orbit_reference _ _).symm
    _ = eval permutation w (eval permutation [u] (speffz 1 2 i)) := by
      rw [eval_cons, eval_singleton, Equiv.Perm.mul_apply]
    _ = _ := by rw [centers_on_orbit_reference [u], centers_on_orbit_reference w]; rfl

theorem centerSetupLabel_spec (code : Nat) (k : Fin 24) :
    centerSetupLabel code k = centerWordPermutation (centerRecipeSetup code) k := by
  unfold centerSetupLabel centerRecipeSetup
  generalize centerSetupMoves (centerRecipeSetupIndex code) = moves
  induction moves generalizing k with
  | nil =>
    change k = centerWordPermutation [] k
    symm
    apply speffz_injective (m := 2) 1 2
    change speffz 1 2 (referenceAction (eval permutation []) k) = _
    exact (centers_on_orbit_reference [] k).symm
  | cons u moves ih =>
    rw [List.foldl_cons, List.map_cons, centerOuterLabel_spec, ih]
    exact (centerWordPermutation_cons _ _ _).symm

def centerRecipeBody (seeds : List (List (Move 2))) (code : Nat) : List (Move 2) :=
  let word := centerSeedWord seeds (centerRecipeSeed code)
  let body := word.map (rotateMoveWord (centerRecipeFrame code).1)
  if centerRecipeInverted code then undo inverse body else body

def centerRecipeWord (seeds : List (List (Move 2))) (code : Nat) : List (Move 2) :=
  let setup := centerRecipeSetup code
  mergeSliceTurns (undo inverse setup ++ centerRecipeBody seeds code ++ setup)

def centerRecipeTriple (triples : Vector CenterTriple 14) (code : Nat) : CenterTriple :=
  let (a, b, c) := triples[centerRecipeSeed code]
  let frame := frameCenterWord (centerRecipeFrame code).1
  let p := centerSetupLabel code ∘ frame
  if centerRecipeInverted code then canonicalTriple (p a) (p c) (p b)
  else canonicalTriple (p a) (p b) (p c)

set_option maxRecDepth 4096 in
private theorem centerSeedTriple_distinct (i : Fin 14) :
    let t := centerSeedTriples[i]
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem certifiedCenterWord_action (code : Nat) :
    let t := centerRecipeTriple centerSeedTriples code
    CenterCycleAction (centerRecipeWord centerCycleSeeds code) (cycle t.1 t.2.1 t.2.2) := by
  let base := centerRecipeSeed code
  let axes := (centerRecipeFrame code).1
  let setup := centerRecipeSetup code
  let p := centerWordPermutation setup
  let r := frameCenterWord axes
  let t := centerSeedTriples[base]
  let w := centerSeedWord centerCycleSeeds base
  have hbase := (checkCenterCycle_iff t w 12).mp (centerSeeds_check base) |>.2
  have ⟨hab, hac, hbc⟩ := centerSeedTriple_distinct base
  have hrot := centerCycleAction_rotate w _ axes hbase
  rw [cycle_conjugate] at hrot
  have h (a b c : Fin 24) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (u : List (Move 2)) (hu : CenterCycleAction u (cycle (r a) (r b) (r c))) :
      let t' := canonicalTriple ((p * r) a) ((p * r) b) ((p * r) c)
      CenterCycleAction (mergeSliceTurns (undo inverse setup ++ u ++ setup)) (cycle t'.1 t'.2.1 t'.2.2) := by
    have hv := centerCycleAction_setup setup u _ hu
    rw [cycle_conjugate] at hv
    dsimp only
    rw [canonicalTriple_cycle _ _ _ ((p * r).injective.ne hab) ((p * r).injective.ne hac)
      ((p * r).injective.ne hbc)]
    exact centerCycleAction_merge _ _ hv
  unfold centerRecipeTriple centerRecipeWord centerRecipeBody
  simp only [Function.comp_apply, centerSetupLabel_spec]
  split
  · have hrev := centerCycleAction_undo _ _ hrot
    rw [cycle_inverse] at hrev
    exact h _ _ _ hac hab hbc.symm _ hrev
  · exact h _ _ _ hab hac hbc _ hrot

def centerRecipeCheck (seeds : List (List (Move 2))) (triples : Vector CenterTriple 14)
    (rows : Vector Nat 24) (limit : Nat) (t : CenterTriple) : Bool :=
  let code := centerRecipeCode rows t.1 t.2.1 t.2.2
  (code != 0) && decide (centerRecipeTriple triples code = t) &&
    decide ((centerRecipeWord seeds code).length ≤ limit)

def centerTriplesAt (a : Fin 24) : List CenterTriple := do
  let b ← List.finRange 24
  let c ← List.finRange 24
  let t := (a, b, c)
  if usableTriple t then [t] else []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem centerRecipeCheck_row₁₂ (a : Fin 24) :
    (centerTriplesAt a).all (centerRecipeCheck centerCycleSeeds centerSeedTriples centerRecipeRows12 12) = true := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem centerRecipeCheck_row₁₃ (a : Fin 24) :
    (centerTriplesAt a).all (centerRecipeCheck centerCycleSeeds centerSeedTriples centerRecipeRows13 13) = true := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem certifiedCenterWords_check (rows : Vector Nat 24) (limit : Nat)
    (hrows : ∀ a, (centerTriplesAt a).all (centerRecipeCheck centerCycleSeeds centerSeedTriples rows limit) = true) :
    usableCenterTriples.all (fun t =>
      let code := centerRecipeCode rows t.1 t.2.1 t.2.2
      checkCenterCycle t (if code = 0 then [] else centerRecipeWord centerCycleSeeds code) limit) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  let code := centerRecipeCode rows t.1 t.2.1 t.2.2
  have ht' : t ∈ (List.finRange 24).flatMap centerTriplesAt := ht
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp ht'
  have h : (code ≠ 0 ∧ centerRecipeTriple centerSeedTriples code = t) ∧ (centerRecipeWord centerCycleSeeds code).length ≤ limit := by
    simpa only [centerRecipeCheck, Bool.and_eq_true_iff, bne_iff_ne, decide_eq_true_eq] using
      List.all_eq_true.mp (hrows a) t ha
  change checkCenterCycle t (if code = 0 then [] else centerRecipeWord centerCycleSeeds code) limit = true
  rw [ite_eq_right h.1.1, checkCenterCycle_iff]
  have ha := certifiedCenterWord_action code
  exact ⟨h.2, h.1.2 ▸ ha⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem certifiedCenterWords_check₁₂ :
    usableCenterTriples.all (fun t =>
      let code := centerRecipeCode centerRecipeRows12 t.1 t.2.1 t.2.2
      checkCenterCycle t (if code = 0 then [] else centerRecipeWord centerCycleSeeds code)) = true :=
  certifiedCenterWords_check _ _ centerRecipeCheck_row₁₂

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem certifiedCenterWords_check₁₃ :
    usableCenterTriples.all (fun t =>
      let code := centerRecipeCode centerRecipeRows13 t.1 t.2.1 t.2.2
      checkCenterCycle t (if code = 0 then [] else centerRecipeWord centerCycleSeeds code) 13) = true :=
  certifiedCenterWords_check _ _ centerRecipeCheck_row₁₃

/-- Generate words by signed axis permutations, inversion, and outer setup turns. -/
def centerCycleWordsUsing (variants : List (List (Move 2))) (limit : ℕ) :
    Std.HashMap CenterTriple (List (Move 2)) := Id.run do
  let setups := centerSetups.map fun u =>
    (u, ((List.finRange 24).map (referenceAction (eval permutation u))).toArray)
  let mut table := (∅ : Std.HashMap CenterTriple (List (Move 2)))
  for word in variants do
    let p := eval permutation word
    let shifted := (List.finRange 24).filter fun i => (p (speffz 1 2 i)).val != (speffz 1 2 i).val
    if let [a, _, _] := shifted then
      let b := referenceAction p a
      let c := referenceAction p b
      for (u, action) in setups do
        let t := canonicalTriple (action[a.val]?.getD a) (action[b.val]?.getD b)
          (action[c.val]?.getD c)
        if usableTriple t && !table.contains t then
          let candidate := mergeSliceTurns (undo inverse u ++ word ++ u)
          if candidate.length ≤ limit then
            table := table.insert t candidate
  return table

/-- Decode the construction selected for a given usable center cycle. -/
def centerRecordedWord (rows : Vector Nat 24) (t : CenterTriple) : List (Move 2) :=
  let code := centerRecipeCode rows t.1 t.2.1 t.2.2
  if code = 0 then [] else centerRecipeWord centerCycleSeeds code

def centerRecordedTable (rows : Vector Nat 24) (ts : List CenterTriple) :
    Std.HashMap CenterTriple (List (Move 2)) :=
  ts.foldr (fun t table => table.insert t (centerRecordedWord rows t)) ∅

private theorem centerRecordedTable_get (rows : Vector Nat 24) (ts : List CenterTriple)
    (t : CenterTriple) (ht : t ∈ ts) :
    (centerRecordedTable rows ts)[t]? = some (centerRecordedWord rows t) := by
  induction ts with
  | nil => simp at ht
  | cons s ts ih =>
    simp only [centerRecordedTable, List.foldr_cons, Std.HashMap.getElem?_insert]
    by_cases he : t = s
    · subst s
      simp
    · have htail := ih ((List.mem_cons.mp ht).resolve_left he)
      simpa only [centerRecordedTable, beq_eq_false_iff_ne.mpr (Ne.symm he),
        Bool.false_eq_true, ite_false] using htail

def centerCycleWords : Std.HashMap CenterTriple (List (Move 2)) :=
  centerRecordedTable centerRecipeRows13 usableCenterTriples

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem centerCycleWords_seed_check :
    usableCenterTriples.all (fun t =>
      let code := centerRecipeCode centerRecipeRows13 t.1 t.2.1 t.2.2
      decide ((centerRecipeSeed code).val % 7 < 6)) = true := by
  decide +kernel

/-- The thirteen-turn table uses only the six Table 4.1 representatives. -/
theorem centerCycleWords_seed_lt_six (t : CenterTriple) (ht : t ∈ usableCenterTriples) :
    (centerRecipeSeed (centerRecipeCode centerRecipeRows13 t.1 t.2.1 t.2.2)).val % 7 < 6 :=
  of_decide_eq_true (List.all_eq_true.mp centerCycleWords_seed_check t ht)

set_option maxRecDepth 8192 in
/-- The six commutators of Table 4.1 cover every usable center cycle. -/
theorem centerCycles_from_commutators_check :
    usableCenterTriples.all (fun t => checkCenterCycle t (centerCycleWords[t]?.getD []) 13) =
      true := by
  apply List.all_eq_true.mpr
  intro t ht
  have h := List.all_eq_true.mp certifiedCenterWords_check₁₃ t ht
  simpa only [centerCycleWords, centerRecordedTable_get _ _ _ ht, Option.getD_some,
    centerRecordedWord] using h

def shortCenterCycleWords : Std.HashMap CenterTriple (List (Move 2)) :=
  centerRecordedTable centerRecipeRows12 usableCenterTriples

def centerCycleWord (t : CenterTriple) : List (Move 2) := centerRecordedWord centerRecipeRows12 t

theorem centerCycles_check :
    usableCenterTriples.all (fun t => checkCenterCycle t (centerCycleWord t)) = true :=
  certifiedCenterWords_check₁₂

theorem centerCycleWord_correct (t : CenterTriple) (ht : usableTriple t = true) :
    checkCenterCycle t (centerCycleWord t) = true := by
  have hmem : t ∈ usableCenterTriples := by
    rcases t with ⟨a, b, c⟩
    simp only [usableCenterTriples, List.bind_eq_flatMap, List.mem_flatMap]
    exact ⟨a, List.mem_finRange a, b, List.mem_finRange b, c, List.mem_finRange c, by simp [ht]⟩
  exact List.all_eq_true.mp centerCycles_check t hmem

/-- The checked reference word acts as its prescribed cycle when instantiated
at any two distinct depths. It fixes all stickers outside the target orbit. -/
theorem instantiate_centerCycleWord {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (t : CenterTriple) (ht : usableTriple t = true) :
    let w := (centerCycleWord t).map (mapMove (instantiateDepth d e))
    (∀ k : Fin 24, eval permutation w (speffz d e k) =
        speffz d e (cycle t.1 t.2.1 t.2.2 k)) ∧
    (∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s) ∧
    ∀ u ∈ w, u.2.1.1 = 0 ∨ u.2.1.1 = d ∨ u.2.1.1 = e := by
  let word := centerCycleWord t
  let p := cycle t.1 t.2.1 t.2.2
  have hc := centerCycleWord_correct t ht
  simp only [checkCenterCycle, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨_, hon⟩, hoff⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hlocal : eval permutation word (speffz 1 2 k) = speffz (m := 2) 1 2 (p k) :=
      Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp hon k (List.mem_finRange k)))
    have hlift := mapSticker_word (instantiateDepth d e) rfl word
      (fun _ _ _ h => instantiateDepth_injective hd he hde h) (speffz 1 2 k)
    rw [hlocal, mapSpeffz, mapSpeffz] at hlift
    exact hlift.symm
  · apply instantiate_fixes_off_orbit hd he hde
    intro s hs
    apply fixes_of_moved_filter_empty _ _ hoff
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hb
    exact hs k (Subtype.ext (beq_iff_eq.mp hk).symm)

  · intro u hu
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hu
    let f := instantiateDepth d e
    change f u.2.1.1 = 0 ∨ f u.2.1.1 = d ∨ f u.2.1.1 = e
    generalize u.2.1.1 = i
    fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

/-- Instantiate the reference cycle without changing its move count. -/
theorem usable_center_cycle_word_supported {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (t : CenterTriple) (ht : usableTriple t = true) :
    ∃ w : List (Move m), w.length = (centerCycleWord t).length ∧
      (∀ k : Fin 24, eval permutation w (speffz d e k) =
        speffz d e (cycle t.1 t.2.1 t.2.2 k)) ∧
      (∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s) ∧
      ∀ u ∈ w, u.2.1.1 = 0 ∨ u.2.1.1 = d ∨ u.2.1.1 = e :=
  ⟨_, List.length_map _, instantiate_centerCycleWord hd he hde t ht⟩

theorem usable_center_cycle_word {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (t : CenterTriple) (ht : usableTriple t = true) :
    ∃ w : List (Move m), w.length = (centerCycleWord t).length ∧
      (∀ k : Fin 24, eval permutation w (speffz d e k) =
        speffz d e (cycle t.1 t.2.1 t.2.2 k)) ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s := by
  obtain ⟨w, hl, ha, hf, _⟩ := usable_center_cycle_word_supported hd he hde t ht
  exact ⟨w, hl, ha, hf⟩

/-- Every usable center 3-cycle is realized by a legal slice word that fixes
every sticker outside its specified off-diagonal orbit. -/
theorem usable_center_cycle {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (t : CenterTriple) (ht : usableTriple t = true) :
    ∃ w : List (Move m), w.length ≤ 12 ∧
      (∀ k : Fin 24, eval permutation w (speffz d e k) =
        speffz d e (cycle t.1 t.2.1 t.2.2 k)) ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s := by
  have h := centerCycleWord_correct t ht
  simp only [checkCenterCycle, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨w, hl, ha, hf⟩ := usable_center_cycle_word hd he hde t ht
  exact ⟨w, hl.le.trans h.1.1, ha, hf⟩

end Rubik.Cube
