module

public import Rubik.CenterOrbit
import Mathlib.Tactic

/-! Batching equal-axis turns over disjoint layers. -/

@[expose] public section

namespace Rubik.Cube

variable {m : ℕ}

@[simp] theorem coordinate_rotateLayer (axis : Axis) (layer : Coord m) (s : Sticker m) :
    coordinate axis (rotateLayer axis layer s).val.1 = coordinate axis s.val.1 := by
  by_cases h : coordinate axis s.val.1 = layer <;> simp [rotateLayer, h]

theorem permutation_off_layer (axis : Axis) (layer : Coord m) (angle : Angle) (s : Sticker m)
    (h : coordinate axis s.val.1 ≠ layer) :
    permutation (axis, layer, angle) s = s := by
  have hf : rotateLayer axis layer s = s := by simp [rotateLayer, h]
  cases angle
  · exact hf
  · change rotateLayer axis layer (rotateLayer axis layer s) = s
    rw [hf, hf]
  · change rotateLayer axis layer (rotateLayer axis layer (rotateLayer axis layer s)) = s
    rw [hf, hf, hf]

@[simp] theorem coordinate_permutation (axis : Axis) (layer : Coord m) (angle : Angle)
    (s : Sticker m) :
    coordinate axis (permutation (axis, layer, angle) s).val.1 = coordinate axis s.val.1 := by
  cases angle
  · exact coordinate_rotateLayer _ _ _
  · change coordinate axis (rotateLayer axis layer (rotateLayer axis layer s)).val.1 = _
    simp
  · change coordinate axis
      (rotateLayer axis layer (rotateLayer axis layer (rotateLayer axis layer s))).val.1 = _
    simp

/-- Expand a common turn to one move for each distinct depth on the same side. -/
def layerWord (axis : Axis) (side : Bool) (angle : Angle) (depths : List (Fin (m + 1))) :
    List (Move m) :=
  depths.map fun depth => (axis, (depth, side), angle)

theorem eval_layerWord (axis : Axis) (side : Bool) (angle : Angle)
    (depths : List (Fin (m + 1))) (hn : depths.Nodup) (s : Sticker m) :
    let c := coordinate axis s.val.1
    eval permutation (layerWord axis side angle depths) s =
      if c.1 ∈ depths ∧ c.2 = side then permutation (axis, c, angle) s else s := by
  dsimp only
  induction depths generalizing s with
  | nil => simp [layerWord]
  | cons d depths ih =>
    let c := coordinate axis s.val.1
    let t : Move m := (axis, (d, side), angle)
    change eval permutation (t :: layerWord axis side angle depths) s = _
    rw [eval_cons, Equiv.Perm.mul_apply, ih (List.nodup_cons.mp hn).2]
    have hcoord : coordinate axis (permutation t s).val.1 = c :=
      coordinate_permutation _ _ _ _
    rw [hcoord]
    by_cases hc : c = (d, side)
    · have hnone : c.1 ∉ depths := hc ▸ (List.nodup_cons.mp hn).1
      simp only [hnone, false_and, ite_false]
      have ht : c.1 ∈ d :: depths ∧ c.2 = side := by simp [hc]
      rw [ite_eq_left ht]
      change permutation t s = permutation (axis, c, angle) s
      rw [hc]
    · have hf : permutation t s = s := permutation_off_layer _ _ _ _ hc
      rw [hf]
      have hactive : (c.1 ∈ d :: depths ∧ c.2 = side) ↔
          c.1 ∈ depths ∧ c.2 = side := by
        simp only [List.mem_cons, or_and_right]
        have hnot : ¬ (c.1 = d ∧ c.2 = side) := fun h => hc (Prod.ext h.1 h.2)
        simp [hnot]
      exact if_congr hactive.symm rfl rfl

def depthsFor (rows cols : List (Fin (m + 1))) : Fin 3 → List (Fin (m + 1))
  | 0 => [0]
  | 1 => rows
  | 2 => cols

/-- Replace the two interior reference depths with lists of slice depths. -/
def expandReferenceTurn (rows cols : List (Fin (m + 1))) (t : Move 2) : List (Move m) :=
  layerWord t.1 t.2.1.2 t.2.2 (depthsFor rows cols t.2.1.1)

def batchWord (rows cols : List (Fin (m + 1))) (word : List (Move 2)) : List (Move m) :=
  word.flatMap (expandReferenceTurn rows cols)

/-- The cost of a batched word is its fixed moves plus the repeated occurrences
of the two interior depths. -/
theorem batchWord_length (rows cols : List (Fin (m + 1))) (word : List (Move 2)) :
    (batchWord rows cols word).length =
      word.countP (fun t => t.2.1.1 == 0) +
        word.countP (fun t => t.2.1.1 == 1) * rows.length +
        word.countP (fun t => t.2.1.1 == 2) * cols.length := by
  induction word with
  | nil => simp [batchWord]
  | cons t word ih =>
    simp only [batchWord, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]
    rcases t with ⟨axis, ⟨d, side⟩, angle⟩
    fin_cases d <;>
      simp [expandReferenceTurn, depthsFor, layerWord, Nat.add_mul] <;> omega


/-- A depth relabeling commutes with a block of equal-axis turns when it
preserves membership at the represented depths. -/
theorem mapSticker_layerWord {k : ℕ} (f : Fin (m + 1) → Fin (k + 1))
    (hf : f 0 = 0) (hinj : Function.Injective f) (axis : Axis) (side : Bool) (angle : Angle)
    (small : List (Fin (m + 1))) (large : List (Fin (k + 1))) (hs : small.Nodup)
    (hl : large.Nodup) (hmem : ∀ i, i ∈ small ↔ f i ∈ large) (s : Sticker m) :
    mapSticker f hf (eval permutation (layerWord axis side angle small) s) =
      eval permutation (layerWord axis side angle large) (mapSticker f hf s) := by
  rw [eval_layerWord _ _ _ _ hs, eval_layerWord _ _ _ _ hl]
  let c := coordinate axis s.val.1
  have hc : coordinate axis (mapSticker f hf s).val.1 = mapCoord f c :=
    coordinate_mapPosition f s.val.1 axis
  rw [hc]
  have ha : (mapCoord f c).1 ∈ large ∧ (mapCoord f c).2 = side ↔ c.1 ∈ small ∧ c.2 = side := by
    exact and_congr (hmem _).symm Iff.rfl
  by_cases h : c.1 ∈ small ∧ c.2 = side
  · rw [ite_eq_left h, ite_eq_left (ha.mpr h)]
    exact mapSticker_turn f hf (axis, c, angle) (fun _ h => hinj h) s
  · rw [ite_eq_right h, ite_eq_right (ha.not.mpr h)]

/-- Batch actions transfer between cube sizes when a depth injection
preserves the two membership tests. -/
theorem mapSticker_batchWord_of_mem {k : ℕ} (f : Fin (m + 1) → Fin (k + 1))
    (hf : f 0 = 0) (hinj : Function.Injective f)
    (smallRows smallCols : List (Fin (m + 1))) (largeRows largeCols : List (Fin (k + 1)))
    (hsr : smallRows.Nodup) (hsc : smallCols.Nodup) (hlr : largeRows.Nodup) (hlc : largeCols.Nodup)
    (hr : ∀ i, i ∈ smallRows ↔ f i ∈ largeRows) (hc : ∀ i, i ∈ smallCols ↔ f i ∈ largeCols)
    (word : List (Move 2)) (s : Sticker m) :
    mapSticker f hf (eval permutation (batchWord smallRows smallCols word) s) =
      eval permutation (batchWord largeRows largeCols word) (mapSticker f hf s) := by
  have hturn (t : Move 2) (s' : Sticker m) :
      mapSticker f hf (eval permutation (expandReferenceTurn smallRows smallCols t) s') =
        eval permutation (expandReferenceTurn largeRows largeCols t) (mapSticker f hf s') := by
    rcases t with ⟨axis, ⟨d, side⟩, angle⟩
    apply mapSticker_layerWord _ hf hinj
    · fin_cases d <;> simp [depthsFor, hsr, hsc]
    · fin_cases d <;> simp [depthsFor, hlr, hlc]
    · intro i
      fin_cases d
      · simp only [depthsFor, List.mem_singleton, ← hf, hinj.eq_iff]
      · exact hr i
      · exact hc i
  induction word generalizing s with
  | nil => rfl
  | cons t word ih =>
    change mapSticker f hf (eval permutation
      (expandReferenceTurn smallRows smallCols t ++ batchWord smallRows smallCols word) s) = _
    change _ = eval permutation (expandReferenceTurn largeRows largeCols t ++
      batchWord largeRows largeCols word) (mapSticker f hf s)
    simp only [eval_append, Equiv.Perm.mul_apply, ih, hturn]

theorem instantiateDepth_injective {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) :
    Function.Injective (instantiateDepth d e) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [instantiateDepth]

/-- The two reference depths that actually participate in a given set of turns. -/
def restrictDepths (d e : Fin (m + 1)) (depths : List (Fin (m + 1))) : List (Fin 3) :=
  [1, 2].filter fun i => decide (instantiateDepth d e i ∈ depths)

theorem restrictDepths_spec (d e : Fin (m + 1)) (depths : List (Fin (m + 1)))
    (hzero : 0 ∉ depths) (i : Fin 3) :
    i ∈ restrictDepths d e depths ↔ instantiateDepth d e i ∈ depths := by
  unfold restrictDepths
  rw [List.mem_filter, decide_eq_true_eq]
  fin_cases i <;> simp [instantiateDepth, hzero]

/-- A batch on an arbitrary off-diagonal orbit has exactly the action of the
reference batch restricted to the two depths of that orbit. -/
theorem mapSticker_batchWord {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (rows cols : List (Fin (m + 1)))
    (hr : rows.Nodup) (hc : cols.Nodup) (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols)
    (word : List (Move 2)) (s : Sticker 2) :
    mapSticker (instantiateDepth d e) rfl
        (eval permutation (batchWord (restrictDepths d e rows) (restrictDepths d e cols) word) s) =
      eval permutation (batchWord rows cols word) (mapSticker (instantiateDepth d e) rfl s) := by
  have hnodup : ∀ l : List (Fin (m + 1)), (restrictDepths d e l).Nodup :=
    fun _ => (show ([1, 2] : List (Fin 3)).Nodup by decide).filter _
  exact mapSticker_batchWord_of_mem _ rfl (instantiateDepth_injective hd he hde) _ _ _ _
    (hnodup _) (hnodup _) hr hc (restrictDepths_spec d e rows hr0) (restrictDepths_spec d e cols hc0) word s

end Rubik.Cube
