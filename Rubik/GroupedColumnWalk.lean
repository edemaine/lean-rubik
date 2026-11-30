module

public import Rubik.OneTurnStageSparse
import Mathlib.Tactic

/-! Emit each occupied setting and its columns from a sorted run. A run
already contains its matching columns, so the emitter makes no repeated
search through the other columns. -/

@[expose] public section

namespace Rubik.OneTurnStrip

variable {R C M G : Type*} [DecidableEq R]

def groupedColumnWord (inverse : M → M) (rows : List R) (switch : R → List M) (turn : C → M)
    (groups : List (Finset R × List C)) : List M :=
  groups.flatMap fun (pattern, cols) =>
    let setup := patternSetup rows switch pattern
    setup ++ cols.map turn ++ undo inverse setup

/-- The runs contain exactly the input columns, and their keys are distinct. -/
structure ColumnGroups {K : Type*} (setting : C → K) (cols : List C)
    (groups : List (K × List C)) : Prop where
  distinct : (groups.map Prod.fst).Nodup
  covers : (groups.flatMap Prod.snd).Perm cols
  same : ∀ group ∈ groups, ∀ col ∈ group.2, setting col = group.1

private theorem group_split (setting : C → Finset R) (cols : List C) (hcols : cols.Nodup)
    (group : Finset R × List C) (rest : List (Finset R × List C))
    (h : ColumnGroups setting cols (group :: rest)) :
    group.2.Perm (cols.filter fun c => setting c == group.1) ∧
    ColumnGroups setting (cols.filter fun c => !(setting c == group.1)) rest := by
  have hn : (group.2 ++ rest.flatMap Prod.snd).Nodup := h.covers.nodup_iff.mpr hcols
  have hk := List.nodup_cons.mp h.distinct
  have hfirst (c : C) (hc : c ∈ group.2) : setting c = group.1 :=
    h.same group List.mem_cons_self c hc
  have hrest (c : C) (hc : c ∈ rest.flatMap Prod.snd) : setting c ≠ group.1 := by
    obtain ⟨bucket, hb, hc⟩ := List.mem_flatMap.mp hc
    rw [h.same bucket (List.mem_cons_of_mem _ hb) c hc]
    exact fun he => hk.1 (he ▸ List.mem_map_of_mem hb)
  have hmem (c : C) : c ∈ cols ↔ c ∈ group.2 ∨ c ∈ rest.flatMap Prod.snd := by
    rw [← h.covers.mem_iff]
    simp only [List.flatMap_cons, List.mem_append]
  refine ⟨?_, hk.2, ?_, fun b hb => h.same b (List.mem_cons_of_mem _ hb)⟩
  · apply (List.perm_ext_iff_of_nodup hn.of_append_left (hcols.filter _)).mpr
    intro c
    simp only [List.mem_filter, beq_iff_eq, hmem]
    constructor
    · intro hc
      exact ⟨Or.inl hc, hfirst c hc⟩
    · rintro ⟨hc | hc, he⟩
      · exact hc
      · exact (hrest c hc he).elim
  · apply (List.perm_ext_iff_of_nodup hn.of_append_right (hcols.filter _)).mpr
    intro c
    simp only [List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne, hmem]
    constructor
    · intro hc
      exact ⟨Or.inr hc, hrest c hc⟩
    · rintro ⟨hc | hc, he⟩
      · exact (he (hfirst c hc)).elim
      · exact hc

theorem groupedColumnWord_eval [Monoid G] (move : M → G)
    (inverse : M → M) (rows : List R) (switch : R → List M) (turn : C → M)
    (setting : C → Finset R) (groups : List (Finset R × List C)) (cols : List C)
    (hcols : cols.Nodup) (h : ColumnGroups setting cols groups)
    (hperm : ∀ a b : List C, a.Nodup → a.Perm b → eval move (a.map turn) = eval move (b.map turn)) :
    eval move (groupedColumnWord inverse rows switch turn groups) =
      eval move (sparseColumnWord inverse rows switch turn setting (groups.map Prod.fst) cols) := by
  induction groups generalizing cols with
  | nil => rfl
  | cons bucket rest ih =>
    obtain ⟨hfirst, hrest⟩ := group_split setting cols hcols bucket rest h
    simp only [groupedColumnWord, List.flatMap_cons, List.map_cons, sparseColumnWord, eval_append]
    rw [hperm _ _ (hfirst.nodup_iff.mpr (hcols.filter _)) hfirst]
    rw [← ih _ (hcols.filter _) hrest]
    rfl

theorem groupedColumnWord_length (inverse : M → M) (rows : List R)
    (switch : R → List M) (turn : C → M) (groups : List (Finset R × List C)) :
    (groupedColumnWord inverse rows switch turn groups).length =
      (groups.flatMap Prod.snd).length +
        2 * ((groups.map fun group => (patternSetup rows switch group.1).length).sum) := by
  induction groups with
  | nil => simp [groupedColumnWord]
  | cons group rest ih =>
    simp only [groupedColumnWord, List.flatMap_cons, List.length_append, List.length_map,
      undo_length, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem sparseColumnWord_length_of_complete (inverse : M → M) (rows : List R)
    (switch : R → List M) (turn : C → M) (setting : C → Finset R)
    (patterns : List (Finset R)) (cols : List C)
    (h : ∀ c ∈ cols, setting c ∈ patterns) :
    (sparseColumnWord inverse rows switch turn setting patterns cols).length =
      cols.length + 2 * ((patterns.map fun p => (patternSetup rows switch p).length).sum) := by
  induction patterns generalizing cols with
  | nil =>
    cases cols with
    | nil => simp [sparseColumnWord]
    | cons c cs => exact (List.not_mem_nil (h c List.mem_cons_self)).elim
  | cons p ps ih =>
    have hpartition := List.length_eq_length_filter_add (l := cols) (fun c => setting c == p)
    have hrest : ∀ c ∈ cols.filter (fun c => !(setting c == p)), setting c ∈ ps := by
      intro c hc
      obtain ⟨hmem, hne⟩ := List.mem_filter.mp hc
      have he : setting c ≠ p := by simpa using hne
      exact (List.mem_cons.mp (h c hmem)).resolve_left he
    simp only [sparseColumnWord, List.length_append, List.length_map, undo_length,
      List.map_cons, List.sum_cons, ih _ hrest]
    omega

theorem groupedColumnWord_length_le_sparse (inverse : M → M) (rows : List R)
    (switch : R → List M) (turn : C → M) (setting : C → Finset R)
    (groups : List (Finset R × List C)) (cols : List C) (h : ColumnGroups setting cols groups)
    (patterns : List (Finset R))
    (hcomplete : ∀ c ∈ cols, setting c ∈ patterns)
    (hnonempty : ∀ g ∈ groups, g.2 ≠ []) :
    (groupedColumnWord inverse rows switch turn groups).length ≤
      (sparseColumnWord inverse rows switch turn setting patterns cols).length := by
  rw [groupedColumnWord_length, sparseColumnWord_length_of_complete _ _ _ _ _ _ _ hcomplete,
    h.covers.length_eq]
  have hsub : (groups.map Prod.fst).Subperm patterns := by
    apply List.subperm_of_subset h.distinct
    intro pat hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    cases hg' : g.2 with
    | nil => exact (hnonempty g hg hg').elim
    | cons c cs =>
      have hc : c ∈ g.2 := hg' ▸ List.mem_cons_self
      rw [← h.same g hg c hc]
      exact hcomplete c (h.covers.mem_iff.mp (List.mem_flatMap.mpr ⟨g, hg, hc⟩))
  obtain ⟨ps, hp, hs⟩ := hsub
  let size (p : Finset R) := (patternSetup rows switch p).length
  have hsum := (hp.map size).sum_eq
  change _ + 2 * ((groups.map (size ∘ Prod.fst)).sum) ≤ _ + 2 * ((patterns.map size).sum)
  rw [← List.map_map, ← hsum]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((hs.map size).sum_le_sum (fun a _ => Nat.zero_le a))) _

section Runs

variable {K : Type*} [DecidableEq K]

/-- Gather adjacent equal keys in one right-to-left pass. Each step
compares a single key and either extends or starts a group. -/
def runs (key : C → K) : List C → List (K × List C)
  | [] => []
  | c :: cs =>
    match runs key cs with
    | [] => [(key c, [c])]
    | (k, g) :: gs =>
      if key c = k then (k, c :: g) :: gs else (key c, [c]) :: (k, g) :: gs

private theorem runs_content (key : C → K) (xs : List C) :
    ((runs key xs).flatMap Prod.snd = xs) ∧
      ∀ g ∈ runs key xs, g.2 ≠ [] ∧ ∀ c ∈ g.2, key c = g.1 := by
  induction xs with
  | nil => simp [runs]
  | cons c cs ih =>
    obtain ⟨hflat, hs⟩ := ih
    cases h : runs key cs with
    | nil =>
      simp only [h, List.flatMap_nil] at hflat
      subst cs
      simp [runs]
    | cons g gs =>
      obtain ⟨k, xs⟩ := g
      simp only [h, List.flatMap_cons] at hflat
      simp only [runs, h]
      by_cases he : key c = k
      · rw [ite_eq_left he]
        refine ⟨by simp [hflat], ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · refine ⟨List.cons_ne_nil _ _, ?_⟩
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact he
          · exact (hs (k, xs) (by rw [h]; exact List.mem_cons_self)).2 d hd
        · exact hs g (by rw [h]; exact List.mem_cons_of_mem _ hg)
      · rw [ite_eq_right he]
        refine ⟨by simp [hflat], ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · simp
        · exact hs g (h ▸ hg)

theorem runs_covers (key : C → K) (xs : List C) :
    (runs key xs).flatMap Prod.snd = xs := (runs_content key xs).1

theorem runs_nonempty (key : C → K) (xs : List C) :
    ∀ g ∈ runs key xs, g.2 ≠ [] := fun g hg => ((runs_content key xs).2 g hg).1

theorem runs_same (key : C → K) (xs : List C) :
    ∀ g ∈ runs key xs, ∀ c ∈ g.2, key c = g.1 := fun g hg => ((runs_content key xs).2 g hg).2

theorem runs_sorted (key : C → K) (rank : K → ℕ) (hrank : Function.Injective rank)
    (xs : List C) (hs : xs.Pairwise fun a b => rank (key a) ≤ rank (key b)) :
    ((runs key xs).map Prod.fst).Pairwise fun a b => rank a < rank b := by
  induction xs with
  | nil => simp [runs]
  | cons c cs ih =>
    have ht := List.pairwise_cons.mp hs
    specialize ih ht.2
    cases h : runs key cs with
    | nil => simp [runs, h]
    | cons g gs =>
      rcases g with ⟨k, g⟩
      rw [h] at ih
      have hk : rank (key c) ≤ rank k := by
        have hne := runs_nonempty key cs (k, g) (by rw [h]; exact List.mem_cons_self)
        cases hgs : g with
        | nil => exact (hne hgs).elim
        | cons d ds =>
          have hd : d ∈ g := by simp [hgs]
          have hkey := runs_same key cs (k, g) (by rw [h]; exact List.mem_cons_self) d hd
          have hmem : d ∈ cs := by
            rw [← runs_covers key cs, h]
            exact List.mem_flatMap.mpr ⟨(k, g), List.mem_cons_self, hd⟩
          simpa only [hkey] using ht.1 d hmem
      simp only [runs, h]
      by_cases he : key c = k
      · rw [ite_eq_left he]
        exact ih
      · rw [ite_eq_right he, List.map_cons, List.pairwise_cons]
        have hlt := lt_of_le_of_ne hk (fun e => he (hrank e))
        refine ⟨?_, ih⟩
        intro k' hk'
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact hlt
        · exact hlt.trans ((List.pairwise_cons.mp ih).1 k' hk')

theorem runs_valid (key : C → K) (rank : K → ℕ) (hrank : Function.Injective rank)
    (xs : List C) (hs : xs.Pairwise fun a b => rank (key a) ≤ rank (key b)) :
    ColumnGroups key xs (runs key xs) := by
  refine ⟨?_, List.Perm.of_eq (runs_covers key xs), runs_same key xs⟩
  exact (runs_sorted key rank hrank xs hs).imp (fun h he => by
    subst_vars
    exact absurd h (lt_irrefl _))

end Runs

end Rubik.OneTurnStrip
