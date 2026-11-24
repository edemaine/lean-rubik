module

public import Rubik.OddHTMCoverTable
public import Rubik.OddHTMAxialCorners
public import Rubik.OddHTMVerify
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Check that the supplied coset jobs cover the selected edge classes
for all corner twists, up to axial symmetry. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

abbrev TwistKey := Fin 7 → CornerTwist
abbrev JobIndex := ℕ × ℕ × List ℕ

def extendTwists (b : TwistKey) : CornerIndex → CornerTwist :=
  Fin.lastCases (-∑ i, b i) b

theorem extendTwists_word (w : List Turn) :
    extendTwists (cornerTwistKey w) = (cornerOccupants w).twist := by
  have h := (cornerOccupants w).balanced
  rw [Fin.sum_univ_castSucc] at h
  have hlast : -∑ i, cornerTwistKey w i = (cornerOccupants w).twist (Fin.last 7) :=
    neg_eq_of_add_eq_zero_left ((add_comm _ _).trans h)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [extendTwists, Fin.lastCases_last] using hlast
  · simp only [extendTwists, Fin.lastCases_castSucc, cornerTwistKey]

structure AxialJobView where
  edge : CoverView
  corner : Vector CornerIndex 7
  scale : CornerTwist

def axialJobView (s : PositionPerm) : AxialJobView :=
  ⟨coverView s, Vector.ofFn fun i : Fin 7 => (cornerImage s i.castSucc).1,
    axialCornerScale s⁻¹⟩

def AxialJobView.twist (view : AxialJobView) (b : CornerIndex → CornerTwist) : TwistKey :=
  fun i => view.scale * b (view.corner[i.val])

def axialJobKey (s : PositionPerm) (edge : CoverKey) (twist : TwistKey) :
    CoverKey × TwistKey :=
  let view := axialJobView s
  ((axialPrepare view.edge edge.1).key edge.2, view.twist (extendTwists twist))

theorem axialJobKey_word (s : PositionPerm) (hs : s ∈ axialSymmetries)
    (w v : List Turn)
    (hc : (reorientEdgePattern s (List.mem_of_mem_filter hs) (wordEdgePattern w)).coverKey =
      (wordEdgePattern v).coverKey)
    (hv : eval action v = s⁻¹ * eval action w * s) :
    axialJobKey s (wordEdgePattern w).coverKey (cornerTwistKey w) = jobKey v := by
  apply Prod.ext
  · exact (axialPrepare_correct s hs (wordEdgePattern w)).trans hc
  · funext i
    simp only [axialJobKey, AxialJobView.twist, axialJobView, Vector.getElem_ofFn, jobKey]
    simp only [extendTwists_word, cornerTwistKey, axialTwists_conjugate s hs w v hv, axialTwists]

def jobIndex (k : CoverKey × TwistKey) : JobIndex :=
  (k.1.1.toNat, k.1.2.toNat, List.ofFn fun i => (k.2 i).val)

theorem jobIndex_injective : Function.Injective jobIndex := by
  intro a b h
  apply Prod.ext
  · exact Prod.ext (BitVec.eq_of_toNat_eq (congrArg Prod.fst h))
      (BitVec.eq_of_toNat_eq (congrArg (fun k : JobIndex => k.2.1) h))
  · funext i
    apply ZMod.val_injective 3
    have hget := congrArg (fun k : JobIndex => k.2.2[i.val]?) h
    simpa only [jobIndex, List.getElem?_ofFn, i.isLt, dite_true, Option.some.injEq] using hget

def twistVectors : (n : ℕ) → List (Fin n → CornerTwist)
  | 0 => [Fin.elim0]
  | n + 1 => ([0, 1, 2] : List CornerTwist).flatMap fun b =>
    (twistVectors n).map (Fin.cons b)

theorem mem_twistVectors {n : ℕ} (b : Fin n → CornerTwist) : b ∈ twistVectors n := by
  induction n with
  | zero =>
    have h : b = Fin.elim0 := funext fun i => i.elim0
    exact h.symm ▸ List.mem_cons_self
  | succ n ih =>
    have hd (d : CornerTwist) : d ∈ ([0, 1, 2] : List CornerTwist) := by
      fin_cases d
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact List.mem_flatMap.mpr ⟨b 0, hd _, List.mem_map.mpr
      ⟨Fin.tail b, ih _, Fin.cons_self_tail b⟩⟩

/-- Index certificates by the full coset key. Hash collisions are resolved
with equality on the stored keys. -/
def checkJobCover (t : CoverTable) (jobs : List CosetJob) : Bool :=
  let index := Std.HashSet.ofList (jobs.map fun j => jobIndex (jobKey j.representative))
  let views := axialSymmetries.map fun s => (s, axialJobView s)
  middleMasks.all fun m =>
    let prepared := views.map fun (s, view) => (s, view, axialPrepare view.edge m)
    flipMasks.all fun f =>
      if t.selected (m, f) then
        (twistVectors 7).all fun b =>
          let twists := extendTwists b
          prepared.any fun (_, v, e) => index.contains (jobIndex (e.key f, v.twist twists))
      else true

theorem checkJobCover_sound {t : CoverTable} {jobs : List CosetJob}
    (h : checkJobCover t jobs = true) (w : List Turn)
    (hselected : t.selected (wordEdgePattern w).coverKey = true) :
    ∃ s ∈ axialSymmetries, ∃ j ∈ jobs,
      axialJobKey s (wordEdgePattern w).coverKey (cornerTwistKey w) = jobKey j.representative := by
  let p := wordEdgePattern w
  let m := packFamily p .y
  let f := packFlips p
  have hm := mem_middleMasks m (packFamily_four p (wordEdgePattern_valid w) .y)
  have hf := mem_flipMasks f (packFlips_even p (wordEdgePattern_valid w))
  unfold checkJobCover at h
  have ht := List.all_eq_true.mp (List.all_eq_true.mp h m hm) f hf
  change t.selected (m, f) = true at hselected
  simp only [hselected, ite_true] at ht
  obtain ⟨view, hview, hmem⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp ht _ (mem_twistVectors (cornerTwistKey w)))
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hview
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem] at hmem
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hmem
  exact ⟨s, hs, j, hj, jobIndex_injective he.symm⟩

end Rubik.Cube.Odd.HTM
