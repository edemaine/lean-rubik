module

public import Rubik.OddHTMCornerModel
public import Rubik.OddHTMVectorRank
public meta import Rubik.OddHTMCornerModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Fix a reference corner before searching the remaining corner states. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace CornerAnchor

abbrev Key := Equiv.Perm (Fin 7) × (Fin 6 → CornerTwist)

abbrev DenseKey := Fin 5040 × Fin 729

abbrev Index := Fin 3674160

def Anchored (a : CornerAction) : Prop := a.piece 0 = 0 ∧ a.twist 0 = 0

theorem anchored_iff_marker {a : CornerAction} :
    Anchored a ↔ a.onSticker (0, 0) = (0, 0) := by
  simp only [Anchored, CornerAction.onSticker, zero_add, Prod.mk.injEq]

theorem action_ext {a b : CornerAction} (hp : a.piece = b.piece) (ht : a.twist = b.twist) :
    a = b := by
  cases a
  cases b
  cases hp
  cases ht
  rfl

theorem action_eq_of_markers {a b : CornerAction}
    (h : ∀ i, a.onSticker (i, 0) = b.onSticker (i, 0)) : a = b := by
  apply action_ext
  · apply Equiv.ext
    intro i
    exact congrArg Prod.fst (h i)
  · funext i
    simpa only [CornerAction.onSticker, zero_add] using congrArg Prod.snd (h i)

theorem wordCornerAction_append (u v : List Turn) :
    wordCornerAction (u ++ v) = (wordCornerAction v).comp (wordCornerAction u) := by
  apply action_eq_of_markers
  intro i
  apply (Function.LeftInverse.injective (g := cornerCode) cornerCode_sticker)
  rw [CornerAction.comp_apply, wordCornerAction_apply, wordCornerAction_apply,
    wordCornerAction_apply, eval_append, Equiv.Perm.mul_apply]

theorem anchored_comp {a b : CornerAction} (ha : Anchored a) (hb : Anchored b) :
    Anchored (a.comp b) := by
  simp only [Anchored, CornerAction.comp, Equiv.Perm.mul_apply, hb.1, ha.1, hb.2, ha.2, zero_add,
    and_self]

def encode (a : CornerAction) : Key :=
  ((Equiv.Perm.decomposeFin a.piece).2, fun i => a.twist i.succ.succ)

def decode (k : Key) : CornerAction where
  piece := Equiv.Perm.decomposeFin.symm (0, k.1)
  twist := Fin.cases 0 (Fin.cases (-∑ i, k.2 i) k.2)
  balanced := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, zero_add]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, neg_add_cancel]

theorem decode_anchored (k : Key) : Anchored (decode k) := by
  simp only [Anchored, decode, Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cases_zero, and_self]

theorem encode_decode (k : Key) : encode (decode k) = k := by
  apply Prod.ext
  · simp only [encode, decode, Equiv.apply_symm_apply]
  · funext i
    simp only [encode, decode, Fin.cases_succ]

private theorem decompose_first (p : Equiv.Perm CornerIndex) :
    (Equiv.Perm.decomposeFin p).1 = p 0 := by
  obtain ⟨⟨i, q⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective p
  rw [Equiv.apply_symm_apply, Equiv.Perm.decomposeFin_symm_apply_zero]

private theorem twist_one {a : CornerAction} (ha : Anchored a) :
    a.twist 1 = -∑ i : Fin 6, a.twist i.succ.succ := by
  have h := a.balanced
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ha.2, zero_add, Fin.succ_zero_eq_one] at h
  exact eq_neg_of_add_eq_zero_left h

theorem encode_injective {a b : CornerAction} (ha : Anchored a) (hb : Anchored b)
    (h : encode a = encode b) : a = b := by
  have hp : (Equiv.Perm.decomposeFin a.piece).2 = (Equiv.Perm.decomposeFin b.piece).2 :=
    congrArg Prod.fst h
  have ht (i : Fin 6) : a.twist i.succ.succ = b.twist i.succ.succ :=
    congrFun (congrArg Prod.snd h) i
  apply action_ext
  · apply Equiv.Perm.decomposeFin.injective
    exact Prod.ext (by rw [decompose_first, decompose_first, ha.1, hb.1]) hp
  · funext i
    refine Fin.cases (ha.2.trans hb.2.symm) (fun j => ?_) i
    refine Fin.cases ?_ ht j
    rw [Fin.succ_zero_eq_one, twist_one ha, twist_one hb]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ht i)

theorem decode_encode {a : CornerAction} (ha : Anchored a) : decode (encode a) = a :=
  encode_injective (decode_anchored _) ha (encode_decode _)

def step (t : Turn) (k : Key) : Key := encode ((decode k).comp (generatorCornerAction t))

def twistIndex : (Fin 6 → CornerTwist) ≃ Fin 729 :=
  (Equiv.piCongrRight fun _ => (ZMod.finEquiv 3).toEquiv.symm).trans finFunctionFinEquiv

def denseKey : Key ≃ DenseKey := Equiv.prodCongr (permIndex 7) twistIndex

def rank : Key ≃ Index := denseKey.trans finProdFinEquiv

def moves : List Turn :=
  turns.filter fun t => (generatorCornerAction t).onSticker (0, 0) == (0, 0)

theorem mem_moves_anchored {t : Turn} (ht : t ∈ moves) : Anchored (generatorCornerAction t) :=
  anchored_iff_marker.mpr (beq_iff_eq.mp (List.mem_filter.mp ht).2)

private theorem cornerStickers_length : cornerStickers.length = 24 := by decide

private theorem turns_length : turns.length = 18 := rfl

private def markerAt (i : Fin 24) : CornerSticker :=
  cornerStickers[i.val]'(by simpa only [cornerStickers_length] using i.isLt)

/-- Indices of a short word taking each oriented marker to the anchor. -/
private def setupIndices : Vector (List (Fin 18)) 24 := #v[
  [], [3, 8], [5, 17], [6], [15], [0, 7],
  [8], [4, 17], [5], [7], [2, 6], [2, 15],
  [4, 8], [17], [3], [16], [0, 6], [0, 15],
  [4], [5, 8], [3, 17], [1, 6], [1, 15], [0, 16]
]

private def setupWord (i : Fin 24) : List Turn :=
  setupIndices[i.val].map fun j => turns[j.val]'(by simpa only [turns_length] using j.isLt)

set_option maxRecDepth 8192 in
private theorem setupWord_check (i : Fin 24) :
    (setupWord i).length ≤ 3 ∧ ((wordCornerAction (setupWord i)).onSticker (markerAt i) == (0, 0)) = true := by
  fin_cases i <;> decide +kernel

theorem exists_setup (w : List Turn) : ∃ v : List Turn, v.length ≤ 3 ∧ Anchored (wordCornerAction (w ++ v)) := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem
    (mem_cornerStickers ((wordCornerAction w).onSticker (0, 0)))
  let j : Fin 24 := ⟨i, cornerStickers_length ▸ hi⟩
  have hm : markerAt j = (wordCornerAction w).onSticker (0, 0) := he
  have h := setupWord_check j
  refine ⟨setupWord j, h.1, anchored_iff_marker.mpr ?_⟩
  rw [wordCornerAction_append, CornerAction.comp_apply, ← hm]
  exact beq_iff_eq.mp h.2

end CornerAnchor
end Rubik.Cube.Odd.HTM
