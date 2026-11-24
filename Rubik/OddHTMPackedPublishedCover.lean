module

public import Rubik.OddHTMPackedJobIndex
public import Rubik.OddHTMFastAxial
public import Rubik.OddHTMBitmap
import Mathlib.Tactic

/-! Cover the published phase-one keys with a dense bitmap of solved
word representatives and their axial reorientations. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

def ValidPackedKey (key : CoverKey × TwistKey) : Prop :=
  key.1.1 ∈ middleMasks ∧ key.1.2 ∈ flipMasks

def ValidPackedKey.toKey {key : CoverKey × TwistKey} (h : ValidPackedKey key) : ValidJobKey :=
  (⟨key.1.1, List.mem_toFinset.mpr h.1⟩, ⟨key.1.2, List.mem_toFinset.mpr h.2⟩, key.2)

theorem validPackedKey_word (w : List Turn) : ValidPackedKey (jobKey w) := by
  have hw := wordEdgePattern_valid w
  exact ⟨mem_middleMasks _ (packFamily_four _ hw .y), mem_flipMasks _ (packFlips_even _ hw)⟩

theorem packedJobAddress_eq_of_valid {a b : CoverKey × TwistKey}
    (ha : ValidPackedKey a) (hb : ValidPackedKey b)
    (h : packedJobAddress a = packedJobAddress b) :
    a = b := by
  have hk : ha.toKey.rank = hb.toKey.rank :=
    Fin.ext (by rw [ValidJobKey.rank_val, ValidJobKey.rank_val]; exact h)
  exact congrArg ValidJobKey.unpack (ValidJobKey.rank_injective hk)

def packedCoverageBitmap (keys : List (CoverKey × TwistKey)) : ByteArray :=
  keys.foldl (fun bytes key => insert bytes (packedJobAddress key)) (empty 2217093120)

theorem packedCoverageBitmap_marked {keys : List (CoverKey × TwistKey)} {k : CoverKey × TwistKey}
    (h : marked (packedCoverageBitmap keys) (packedJobAddress k) = true) :
    ∃ a ∈ keys, packedJobAddress a = packedJobAddress k := by
  let valid (bytes : ByteArray) := marked bytes (packedJobAddress k) = true →
    ∃ a ∈ keys, packedJobAddress a = packedJobAddress k
  have hb : valid (packedCoverageBitmap keys) := by
    unfold packedCoverageBitmap
    apply List.foldlRecOn (motive := valid)
    · intro hfalse
      rw [marked_empty] at hfalse
      contradiction
    · intro bytes hb a ha hmarked
      rw [marked_insert] at hmarked
      rcases Bool.or_eq_true_iff.mp hmarked with hprior | hnew
      · exact hb hprior
      · exact ⟨a, ha, (of_decide_eq_true hnew).1⟩
  exact hb h

def packedWordOrbitKeys (w : List Turn) : List (CoverKey × TwistKey) :=
  let key := jobKey w
  fastAxialViews.map fun view => view.key key

theorem mem_packedWordOrbitKeys {key : CoverKey × TwistKey} {w : List Turn}
    (h : key ∈ packedWordOrbitKeys w) :
    ∃ s ∈ axialSymmetries, axialJobKey s (jobKey w).1 (jobKey w).2 = key := by
  obtain ⟨view, hv, hk⟩ := List.mem_map.mp h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
  exact ⟨s, hs, (FastAxialView.key_ofSymmetry s _).symm.trans hk⟩

def packedWordCover (words : List (List Turn)) : ByteArray :=
  packedCoverageBitmap (words.flatMap packedWordOrbitKeys)

theorem packedWordCover_sound (words : List (List Turn)) (w : List Turn)
    (h : marked (packedWordCover words) (packedJobAddress (jobKey w)) = true) :
    ∃ v ∈ words, ∃ s ∈ axialSymmetries,
      axialJobKey s (jobKey v).1 (jobKey v).2 = jobKey w := by
  obtain ⟨k, hk, he⟩ := packedCoverageBitmap_marked h
  obtain ⟨v, hv, hkv⟩ := List.mem_flatMap.mp hk
  obtain ⟨s, hs, hak⟩ := mem_packedWordOrbitKeys hkv
  obtain ⟨u, _, hkey⟩ := exists_axialWord hs v
  have hvalid : ValidPackedKey k := (hkey.trans hak) ▸ validPackedKey_word u
  exact ⟨v, hv, s, hs, hak.trans (packedJobAddress_eq_of_valid hvalid (validPackedKey_word w) he)⟩

def checkPackedPublishedCover (t : CoverTable) (coverage : ByteArray) : Bool :=
  middleMasks.all fun m => flipMasks.all fun f =>
    if t.selected (m, f) then
      (twistVectors 7).all fun b => marked coverage (packedJobAddress ((m, f), b))
    else true

theorem checkPackedPublishedCover_sound {t : CoverTable} {coverage : ByteArray}
    (h : checkPackedPublishedCover t coverage = true) (w : List Turn)
    (hselected : t.selected (wordEdgePattern w).coverKey = true) :
    marked coverage (packedJobAddress (jobKey w)) = true := by
  obtain ⟨hm, hf⟩ := validPackedKey_word w
  have hc := List.all_eq_true.mp (List.all_eq_true.mp h _ hm) _ hf
  change t.selected (jobKey w).1 = true at hselected
  simp only [hselected, ite_true] at hc
  exact List.all_eq_true.mp hc _ (mem_twistVectors (jobKey w).2)

/-- The packed cover completes the proof when the supplied, verified
representatives include every selected key up to axial symmetry. -/
theorem diameter20_of_packed_word_cover (words : List (List Turn))
    (hsolve : ∀ v ∈ words, ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action v) → SolvedBy 20 g)
    (hcover : checkPackedPublishedCover publishedCover (packedWordCover words) = true) :
    OuterDiameterLE 20 := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨s, hs, hsel⟩ := publishedEdgeCover w
  obtain ⟨u, _, hu⟩ := word_conjugate (symmetries_inv hs) w
  rw [inv_inv] at hu
  rw [reorientEdgePattern_word s hs w u hu] at hsel
  obtain ⟨v, hv, a, ha, hak⟩ := packedWordCover_sound words u
    (checkPackedPublishedCover_sound hcover u hsel)
  have hsul := solvedBy_of_axialJobKey ha hak (hsolve v hv)
  have h := solvedBy_conjugate hs hsul
  rwa [hu, show s * (s⁻¹ * eval action w * s) * s⁻¹ = eval action w by group] at h

end Rubik.Cube.Odd.HTM
