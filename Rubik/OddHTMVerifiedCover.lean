module

public import Rubik.OddHTMCanonicalCover
public import Rubik.OddHTMDepthFiveNineChecked
public import Rubik.OddHTMDepthFivePatchedChecked
public import Rubik.OddHTMDepthFiveProfileChecked
public import Rubik.OddHTMDepthFiveExtendedChecked
public import Rubik.OddHTMDepthFiveTenChecked
public import Rubik.OddHTMDepthFiveFollowupChecked
public import Rubik.OddHTMDepthSixSevenChecked
public import Rubik.OddHTMDepthFiveTenFollowupChecked
public meta import Rubik.OddHTMShallowCoverage
public meta import Rubik.OddHTMDepthFiveNineChecked
public meta import Rubik.OddHTMDepthFivePatchedChecked
public meta import Rubik.OddHTMDepthFiveProfileChecked
public meta import Rubik.OddHTMDepthFiveExtendedChecked
public meta import Rubik.OddHTMDepthFiveTenChecked
public meta import Rubik.OddHTMDepthFiveFollowupChecked
public meta import Rubik.OddHTMDepthSixSevenChecked
public meta import Rubik.OddHTMDepthFiveTenFollowupChecked
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Collect all checked cosets before reducing to the rest of the published cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def verifiedDiameterKeys : Std.HashSet JobIndex :=
  verifiedShallowKeys ∪ depthFiveNineKeys ∪ depthFivePatchedKeys ∪ depthFiveProfileKeys ∪
    depthFiveExtendedKeys ∪ depthFiveTenKeys ∪ depthFiveFollowupKeys ∪ depthSixSevenKeys ∪
    depthFiveTenFollowupKeys

set_option maxRecDepth 8192 in
theorem verifiedDiameterKeys_count : verifiedDiameterKeys.size = 16816 := by
  decide +native

theorem solvedBy_of_verifiedDiameterKeys (w : List Turn)
    (h : verifiedDiameterKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  simp only [verifiedDiameterKeys, Std.HashSet.contains_union, Bool.or_eq_true_iff] at h
  rcases h with (((((((hshallow | hfive) | hpatch) | hprofile) | hextended) | hten) | hfollowup) | hsix) | htenFollowup
  · exact solvedBy_of_verifiedShallowKeys w hshallow
  · exact depthFiveNine_key_solved w hfive
  · exact depthFivePatched_key_solved w hpatch
  · exact depthFiveProfile_key_solved w hprofile
  · exact depthFiveExtended_key_solved w hextended
  · exact depthFiveTen_key_solved w hten
  · exact depthFiveFollowup_key_solved w hfollowup
  · exact depthSixSeven_key_solved w hsix
  · exact depthFiveTenFollowup_key_solved w htenFollowup

theorem diameter20_of_unverified_canonical_cosets
    (hremaining : ∀ w : List Turn, publishedCover.selected (jobKey w).1 = true →
      verifiedDiameterKeys.contains (jobIndex (jobKey w)) = false →
      (∀ a ∈ axialSymmetries,
        publishedCover.selected (axialJobKey a (jobKey w).1 (jobKey w).2).1 = true →
        jobOrder (jobKey w) ≤ jobOrder (axialJobKey a (jobKey w).1 (jobKey w).2)) →
      SolvedBy 20 (eval action w)) : OuterDiameterLE 20 := by
  apply diameter20_of_remaining_canonical_published_cosets
  intro w hsel _ hleast
  cases h : verifiedDiameterKeys.contains (jobIndex (jobKey w)) with
  | false => exact hremaining w hsel h hleast
  | true => exact solvedBy_of_verifiedDiameterKeys w h

end Rubik.Cube.Odd.HTM
