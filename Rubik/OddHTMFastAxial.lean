module

public import Rubik.OddHTMAxialSolves
import Mathlib.Tactic

/-! Cache the sticker geometry of each axial symmetry for the job-key
checks. Applying a cached view only shuffles the edge bits and corner twists. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

structure FastAxialView where
  edges : Vector EdgeIndex 12
  middle : Axis
  sourceFlip : Axis → Bool
  slotFlip : EdgeMask
  corners : Vector CornerIndex 7
  scale : CornerTwist

def FastAxialView.ofSymmetry (s : PositionPerm) : FastAxialView :=
  let flip (a : Axis) := orientationBit (imageFlip s⁻¹ (familyRepresentative a))
  let x := flip .x
  let y := flip .y
  let z := flip .z
  ⟨Vector.ofFn (imagePiece s), sourceFamily s, (fun | .x => x | .y => y | .z => z),
    Network.pack (fun i => orientationBit (imageFlip s i)),
    Vector.ofFn (fun i => (cornerImage s i.castSucc).1), axialCornerScale s⁻¹⟩

def FastAxialView.key (view : FastAxialView) (key : CoverKey × TwistKey) : CoverKey × TwistKey :=
  let pieces (i : EdgeIndex) := view.edges[i.val]
  let pattern : PackedEdges := ⟨~~~key.1.1, key.1.1, 0, 0⟩
  let correction := shuffleMask pieces (familyFlipMask view.sourceFlip pattern) ^^^ view.slotFlip
  ((shuffleMask pieces (pattern.family view.middle), shuffleMask pieces key.1.2 ^^^ correction),
    fun i => view.scale * extendTwists key.2 view.corners[i.val])

theorem FastAxialView.key_ofSymmetry (s : PositionPerm) (k : CoverKey × TwistKey) :
    (ofSymmetry s).key k = axialJobKey s k.1 k.2 := by
  simp only [key, ofSymmetry, Vector.getElem_ofFn, Fin.eta, axialJobKey, axialJobView,
    axialPrepare, CoverView.prepare, PreparedCoverView.key, coverView, maskLookup_table]
  apply Prod.ext
  · rfl
  · funext i
    simp only [AxialJobView.twist, Vector.getElem_ofFn, Fin.eta]

def fastAxialViews : List FastAxialView := axialSymmetries.map FastAxialView.ofSymmetry

def fastAxialOrbitKeys (key : CoverKey × TwistKey) : List JobIndex :=
  fastAxialViews.map fun view => jobIndex (view.key key)

theorem fastAxialOrbitKeys_eq (key : CoverKey × TwistKey) :
    fastAxialOrbitKeys key = axialSymmetries.map (fun s => jobIndex (axialJobKey s key.1 key.2)) := by
  simp only [fastAxialOrbitKeys, fastAxialViews, List.map_map, Function.comp_def,
    FastAxialView.key_ofSymmetry]

theorem solvedBy_of_fastAxialOrbitKeys {base other : List Turn} {budget : Nat}
    (hkey : jobIndex (jobKey other) ∈ fastAxialOrbitKeys (jobKey base))
    (hsolve : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action base) → SolvedBy budget g) :
    SolvedBy budget (eval action other) := by
  rw [fastAxialOrbitKeys_eq] at hkey
  obtain ⟨s, hs, hk⟩ := List.mem_map.mp hkey
  exact solvedBy_of_axialJobKey hs (jobIndex_injective hk) hsolve

end Rubik.Cube.Odd.HTM
