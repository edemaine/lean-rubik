module

public import Rubik.OddHTMKernelCubeOrder
public import Rubik.OddHTMVerify
public import Rubik.OddOrientation
import Rubik.OddHTMCornerDiameter
import Rubik.OddHTMPackedWordCertificate
import Rubik.OddHTMDiameterTailData
import Rubik.OddHTMDiameterPairData
import Rubik.OddHTMDiameterTripleData
import Rubik.OddHTMDiameterFinishData
import Rubik.OddHTMDiameterJointPart0
import Rubik.OddHTMDiameterJointPart1
import Rubik.OddHTMDiameterJointPart2
import Rubik.OddHTMDiameterJointPart3
import Rubik.OddHTMDiameterJointPart4
import Rubik.OddHTMDiameterJointPart5
import Rubik.OddHTMDiameterJointPart6
import Rubik.OddHTMDiameterJointPart7
import Rubik.OddHTMDiameterJointPart8
import Mathlib.Tactic

/-! A stabilizer chain gives a short certificate for a uniform 3×3×3 face-turn
bound. Products of the representatives exhaust the cube group by cardinality. -/

public section

namespace Rubik.Cube.Odd.HTM

open WordCertificate

private abbrev WordLevel := Fin 54 × List (List (Fin 18))

/-- Each row records a sticker pivot and words taking it to distinct images.
The words at later levels fix this pivot. The words were found offline by matching the images of earlier pivots. -/
private def wordLevels : List WordLevel :=
  [ (20,
      [ [],
        [3],
        [4],
        [5],
        [9],
        [10],
        [11],
        [15],
        [16],
        [17],
        [3, 6],
        [3, 7],
        [3, 8],
        [3, 15],
        [3, 16],
        [3, 17],
        [4, 6],
        [4, 8],
        [4, 12],
        [4, 14],
        [5, 12],
        [5, 9],
        [5, 11],
        [5, 14] ]),
    (23,
      [ [],
        [12],
        [13],
        [14],
        [12, 0],
        [12, 1],
        [12, 2],
        [13, 6],
        [12, 2, 14],
        [13, 0],
        [13, 1],
        [13, 2],
        [13, 7],
        [13, 8],
        [14, 6],
        [14, 8],
        [12, 2, 7],
        [12, 2, 8],
        [12, 2, 13],
        [13, 6, 2],
        [13, 0, 14] ]),
    (28,
      [ [],
        [6],
        [7],
        [8],
        [7, 0],
        [7, 1],
        [7, 2],
        [8, 0, 8],
        [6, 14, 1, 12],
        [7, 2, 8],
        [8, 0],
        [8, 0, 6],
        [8, 1],
        [8, 2],
        [12, 7, 14],
        [7, 2, 6],
        [7, 2, 7],
        [8, 0, 7] ]),
    (31,
      [ [],
        [6, 0, 8],
        [6, 1, 8],
        [6, 0, 8, 1],
        [14, 0, 12],
        [14, 2, 12],
        [6, 2, 8, 0],
        [6, 12, 7, 14, 8],
        [6, 2, 8],
        [8, 1, 8, 1, 6],
        [6, 1, 8, 14, 1, 12],
        [14, 1, 12],
        [12, 1, 12, 1, 14],
        [7, 14, 2, 12, 8],
        [6, 1, 14, 0, 12, 7] ]),
    (41,
      [ [],
        [0],
        [1],
        [2],
        [0, 7, 1, 8, 1, 7],
        [13, 1, 14, 1, 13],
        [7, 1, 6, 1, 7],
        [0, 13, 1, 14, 1, 13],
        [0, 7, 1, 6, 1, 7],
        [7, 1, 8, 1, 7],
        [13, 1, 12, 1, 13],
        [0, 13, 1, 12, 1, 13] ]),
    (44,
      [ [],
        [12, 8, 14, 2, 8, 0, 6],
        [12, 11, 17, 9, 3, 7, 14, 7],
        [8, 2, 6, 0, 12, 6, 14],
        [12, 0, 14, 2, 8, 14, 6],
        [8, 12, 6, 0, 12, 2, 14],
        [0, 12, 11, 17, 3, 9, 15],
        [17, 11, 5, 15, 9, 14, 2],
        [12, 6, 5, 11, 15, 9, 14, 8] ]),
    (49,
      [ [],
        [13, 4, 11, 12, 3, 12, 3, 11, 15, 8],
        [2, 14, 6, 4, 12, 3, 17, 0, 8, 16, 8],
        [6, 17, 9, 5, 14, 5, 14, 9, 4, 13],
        [7, 12, 2, 11, 17, 7, 4, 11, 5, 15],
        [17, 3, 6, 1, 9, 5, 12, 1, 16, 6] ]),
    (52,
      [ [] ]),
    (3,
      [ [],
        [14, 17, 5, 12, 15, 9],
        [2, 5, 11, 3, 0, 15],
        [4, 8, 1, 4, 11, 1],
        [0, 3, 6, 2, 5, 15],
        [0, 3, 10, 2, 5, 13],
        [12, 11, 17, 14, 3, 15],
        [0, 4, 8, 1, 4, 11, 0],
        [5, 14, 0, 3, 11, 2],
        [0, 3, 7, 2, 5, 16],
        [4, 12, 1, 4, 15, 1],
        [1, 14, 1, 4, 17, 4],
        [3, 6, 2, 5, 15, 0],
        [2, 12, 4, 1, 15, 4, 2],
        [1, 4, 7, 1, 4, 10],
        [17, 5, 12, 15, 9, 14],
        [0, 8, 2, 5, 17, 3],
        [0, 3, 8, 2, 5, 17],
        [1, 6, 1, 4, 9, 4],
        [1, 3, 6, 1, 4, 9, 3],
        [16, 6, 15, 12, 3, 15, 14],
        [9, 12, 15, 1, 16, 13, 3, 15, 12],
        [13, 17, 5, 13, 16, 2, 17],
        [1, 4, 6, 1, 4, 9] ]),
    (5,
      [ [],
        [0, 3, 13, 2, 5, 7],
        [6, 9, 0, 8, 11, 14],
        [0, 3, 12, 2, 5, 8],
        [9, 2, 6, 9, 17, 10, 8],
        [13, 6, 13, 16, 9, 16],
        [15, 9, 14, 17, 5, 12],
        [7, 10, 15, 7, 10, 12],
        [17, 9, 13, 16, 7, 17, 14, 2, 14],
        [2, 5, 6, 0, 3, 14],
        [8, 11, 3, 6, 9, 12],
        [2, 5, 8, 0, 3, 12],
        [5, 8, 0, 3, 12, 2],
        [1, 13, 1, 13, 1, 13],
        [6, 11, 5, 11, 8, 15, 10],
        [13, 8, 13, 16, 11, 16],
        [2, 6, 0, 3, 14, 5],
        [1, 5, 8, 0, 3, 12, 0],
        [7, 10, 17, 7, 10, 14],
        [13, 8, 12, 15, 5, 17, 12],
        [16, 11, 13, 16, 8, 13],
        [14, 16, 3, 16, 13, 0, 14] ]),
    (8,
      [ [],
        [8, 2, 7, 10, 5, 10, 8],
        [8, 0, 6, 9, 15, 11],
        [8, 12, 15, 5, 14, 17],
        [13, 16, 11, 13, 16, 8],
        [11, 17, 9, 6, 3, 8],
        [7, 9, 12, 7, 10, 15, 9],
        [6, 10, 5, 10, 7, 2, 6],
        [1, 7, 1, 7, 1, 7],
        [7, 9, 14, 8, 11, 5, 8],
        [6, 13, 16, 9, 13, 16],
        [8, 2, 6, 9, 17, 11],
        [17, 0, 14, 17, 9, 16, 12],
        [6, 3, 8, 11, 17, 9],
        [9, 15, 8, 11, 0, 6],
        [6, 12, 15, 3, 14, 17],
        [13, 16, 9, 13, 16, 6],
        [15, 3, 12, 15, 11, 16, 14],
        [9, 17, 7, 10, 13, 9, 6, 0, 6],
        [6, 5, 8, 11, 15, 9] ]),
    (10,
      [ [],
        [6, 0, 9, 6, 15, 11, 7],
        [6, 2, 8, 11, 12, 9],
        [13, 15, 9, 14, 17, 5, 14],
        [17, 6, 12, 15, 3, 14],
        [7, 11, 17, 9, 6, 3, 6],
        [9, 14, 8, 11, 5, 6],
        [11, 12, 6, 9, 2, 8],
        [8, 5, 6, 9, 14, 11],
        [15, 8, 14, 17, 0, 12],
        [6, 0, 8, 11, 14, 9],
        [14, 2, 16, 13, 5, 16, 14],
        [8, 10, 3, 7, 10, 0, 8],
        [7, 9, 15, 8, 11, 0, 8],
        [13, 17, 11, 12, 15, 2, 12],
        [12, 16, 5, 13, 16, 2, 12],
        [8, 3, 8, 11, 16, 10, 7, 14, 11],
        [8, 3, 6, 9, 12, 11] ]),
    (18,
      [ [],
        [2, 14, 17, 11, 12, 15],
        [0, 14, 17, 9, 12, 15],
        [10, 0, 6, 9, 15, 9, 8],
        [3, 12, 15, 11, 14, 17],
        [0, 13, 16, 3, 13, 16],
        [5, 8, 11, 15, 9, 6],
        [6, 11, 17, 11, 8, 2, 10],
        [2, 13, 16, 5, 13, 16],
        [8, 11, 17, 9, 6, 3],
        [1, 14, 17, 10, 12, 15],
        [3, 13, 16, 0, 13, 16],
        [8, 9, 14, 9, 6, 0, 10],
        [3, 6, 9, 12, 8, 11],
        [6, 9, 14, 7, 10, 16, 9, 6, 3],
        [1, 13, 16, 4, 13, 16] ]),
    (26,
      [ [],
        [1, 12, 15, 7, 14, 17],
        [7, 14, 17, 1, 12, 15],
        [7, 2, 7, 10, 5, 10],
        [7, 0, 7, 10, 3, 10],
        [2, 12, 15, 6, 14, 17],
        [6, 11, 12, 9, 6, 2, 7],
        [0, 12, 15, 8, 14, 17],
        [7, 2, 6, 9, 17, 11, 6],
        [10, 3, 7, 10, 0, 7],
        [10, 5, 7, 10, 2, 7],
        [12, 15, 6, 14, 17, 2],
        [10, 5, 7, 10, 1, 6, 9, 17, 11, 6],
        [8, 9, 15, 11, 8, 0, 7] ]),
    (39,
      [ [],
        [0, 7, 10, 4, 7, 10, 0],
        [2, 6, 9, 17, 8, 11],
        [0, 7, 10, 3, 7, 10],
        [13, 8, 11, 14, 9, 6, 0, 13],
        [8, 11, 14, 6, 9, 0],
        [6, 9, 15, 9, 6, 5, 10, 7],
        [8, 11, 12, 7, 10, 16, 11, 8, 0],
        [7, 10, 5, 7, 10, 2],
        [7, 10, 3, 7, 10, 0],
        [0, 6, 9, 15, 8, 11],
        [6, 9, 17, 8, 11, 2] ]),
    (47,
      [ [],
        [13, 10, 5, 16, 10, 13, 0, 7],
        [6, 14, 2, 5, 7, 3, 0, 14, 8],
        [8, 1, 10, 17, 4, 10, 1, 12, 8],
        [13, 10, 3, 16, 10, 13, 2, 7],
        [6, 4, 10, 17, 10, 4, 7, 12, 6],
        [3, 14, 17, 7, 12, 15, 3],
        [5, 17, 14, 7, 15, 12, 5],
        [2, 16, 7, 10, 3, 11, 8, 17, 4, 11, 8, 0],
        [6, 14, 1, 10, 4, 15, 10, 1, 6] ]),
    (13,
      [ [],
        [4, 6, 9, 13, 8, 11],
        [1, 12, 6, 9, 2, 16, 0, 11, 8, 14],
        [1, 6, 9, 16, 8, 11],
        [16, 2, 6, 9, 17, 4, 15, 11, 8, 0],
        [4, 12, 8, 11, 3, 16, 5, 9, 6, 14],
        [1, 7, 10, 4, 7, 10],
        [16, 5, 6, 9, 14, 4, 10, 7, 15, 9, 6, 5] ]),
    (15,
      [ [],
        [14, 2, 5, 6, 1, 8, 3, 0, 12, 1],
        [1, 8, 11, 13, 6, 9],
        [5, 6, 9, 14, 1, 12, 11, 8, 3, 13],
        [11, 13, 9, 6, 1, 8],
        [13, 6, 1, 16, 11, 4, 9, 16, 1, 8, 13, 2, 6, 14, 7, 12, 8, 0] ]),
    (34,
      [ [],
        [1, 6, 1, 8, 13, 1, 8, 13, 6, 1, 12, 0, 9, 1, 11, 2, 12] ]) ]

private def wordAction (w : List (Fin 18)) : PositionPerm :=
  eval action (w.map turnAt)

private def chain (levels : List WordLevel) : StabilizerChain :=
  levels.map fun l => ⟨stickerAt l.1, l.2.map wordAction⟩

/-- Each number stores one move's sticker images as 54 base-64 digits. -/
private def packedMoves : Vector ℕ 18 := #v[
  23877037427741493287229283495807742794283035825231728927547305417142510618413305044671337776029760,
  22775263451764514870169379200099266075116747266690995409479395074416849615565577180946806648610880,
  26589368807952771503365818883883544179866364792976029897656479416340761265434075291167126570410048,
  28742452913697144288373222293550879147511777618167792925773704256876724515272330726047320426422336,
  28742452913697144288373222293550879147498826327321353437409936483982798891562095264543568695140416,
  28742452913697144288373222293550879147543660920317756681381363374716260401970941125296194522456128,
  26047260120429747424522194154118931412453134213674378095245346435369786114756058624678467411386432,
  15723115777612954143082118773820335849954982697925317480864944194728382298309617400384219398283328,
  16282834869581190747287381517001902221997706095982229970024495439601371060972194627020656051232832,
  28742452913697134713124918732054427288103339199581556738398498593202324526398426809877579977728064,
  28742452913697098034396090011909713389510479740174062711013057592160608223377758669105241473163328,
  28742452913697100022917764417374525589987635671275448813492903224516994436797304228167542428672064,
  17342352183163220392171772186950014676622891510862944511394414057189462094030041892958662145351744,
  13010798883085528735395957179248331468404261789881046266635236562902988619692051755638082927075392,
  24394472955506291277438525563964069457875228184550831150355328590634646051677596745638506102792256,
  28742409425764059671048789152032790564713116659456552413819287415423629067186903082500056582463552,
  28742392902199529955733325987455285279777980608578701530233823181928327248544867514733404973178944,
  28742436327469886785424419594664988355948503845996301742489873573269819486016636835038529989124160
]

private def packedImage (t : Fin 18) (i : Fin 54) : Fin 54 :=
  Fin.ofNat 54 ((packedMoves[t.val] / 64 ^ i.val) % 64)

private def checkPackedMove (t : Fin 18) : Bool :=
  (List.finRange 54).all fun i => packedImage t i == (moveImages t)[i.val]

set_option maxRecDepth 8192 in
private theorem checkPackedMove_true (t : Fin 18) : checkPackedMove t = true := by
  fin_cases t <;> decide +kernel

private theorem packedImage_eq (t : Fin 18) (i : Fin 54) :
    packedImage t i = (moveImages t)[i.val] :=
  beq_iff_eq.mp (List.all_eq_true.mp (checkPackedMove_true t) i (List.mem_finRange i))

/-- Replay a word on the tracked sticker index. -/
private def wordImage : List (Fin 18) → Fin 54 → Fin 54
  | [], i => i
  | t :: w, i => wordImage w (packedImage t i)

private theorem wordImage_matches (w : List (Fin 18)) (i : Fin 54) :
    stickerAt (wordImage w i) = wordAction w (stickerAt i) := by
  induction w generalizing i with
  | nil => rfl
  | cons t w ih =>
    simp only [wordImage, ih, packedImage_eq, move_matches t i, wordAction, List.map_cons,
      eval_cons, Equiv.Perm.mul_apply]

private def checkLevels : List WordLevel → Bool
  | [] => true
  | l :: ls =>
    decide ((l.2.map fun w => wordImage w l.1).Nodup) &&
      (ls.flatMap Prod.snd).all (fun w => wordImage w l.1 == l.1) &&
      checkLevels ls

private theorem checkLevels_sound (levels : List WordLevel) (h : checkLevels levels = true) :
    StabilizerChain.separated (chain levels) = true := by
  induction levels with
  | nil => rfl
  | cons l ls ih =>
    simp only [checkLevels, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hn, hf⟩, ht⟩ := h
    simp only [chain, List.map_cons, StabilizerChain.separated, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨?_, ?_⟩, ih ht⟩
    · have himages :
          ((l.2.map wordAction).map fun p => (p (stickerAt l.1)).val) =
            (l.2.map fun w => wordImage w l.1).map (fun i => (stickerAt i).val) := by
        simp only [List.map_map, Function.comp_def, wordImage_matches]
      rw [himages]
      exact hn.map (fun _ _ he => stickerAt_injective (Subtype.ext he))
    · intro p hp
      obtain ⟨level, hm, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hm
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
      have he := wordImage_matches w l.1
      rw [beq_iff_eq.mp (hf w (List.mem_flatMap.mpr ⟨row, hr, hw⟩))] at he
      exact beq_iff_eq.mpr (congrArg Subtype.val he.symm)

private def levelBudget (l : WordLevel) : ℕ :=
  (l.2.map List.length).foldr max 0

private def budget (levels : List WordLevel) : ℕ :=
  (levels.map levelBudget).sum

private theorem le_foldr_max_of_mem {n : ℕ} {ns : List ℕ} (h : n ∈ ns) :
    n ≤ ns.foldr max 0 := by
  induction ns with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem word_of_products (levels : List WordLevel) {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain levels)) :
    ∃ w : List Turn, w.length ≤ budget levels ∧ eval action w = p := by
  induction levels generalizing p with
  | nil =>
    change p = 1 at hp
    subst p
    exact ⟨[], by decide, eval_nil _⟩
  | cons l levels ih =>
    obtain ⟨r, hr, q, hq, rfl⟩ := hp
    change r ∈ l.2.map wordAction at hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := ih hq
    refine ⟨v ++ u.map turnAt, ?_, eval_append _ _ _⟩
    have hul : u.length ≤ levelBudget l :=
      le_foldr_max_of_mem (List.mem_map_of_mem hu)
    simpa only [List.length_append, List.length_map, budget, List.map_cons, List.sum_cons,
      Nat.add_comm (levelBudget l)] using Nat.add_le_add hv hul

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_wordLevels : checkLevels wordLevels = true := by
  decide +kernel

private theorem cubeGroup_eq_products :
    (cubeGroup : Set PositionPerm) = StabilizerChain.products (chain wordLevels) := by
  have hsub : StabilizerChain.products (chain wordLevels) ⊆ (cubeGroup : Set PositionPerm) := by
    intro p hp
    obtain ⟨w, _, rfl⟩ := word_of_products wordLevels hp
    exact word_mem_cubeGroup w
  have horder : StabilizerChain.order (chain wordLevels) = 43252003274489856000 := by
    decide +kernel
  have hcard : Nat.card (StabilizerChain.products (chain wordLevels)) = Nat.card cubeGroup :=
    (StabilizerChain.order_products _ (checkLevels_sound _ check_wordLevels)).trans
      (horder.trans cubeGroup_order.symm)
  have : Finite cubeGroup := Nat.finite_of_card_ne_zero (by rw [cubeGroup_order]; decide)
  exact (Set.eq_of_subset_of_ncard_le hsub (show Nat.card cubeGroup ≤ _ from hcard.ge)
    (Set.toFinite _)).symm

/-- Once a position fixes the pivots in a prefix, its product representation
uses the identity at those levels. -/
private theorem products_drop_fixed {earlier suffix : StabilizerChain} {p : PositionPerm}
    (hc : StabilizerChain.separated (earlier ++ suffix) = true)
    (hi : ∀ l ∈ earlier, (1 : PositionPerm) ∈ l.reps)
    (hp : p ∈ StabilizerChain.products (earlier ++ suffix))
    (hf : ∀ l ∈ earlier, p l.pivot = l.pivot) :
    p ∈ StabilizerChain.products suffix := by
  induction earlier generalizing p with
  | nil => exact hp
  | cons l ls ih =>
    simp only [List.cons_append, StabilizerChain.separated, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨hn, htail⟩, hs⟩ := hc
    obtain ⟨r, hr, q, hq, rfl⟩ := hp
    have hqfix : q l.pivot = l.pivot :=
      StabilizerChain.products_fix _ (fun g hg => Subtype.ext (beq_iff_eq.mp (htail g hg))) hq
    have hrfix := hf l (List.mem_cons_self)
    rw [Equiv.Perm.mul_apply, hqfix] at hrfix
    have hrone : r = 1 :=
      List.inj_on_of_nodup_map hn hr (hi l List.mem_cons_self) (congrArg Subtype.val hrfix)
    subst r
    rw [one_mul] at hf ⊢
    exact ih hs (fun l hl => hi l (List.mem_cons_of_mem _ hl)) hq
      (fun l hl => hf l (List.mem_cons_of_mem _ hl))

private theorem products_split {first last : StabilizerChain} {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (first ++ last)) :
    ∃ r ∈ StabilizerChain.products first, ∃ q ∈ StabilizerChain.products last, r * q = p := by
  induction first generalizing p with
  | nil => exact ⟨1, rfl, p, hp, one_mul _⟩
  | cons l ls ih =>
    obtain ⟨r, hr, t, ht, rfl⟩ := hp
    obtain ⟨s, hs, q, hq, rfl⟩ := ih ht
    exact ⟨r * s, ⟨r, hr, s, hs, rfl⟩, q, hq, mul_assoc _ _ _⟩

private theorem chain_split (levels : List WordLevel) (k : ℕ) :
    chain (levels.take k) ++ chain (levels.drop k) = chain levels := by
  simpa only [chain, List.map_append] using congrArg chain (List.take_append_drop k levels)

private theorem wordLevels_identity : wordLevels.all (fun l => decide ([] ∈ l.2)) = true := by
  decide +kernel

private theorem wordAction_mem_products (w : List Turn) :
    eval action w ∈ StabilizerChain.products (chain wordLevels) := by
  rw [← cubeGroup_eq_products]
  exact word_mem_cubeGroup _

private theorem wordLevels_drop_fixed (k : ℕ) {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain wordLevels))
    (hf : ∀ l ∈ wordLevels.take k, p (stickerAt l.1) = stickerAt l.1) :
    p ∈ StabilizerChain.products (chain (wordLevels.drop k)) := by
  have hsep : StabilizerChain.separated (chain (wordLevels.take k) ++ chain (wordLevels.drop k)) =
      true := by
    rw [chain_split]
    exact checkLevels_sound _ check_wordLevels
  have hi : ∀ l ∈ chain (wordLevels.take k), (1 : PositionPerm) ∈ l.reps := by
    intro l hl
    obtain ⟨wl, hw, rfl⟩ := List.mem_map.mp hl
    have hempty := of_decide_eq_true
      (List.all_eq_true.mp wordLevels_identity wl (List.mem_of_mem_take hw))
    exact List.mem_map.mpr ⟨[], hempty, rfl⟩
  have hfix : ∀ l ∈ chain (wordLevels.take k), p l.pivot = l.pivot := by
    intro l hl
    obtain ⟨wl, hw, rfl⟩ := List.mem_map.mp hl
    exact hf wl hw
  exact products_drop_fixed hsep hi (by rwa [chain_split]) hfix

private theorem corner_pivots :
    (wordLevels.take 8).all (fun l =>
      (cornerSticker (cornerCode (stickerAt l.1))).val == (stickerAt l.1).val) = true := by
  decide +kernel

private def cornerIndices : List (Fin 54) :=
  [19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 52, 53]

private def wordsUpToTwo : List (List (Fin 18)) :=
  [] :: (List.finRange 18).flatMap fun t => [t] :: (List.finRange 18).map fun u => [t, u]

private theorem wordsUpToTwo_length {w : List (Fin 18)} (h : w ∈ wordsUpToTwo) :
    w.length ≤ 2 := by
  have ht : wordsUpToTwo.all (fun v => decide (v.length ≤ 2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ht w h)

set_option maxRecDepth 16384 in
private theorem short_corner_setup (w : List Turn) :
    ∃ v : List Turn, v.length ≤ 2 ∧ CornerAnchor.Anchored (wordCornerAction (w ++ v)) := by
  have hmarkers : cornerStickers.all (fun c => cornerIndices.any fun i =>
      (stickerAt i).val == (cornerSticker c).val) = true := by decide +kernel
  have hwords : cornerIndices.all (fun i => wordsUpToTwo.any fun v => wordImage v i == 28) =
      true := by decide +kernel
  have hanchor : stickerAt 28 = cornerSticker (0, 0) := by
    apply Subtype.ext
    decide +kernel
  let marker := (wordCornerAction w).onSticker (0, 0)
  obtain ⟨i, hi, hs⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp hmarkers marker (mem_cornerStickers marker))
  have hs' : stickerAt i = cornerSticker marker := Subtype.ext (beq_iff_eq.mp hs)
  obtain ⟨v, hv, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hwords i hi)
  refine ⟨v.map turnAt, by simpa only [List.length_map] using wordsUpToTwo_length hv,
    CornerAnchor.anchored_iff_marker.mpr ?_⟩
  rw [CornerAnchor.wordCornerAction_append, CornerAction.comp_apply]
  apply cornerSticker_injective
  rw [wordCornerAction_apply]
  change wordAction v (cornerSticker marker) = cornerSticker (0, 0)
  rw [← hs', ← wordImage_matches, beq_iff_eq.mp he, hanchor]

private theorem corner_solve_thirteen (w : List Turn) :
    ∃ u : List Turn, u.length ≤ 13 ∧
      ∀ e : CornerSticker, eval action (w ++ u) (cornerSticker e) = cornerSticker e := by
  obtain ⟨s, hs, hfixed⟩ := short_corner_setup w
  obtain ⟨v, hv, haction⟩ := CornerAnchor.exists_word hfixed
  refine ⟨s ++ undo inverseTurn v, by rw [List.length_append, undo_length]; omega, ?_⟩
  intro e
  rw [← List.append_assoc, eval_append, Equiv.Perm.mul_apply,
    eval_undo action inverseTurn inverseTurn_action, ← wordCornerAction_apply,
    ← haction, wordCornerAction_apply]
  exact (eval action v).symm_apply_apply _

private theorem corner_solved_in_edge_chain (w : List Turn) :
    ∃ u : List Turn, u.length ≤ 13 ∧
      eval action (w ++ u) ∈ StabilizerChain.products (chain (wordLevels.drop 8)) := by
  obtain ⟨u, hlen, hfix⟩ := corner_solve_thirteen w
  refine ⟨u, hlen, wordLevels_drop_fixed 8 (wordAction_mem_products _) ?_⟩
  intro l hl
  have he := Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp corner_pivots l hl))
  have h := hfix (cornerCode (stickerAt l.1))
  rw [he] at h
  exact h

/-! The final four stabilizer levels have 960 positions. Check a short
word for each position and use cardinality to certify coverage. -/

private def tailStart := 15

private def fixedPivots : List (Fin 54) := [20, 23, 28, 31, 41, 44, 49, 52, 3, 5, 8, 10, 18, 26, 39]

private theorem fixedPivots_eq :
    (wordLevels.take tailStart).map Prod.fst = fixedPivots := by
  decide +kernel

private def tailKey (image : Fin 54 → Fin 54) : ℕ :=
  ([47, 13, 15, 34] : List (Fin 54)).foldr (fun i key => (image i).val + 64 * key) 0

private def tailWord (entry : DiameterTail.Entry) : List (Fin 18) :=
  decodeWord entry.turnCount entry.turnCodes

private def tailImage (entry : DiameterTail.Entry) : Fin 54 → Fin 54 :=
  applyPackedWord entry.turnCount entry.turnCodes

private theorem tailImage_matches (entry : DiameterTail.Entry) (i : Fin 54) :
    stickerAt (tailImage entry i) = wordAction (tailWord entry) (stickerAt i) := by
  rw [tailImage, applyPackedWord_eq]
  exact word_matches _ i

private def checkTailEntry (entry : DiameterTail.Entry) : Bool :=
  decide (entry.turnCount ≤ 16) &&
    fixedPivots.all (fun i => tailImage entry i == i) &&
    (tailKey (tailImage entry) == entry.key)

private def tailEntries : List DiameterTail.Entry := DiameterTail.batches.toList.flatten

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem tailBatch_checked (i : Fin 30) :
    DiameterTail.batches[i.val].all checkTailEntry = true := by
  fin_cases i <;> decide +kernel

private theorem tailEntry_checked {entry : DiameterTail.Entry} (h : entry ∈ tailEntries) :
    entry.turnCount ≤ 16 ∧ (∀ i ∈ fixedPivots, tailImage entry i = i) ∧
      tailKey (tailImage entry) = entry.key := by
  obtain ⟨batch, hb, he⟩ := List.mem_flatten.mp h
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  let i : Fin 30 := ⟨j, by simpa only [Vector.length_toList] using hj⟩
  have hbatch := tailBatch_checked i
  simp only [show i.val = j from rfl] at hbatch
  simpa only [checkTailEntry, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    and_assoc] using List.all_eq_true.mp hbatch entry he

private theorem tailKeys_nodup : (tailEntries.map DiameterTail.Entry.key).Nodup :=
  (List.sortedLT_iff_isChain.mpr (by decide +kernel)).nodup

private def tailEntry (i : Fin tailEntries.length) : DiameterTail.Entry := tailEntries[i.val]

private theorem tailEntry_mem (i : Fin tailEntries.length) : tailEntry i ∈ tailEntries :=
  List.getElem_mem i.isLt

private theorem tailAction_injective :
    Function.Injective (fun i => wordAction (tailWord (tailEntry i))) := by
  intro i j hij
  change wordAction (tailWord (tailEntry i)) = wordAction (tailWord (tailEntry j)) at hij
  have hi := (tailEntry_checked (tailEntry_mem i)).2.2
  have hj := (tailEntry_checked (tailEntry_mem j)).2.2
  have he : tailImage (tailEntry i) = tailImage (tailEntry j) := by
    funext s
    apply stickerAt_injective
    rw [tailImage_matches, tailImage_matches, hij]
  have hk : (tailEntry i).key = (tailEntry j).key := by rw [← hi, ← hj, he]
  apply Fin.ext
  apply (tailKeys_nodup.getElem_inj_iff (i := i.val) (j := j.val)
    (hi := by simp [i.isLt]) (hj := by simp [j.isLt])).mp
  simpa only [List.getElem_map, tailEntry] using hk

private theorem tailEntry_mem_products (i : Fin tailEntries.length) :
    wordAction (tailWord (tailEntry i)) ∈ StabilizerChain.products (chain (wordLevels.drop tailStart)) := by
  apply wordLevels_drop_fixed tailStart (wordAction_mem_products _)
  intro l hl
  have hmem : l.1 ∈ fixedPivots := fixedPivots_eq ▸ List.mem_map_of_mem hl
  have hfix := (tailEntry_checked (tailEntry_mem i)).2.1 _ hmem
  change wordAction (tailWord (tailEntry i)) (stickerAt l.1) = stickerAt l.1
  rw [← tailImage_matches, hfix]

private theorem tail_entry_of_products {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop tailStart))) :
    ∃ e ∈ tailEntries, wordAction (tailWord e) = p := by
  let encode (i : Fin tailEntries.length) := wordAction (tailWord (tailEntry i))
  let products := StabilizerChain.products (chain (wordLevels.drop tailStart))
  have hsub : Set.range encode ⊆ products := by
    rintro _ ⟨i, rfl⟩
    exact tailEntry_mem_products i
  have hsep : checkLevels (wordLevels.drop tailStart) = true := by decide +kernel
  have hcard : products.ncard = tailEntries.length := by
    change Nat.card (StabilizerChain.products _) = _
    rw [StabilizerChain.order_products _ (checkLevels_sound _ hsep)]
    decide +kernel
  have : Finite (Sticker 0) := Finite.of_surjective stickerAt stickerAt_surjective
  have heq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_range_of_injective tailAction_injective, Nat.card_fin, hcard]) (Set.toFinite _)
  have hpRange : p ∈ Set.range encode := by rwa [heq]
  obtain ⟨i, hi⟩ := hpRange
  exact ⟨tailEntry i, tailEntry_mem i, hi⟩

private theorem tail_of_products {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop tailStart))) :
    ∃ w : List Turn, w.length ≤ 16 ∧ eval action w = p := by
  obtain ⟨e, he, heval⟩ := tail_entry_of_products hp
  refine ⟨(tailWord e).map turnAt, ?_, heval⟩
  simpa only [List.length_map, tailWord, decodeWord_length] using (tailEntry_checked he).1

/-- Solve the corners in fourteen moves, use seven edge stabilizer
representatives in at most sixty-four, and finish the remaining four
edge levels with a saved word of at most twenty turns. -/
theorem outerDiameter_le_98 : OuterDiameterLE 98 := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨setup, hs, hp⟩ := corner_solved_in_edge_chain w
  have hsplit := chain_split (wordLevels.drop 8) 7
  rw [List.drop_drop] at hsplit
  change _ ++ chain (wordLevels.drop tailStart) = _ at hsplit
  rw [← hsplit] at hp
  obtain ⟨m, hm, t, ht, hmt⟩ := products_split hp
  obtain ⟨middle, hmLen, hmEval⟩ := word_of_products _ hm
  obtain ⟨tail, htLen, htEval⟩ := tail_of_products ht
  have hmBudget : budget ((wordLevels.drop 8).take 7) = 64 := by decide +kernel
  rw [hmBudget] at hmLen
  refine ⟨setup ++ undo inverseTurn (tail ++ middle), ?_, ?_⟩
  · rw [List.length_append, undo_length, List.length_append]
    omega
  · calc
      eval action (setup ++ undo inverseTurn (tail ++ middle)) * eval action w =
          eval action (undo inverseTurn (tail ++ middle)) * eval action (w ++ setup) := by
        rw [eval_append, eval_append, mul_assoc]
      _ = 1 := by
        rw [eval_undo _ _ inverseTurn_action, eval_append, hmEval, htEval, hmt, inv_mul_cancel]

/-! A word that agrees with a position on several pivots can remove
those levels of the stabilizer chain together. -/

private theorem products_suffix_fixes {ls : StabilizerChain} (hc : StabilizerChain.separated ls = true)
    (k : ℕ) {p : PositionPerm} (hp : p ∈ StabilizerChain.products (ls.drop k)) :
    ∀ l ∈ ls.take k, p l.pivot = l.pivot := by
  induction ls generalizing k with
  | nil => simp
  | cons l ls ih =>
    cases k with
    | zero => simp
    | succ n =>
      simp only [StabilizerChain.separated, Bool.and_eq_true, List.all_eq_true] at hc
      simp only [List.take_succ_cons, List.mem_cons]
      rintro a (rfl | ha)
      · apply StabilizerChain.products_fix (ls.drop n) _ hp
        intro g hg
        obtain ⟨r, hr, hgr⟩ := List.mem_flatMap.mp hg
        exact Subtype.ext (beq_iff_eq.mp (hc.1.2 g
          (List.mem_flatMap.mpr ⟨r, List.mem_of_mem_drop hr, hgr⟩)))
      · exact ih hc.2 n hp a ha

private theorem suffix_fixes {k : ℕ} {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop k))) {l : WordLevel}
    (hl : l ∈ wordLevels.take k) : p (stickerAt l.1) = stickerAt l.1 := by
  have hc := checkLevels_sound _ check_wordLevels
  have hp' : p ∈ StabilizerChain.products ((chain wordLevels).drop k) := by
    simpa only [chain, List.map_drop] using hp
  exact products_suffix_fixes hc k hp' _ (by
    simpa only [chain, List.map_take] using List.mem_map_of_mem (f := fun l : WordLevel =>
      (⟨stickerAt l.1, l.2.map wordAction⟩ : StabilizerLevel)) hl)

private def blockKey (pivots : List (Fin 54)) (image : Fin 54 → Fin 54) : ℕ :=
  pivots.foldr (fun i key => (image i).val + 54 * key) 0

private theorem blockKey_agree {pivots : List (Fin 54)} {a b : Fin 54 → Fin 54}
    (h : blockKey pivots a = blockKey pivots b) {i : Fin 54} (hi : i ∈ pivots) :
    a i = b i := by
  induction pivots with
  | nil => cases hi
  | cons j js ih =>
    change (a j).val + 54 * blockKey js a = (b j).val + 54 * blockKey js b at h
    have ha := (a j).isLt
    have hb := (b j).isLt
    rcases List.mem_cons.mp hi with rfl | hj
    · exact Fin.ext (by omega)
    · exact ih (by omega) hj

private def blockWords : List WordLevel → List (List (Fin 18))
  | [] => [[]]
  | l :: ls => l.2.flatMap fun u => (blockWords ls).map fun v => v ++ u

private theorem word_of_block_products (levels : List WordLevel) {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain levels)) :
    ∃ w ∈ blockWords levels, wordAction w = p := by
  induction levels generalizing p with
  | nil =>
    change p = 1 at hp
    subst p
    exact ⟨[], by simp [blockWords], rfl⟩
  | cons l ls ih =>
    obtain ⟨r, hr, q, hq, rfl⟩ := hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := ih hq
    refine ⟨v ++ u, List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩, ?_⟩
    simp only [wordAction, List.map_append, eval_append]

private def blockKeys (levels : List WordLevel) : List ℕ :=
  (blockWords levels).map fun w => blockKey (levels.map Prod.fst) (wordImage w)

private def checkBlockEntry (bound : ℕ) (fixed pivots : List (Fin 54))
    (entry : DiameterTail.Entry) : Bool :=
  decide (entry.turnCount ≤ bound) &&
    fixed.all (fun i => tailImage entry i == i) &&
    (blockKey pivots (tailImage entry) == entry.key)

private theorem checked_entry_of_mem {n : ℕ} {data : Vector (List DiameterTail.Entry) n}
    {check : DiameterTail.Entry → Bool}
    (hc : ∀ i : Fin n, data[i.val].all check = true) {entry : DiameterTail.Entry}
    (he : entry ∈ data.toList.flatten) : check entry = true := by
  obtain ⟨batch, hb, hm⟩ := List.mem_flatten.mp he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  let i : Fin n := ⟨j, by simpa only [Vector.length_toList] using hj⟩
  have hbatch := hc i
  simp only [show i.val = j from rfl] at hbatch
  exact List.all_eq_true.mp hbatch entry hm

private theorem matching_word_drops {levels : List WordLevel} {p : PositionPerm}
    (k : ℕ) (hp : p ∈ StabilizerChain.products (chain levels))
    (word : List (Fin 18))
    (hAgree : ∀ row ∈ wordLevels.take k,
      wordAction word (stickerAt row.1) = p (stickerAt row.1)) :
    (wordAction word)⁻¹ * p ∈ StabilizerChain.products (chain (wordLevels.drop k)) := by
  apply wordLevels_drop_fixed k
  · obtain ⟨source, _, hsource⟩ := word_of_products _ hp
    have hundo : eval action (undo inverseTurn (word.map turnAt)) = (wordAction word)⁻¹ :=
      eval_undo _ _ inverseTurn_action _
    rw [← hundo, ← hsource, ← eval_append]
    exact wordAction_mem_products _
  · intro row hr
    rw [Equiv.Perm.mul_apply, ← hAgree row hr]
    exact (wordAction word).symm_apply_apply _

private theorem choose_block_entry {start width bound : ℕ}
    {entries : List DiameterTail.Entry} {p : PositionPerm}
    (hkeys : entries.map DiameterTail.Entry.key = blockKeys ((wordLevels.drop start).take width))
    (hcheck : ∀ e ∈ entries, checkBlockEntry bound ((wordLevels.take start).map Prod.fst)
      (((wordLevels.drop start).take width).map Prod.fst) e = true)
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop start))) :
    ∃ e ∈ entries, e.turnCount ≤ bound ∧
      (wordAction (tailWord e))⁻¹ * p ∈ StabilizerChain.products (chain (wordLevels.drop (start + width))) := by
  let block := (wordLevels.drop start).take width
  have htake : wordLevels.take (start + width) = wordLevels.take start ++ block := List.take_add
  have hsplit := chain_split (wordLevels.drop start) width
  rw [List.drop_drop] at hsplit
  have hp' := hp
  rw [← hsplit] at hp'
  obtain ⟨r, hr, q, hq, heq⟩ := products_split hp'
  obtain ⟨u, hu, rfl⟩ := word_of_block_products _ hr
  let key := blockKey (block.map Prod.fst) (wordImage u)
  have hk : key ∈ entries.map DiameterTail.Entry.key := by
    rw [hkeys]
    exact List.mem_map.mpr ⟨u, hu, rfl⟩
  obtain ⟨e, he, heKey⟩ := List.mem_map.mp hk
  have h := hcheck e he
  simp only [checkBlockEntry, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hlen, hf⟩, hsignature⟩ := h
  refine ⟨e, he, hlen, ?_⟩
  have hAgree (row : WordLevel) (hr : row ∈ wordLevels.take (start + width)) :
      wordAction (tailWord e) (stickerAt row.1) = p (stickerAt row.1) := by
    rw [htake, List.mem_append] at hr
    rcases hr with hr | hr
    · rw [suffix_fixes hp hr, ← tailImage_matches, hf _ (List.mem_map_of_mem hr)]
    · have himage : tailImage e row.1 = wordImage u row.1 :=
        blockKey_agree (hsignature.trans heKey) (List.mem_map_of_mem hr)
      have hmem : row ∈ wordLevels.take (start + width) := by
        rw [htake]
        exact List.mem_append_right _ hr
      have hqFix := suffix_fixes hq hmem
      rw [← heq, Equiv.Perm.mul_apply, hqFix, ← wordImage_matches u row.1,
        ← tailImage_matches, himage]
  exact matching_word_drops (start + width) hp (tailWord e) hAgree

private theorem solve_with_entry {p : PositionPerm} {levels : List WordLevel} {bound : ℕ}
    {entries : List DiameterTail.Entry}
    (h : ∃ e ∈ entries, e.turnCount ≤ bound ∧
      (wordAction (tailWord e))⁻¹ * p ∈ StabilizerChain.products (chain levels)) :
    ∃ w : List Turn, w.length ≤ bound ∧
      eval action w * p ∈ StabilizerChain.products (chain levels) := by
  obtain ⟨e, _, hlen, hrest⟩ := h
  refine ⟨undo inverseTurn ((tailWord e).map turnAt), ?_, ?_⟩
  · simpa only [undo_length, List.length_map, tailWord, decodeWord_length] using hlen
  · rw [eval_undo _ _ inverseTurn_action]
    exact hrest

private theorem solve_block {start width bound : ℕ}
    {entries : List DiameterTail.Entry} {p : PositionPerm}
    (hkeys : entries.map DiameterTail.Entry.key = blockKeys ((wordLevels.drop start).take width))
    (hcheck : ∀ e ∈ entries, checkBlockEntry bound ((wordLevels.take start).map Prod.fst)
      (((wordLevels.drop start).take width).map Prod.fst) e = true)
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop start))) :
    ∃ w : List Turn, w.length ≤ bound ∧
      eval action w * p ∈ StabilizerChain.products (chain (wordLevels.drop (start + width))) := by
  exact solve_with_entry (choose_block_entry hkeys hcheck hp)

private def pair8Fixed : List (Fin 54) := [20, 23, 28, 31, 41, 44, 49, 52]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pair8_checked (i : Fin 17) :
    DiameterPair.levels8[i.val].all (checkBlockEntry 10 pair8Fixed [3, 5]) = true := by
  fin_cases i <;> decide +kernel

private theorem choose_pair8_entry {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop 8))) :
    ∃ e ∈ DiameterPair.levels8.toList.flatten, e.turnCount ≤ 10 ∧
      (wordAction (tailWord e))⁻¹ * p ∈ StabilizerChain.products (chain (wordLevels.drop 10)) := by
  have hf : (wordLevels.take 8).map Prod.fst = pair8Fixed := by decide +kernel
  apply choose_block_entry (start := 8) (width := 2) (entries := DiameterPair.levels8.toList.flatten)
    (by decide +kernel) ?_ hp
  intro e he
  rw [hf]
  exact checked_entry_of_mem pair8_checked he

private theorem solve_pair8 {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop 8))) :
    ∃ w : List Turn, w.length ≤ 10 ∧
      eval action w * p ∈ StabilizerChain.products (chain (wordLevels.drop 10)) :=
  solve_with_entry (choose_pair8_entry hp)

private def pair10Fixed : List (Fin 54) := [20, 23, 28, 31, 41, 44, 49, 52, 3, 5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pair10_checked (i : Fin 12) :
    DiameterPair.levels10[i.val].all (checkBlockEntry 11 pair10Fixed [8, 10]) = true := by
  fin_cases i <;> decide +kernel

private theorem choose_pair10_entry {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop 10))) :
    ∃ e ∈ DiameterPair.levels10.toList.flatten, e.turnCount ≤ 11 ∧
      (wordAction (tailWord e))⁻¹ * p ∈ StabilizerChain.products (chain (wordLevels.drop 12)) := by
  have hf : (wordLevels.take 10).map Prod.fst = pair10Fixed := by decide +kernel
  apply choose_block_entry (start := 10) (width := 2) (entries := DiameterPair.levels10.toList.flatten)
    (by decide +kernel) ?_ hp
  intro e he
  rw [hf]
  exact checked_entry_of_mem pair10_checked he

private theorem solve_pair10 {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop 10))) :
    ∃ w : List Turn, w.length ≤ 11 ∧
      eval action w * p ∈ StabilizerChain.products (chain (wordLevels.drop 12)) :=
  solve_with_entry (choose_pair10_entry hp)

private def pair12Fixed : List (Fin 54) := [20, 23, 28, 31, 41, 44, 49, 52, 3, 5, 8, 10]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pair12_checked (i : Fin 7) :
    DiameterPair.levels12[i.val].all (checkBlockEntry 10 pair12Fixed [18, 26]) = true := by
  fin_cases i <;> decide +kernel

private theorem solve_pair12 {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop 12))) :
    ∃ w : List Turn, w.length ≤ 10 ∧
      eval action w * p ∈ StabilizerChain.products (chain (wordLevels.drop 14)) := by
  have hf : (wordLevels.take 12).map Prod.fst = pair12Fixed := by decide +kernel
  apply solve_block (start := 12) (width := 2) (entries := DiameterPair.levels12.toList.flatten)
    (by decide +kernel) ?_ hp
  intro e he
  rw [hf]
  exact checked_entry_of_mem pair12_checked he

private theorem solve_last_five {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop 14))) : SolvedBy 25 p := by
  have hsplit := chain_split (wordLevels.drop 14) 1
  rw [List.drop_drop] at hsplit
  change _ ++ chain (wordLevels.drop tailStart) = _ at hsplit
  rw [← hsplit] at hp
  obtain ⟨m, hm, t, ht, hmt⟩ := products_split hp
  obtain ⟨edge, he, heEval⟩ := word_of_products _ hm
  obtain ⟨tail, htLen, htEval⟩ := tail_of_products ht
  have hb : budget ((wordLevels.drop 14).take 1) = 9 := by decide +kernel
  rw [hb] at he
  refine ⟨undo inverseTurn (tail ++ edge), ?_, ?_⟩
  · rw [undo_length, List.length_append]
    omega
  · rw [eval_undo _ _ inverseTurn_action, eval_append, heEval, htEval, hmt, inv_mul_cancel]

/-- Thirteen turns solve the corners. Three pairs of edge levels take
at most 31 turns, and the final five levels take at most 25. -/
theorem outerDiameter_le_69 : OuterDiameterLE 69 := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨setup, hs, h8⟩ := corner_solved_in_edge_chain w
  obtain ⟨first, hf, h10⟩ := solve_pair8 h8
  obtain ⟨second, hg, h12⟩ := solve_pair10 h10
  obtain ⟨third, hh, h14⟩ := solve_pair12 h12
  obtain ⟨last, hl, hsolve⟩ := solve_last_five h14
  refine ⟨setup ++ first ++ second ++ third ++ last, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · simpa only [eval_append, mul_assoc] using hsolve

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem triple12_checked (i : Fin 84) :
    DiameterTriple.levels12[i.val].all (checkBlockEntry 12 pair12Fixed [18, 26, 39]) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem choose_triple_entry {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop 12))) :
    ∃ e ∈ DiameterTriple.levels12.toList.flatten, e.turnCount ≤ 12 ∧
      (wordAction (tailWord e))⁻¹ * p ∈ StabilizerChain.products (chain (wordLevels.drop tailStart)) := by
  have hf : (wordLevels.take 12).map Prod.fst = pair12Fixed := by decide +kernel
  apply choose_block_entry (start := 12) (width := 3) (entries := DiameterTriple.levels12.toList.flatten)
    (by decide +kernel) ?_ hp
  intro e he
  rw [hf]
  exact checked_entry_of_mem triple12_checked he

private theorem solve_triple12 {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop 12))) :
    ∃ w : List Turn, w.length ≤ 12 ∧
      eval action w * p ∈ StabilizerChain.products (chain (wordLevels.drop tailStart)) :=
  solve_with_entry (choose_triple_entry hp)

/-- Thirteen turns solve the corners. Two pairs and a triple of edge
levels take at most 33 turns, and the final four levels take at most 16. -/
theorem outerDiameter_le_62 : OuterDiameterLE 62 := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨setup, hs, h8⟩ := corner_solved_in_edge_chain w
  obtain ⟨first, hf, h10⟩ := solve_pair8 h8
  obtain ⟨second, hg, h12⟩ := solve_pair10 h10
  obtain ⟨third, hh, h15⟩ := solve_triple12 h12
  obtain ⟨tail, hl, htail⟩ := tail_of_products h15
  refine ⟨setup ++ first ++ second ++ third ++ undo inverseTurn tail, ?_, ?_⟩
  · simp only [List.length_append, undo_length]
    omega
  · simp only [eval_append, eval_undo _ _ inverseTurn_action, mul_assoc]
    simp only [eval_append] at htail
    rw [← htail, inv_mul_cancel]

private def finishPivots : List (Fin 54) := fixedPivots ++ [47, 13, 15, 34]

private theorem finishPivots_eq : wordLevels.map Prod.fst = finishPivots := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem tail_short_or_difficult {e : DiameterTail.Entry} (he : e ∈ tailEntries) :
    e.turnCount ≤ 14 ∨ tailWord e = tailWord DiameterFinish.difficultTail := by
  have all : tailEntries.all (fun v => decide (v.turnCount ≤ 14) ||
      (v.turnCount == DiameterFinish.difficultTail.turnCount &&
        v.turnCodes == DiameterFinish.difficultTail.turnCodes)) = true := by decide +kernel
  have h := List.all_eq_true.mp all e he
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | ⟨hlen, hcodes⟩
  · exact Or.inl h
  · exact Or.inr (by rw [tailWord, tailWord, hlen, hcodes])

private def replyFor (e : DiameterTail.Entry) : Option DiameterTail.Entry :=
  DiameterFinish.replies.find? (fun reply => reply.key == e.key)

private def replyFixes (e reply : DiameterTail.Entry) : Bool :=
  pair12Fixed.all (fun i => tailImage reply i == i) &&
    (finishPivots.drop 12).all (fun i =>
      tailImage reply (tailImage e (tailImage DiameterFinish.difficultTail i)) == i)

private def checkReply (e : DiameterTail.Entry) : Bool :=
  decide (e.turnCount ≤ 10) ||
    (replyFor e).any (fun reply => decide (reply.turnCount ≤ 26) && replyFixes e reply)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tripleReplies_checked (i : Fin 84) :
    DiameterTriple.levels12[i.val].all checkReply = true := by
  fin_cases i <;> decide +kernel

private theorem reply_fixes_sound {e reply : DiameterTail.Entry}
    (he : e ∈ DiameterTriple.levels12.toList.flatten) (h : replyFixes e reply = true) :
    wordAction (tailWord reply) *
      (wordAction (tailWord e) * wordAction (tailWord DiameterFinish.difficultTail)) = 1 := by
  have hmem := wordAction_mem_products
    (((tailWord DiameterFinish.difficultTail ++ tailWord e) ++ tailWord reply).map turnAt)
  have hp : wordAction (tailWord reply) *
      (wordAction (tailWord e) * wordAction (tailWord DiameterFinish.difficultTail)) ∈
      StabilizerChain.products (chain wordLevels) := by
    simpa only [wordAction, List.map_append, eval_append] using hmem
  have hfix := wordLevels_drop_fixed wordLevels.length hp
  have hfinal := hfix (by
    intro l hl
    have hi : l.1 ∈ finishPivots := finishPivots_eq ▸ List.mem_map_of_mem (List.mem_of_mem_take hl)
    have hsplit : finishPivots = pair12Fixed ++ finishPivots.drop 12 := by decide +kernel
    rw [hsplit, List.mem_append] at hi
    simp only [Equiv.Perm.mul_apply]
    rw [← tailImage_matches DiameterFinish.difficultTail]
    simp only [replyFixes, Bool.and_eq_true, List.all_eq_true] at h
    rcases hi with hprefix | hsuffix
    · have hd : pair12Fixed.all
          (fun i => tailImage DiameterFinish.difficultTail i == i) = true := by decide +kernel
      have hentry := checked_entry_of_mem triple12_checked he
      simp only [checkBlockEntry, Bool.and_eq_true, List.all_eq_true] at hentry
      rw [beq_iff_eq.mp (List.all_eq_true.mp hd l.1 hprefix), ← tailImage_matches e,
        beq_iff_eq.mp (hentry.1.2 l.1 hprefix), ← tailImage_matches reply,
        beq_iff_eq.mp (h.1 l.1 hprefix)]
    · rw [← tailImage_matches e, ← tailImage_matches reply, beq_iff_eq.mp (h.2 l.1 hsuffix)])
  rw [List.drop_length] at hfinal
  exact hfinal

private theorem solve_difficult_tail {e : DiameterTail.Entry}
    (he : e ∈ DiameterTriple.levels12.toList.flatten) (hlen : 10 < e.turnCount) :
    SolvedBy 26 (wordAction (tailWord e) * wordAction (tailWord DiameterFinish.difficultTail)) := by
  have hc := checked_entry_of_mem tripleReplies_checked he
  simp only [checkReply, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hs | hc
  · exact (Nat.not_le_of_lt hlen hs).elim
  cases hreply : replyFor e with
  | none => simp [hreply] at hc
  | some reply =>
    have hcheck : (decide (reply.turnCount ≤ 26) && replyFixes e reply) = true := by
      simpa only [hreply, Option.any_some] using hc
    obtain ⟨hcount, hfix⟩ := Bool.and_eq_true_iff.mp hcheck
    refine ⟨(tailWord reply).map turnAt, ?_, reply_fixes_sound he hfix⟩
    simpa only [List.length_map, tailWord, decodeWord_length] using of_decide_eq_true hcount

private theorem solve_after_pairs {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop 12))) : SolvedBy 26 p := by
  obtain ⟨e, he, helen, hrest⟩ := choose_triple_entry hp
  obtain ⟨f, hf, hfeval⟩ := tail_entry_of_products hrest
  have hflen := (tailEntry_checked hf).1
  have hprod : wordAction (tailWord e) * wordAction (tailWord f) = p := by
    rw [hfeval]
    group
  by_cases hbudget : e.turnCount + f.turnCount ≤ 26
  · let word := ((tailWord f ++ tailWord e).map turnAt)
    have hval : eval action word = p := by
      simpa only [word, List.map_append, eval_append, wordAction] using hprod
    refine ⟨undo inverseTurn word, ?_, ?_⟩
    · simpa only [undo_length, word, List.length_map, List.length_append, tailWord,
        decodeWord_length, Nat.add_comm] using hbudget
    · rw [eval_undo _ _ inverseTurn_action, hval, inv_mul_cancel]
  · have hlong : 10 < e.turnCount := by omega
    rcases tail_short_or_difficult hf with hshort | hsame
    · omega
    · rw [← hprod, hsame]
      exact solve_difficult_tail he hlong

/-- The two paired edge levels and the corners take at most 34 turns.
The remaining edge levels take at most 26, using direct solutions for
the eleven- and twelve-turn triple words followed by the sixteen-turn tail word. -/
theorem outerDiameter_le_60 : OuterDiameterLE 60 := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨setup, hs, h8⟩ := corner_solved_in_edge_chain w
  obtain ⟨first, hf, h10⟩ := solve_pair8 h8
  obtain ⟨second, hg, h12⟩ := solve_pair10 h10
  obtain ⟨last, hl, hsolve⟩ := solve_after_pairs h12
  refine ⟨setup ++ first ++ second ++ last, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · simpa only [eval_append, mul_assoc] using hsolve

/-! Only pairs of words whose lengths add to more than eighteen need joint
representatives. The batch lemmas check the action on the twelve pivots. -/

private theorem checked_joint_reply {a b : DiameterTail.Entry}
    (ha : a ∈ DiameterPair.levels8.toList.flatten) (hb : b ∈ DiameterPair.levels10.toList.flatten)
    (hblen : b.turnCount ≤ 11) (hbudget : 18 < a.turnCount + b.turnCount) :
    ∃ reply, DiameterJoint.checkReply a b reply = true := by
  have batch_reply (i : Fin 17) (hm : a ∈ DiameterPair.levels8[i.val]) :
      ∃ reply, DiameterJoint.checkReply a b reply = true := by
    fin_cases i
    · exact DiameterJoint.exists_reply0 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply1 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply2 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply3 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply4 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply5 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply6 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply7 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply8 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply9 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply10 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply11 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply12 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply13 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply14 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply15 hm hb hblen hbudget
    · exact DiameterJoint.exists_reply16 hm hb hblen hbudget
  obtain ⟨batch, hbatch, hm⟩ := List.mem_flatten.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbatch
  let i : Fin 17 := ⟨j, by simpa only [Vector.length_toList] using hj⟩
  exact batch_reply i hm

private theorem jointImage_matches (reply : DiameterJoint.Reply) (i : Fin 54) :
    stickerAt (reply.image i) = wordAction reply.word (stickerAt i) := by
  rw [DiameterJoint.Reply.image, applyPackedWord_eq]
  exact word_matches _ i

private theorem solve_first_four_edges {p : PositionPerm}
    (hp : p ∈ StabilizerChain.products (chain (wordLevels.drop 8))) :
    ∃ w : List Turn, w.length ≤ 18 ∧
      eval action w * p ∈ StabilizerChain.products (chain (wordLevels.drop 12)) := by
  obtain ⟨a, ha, _, h10⟩ := choose_pair8_entry hp
  obtain ⟨b, hb, hbLen, h12⟩ := choose_pair10_entry h10
  by_cases hbudget : a.turnCount + b.turnCount ≤ 18
  · let word := ((tailWord b ++ tailWord a).map turnAt)
    refine ⟨undo inverseTurn word, ?_, ?_⟩
    · simpa only [undo_length, word, List.length_map, List.length_append, tailWord,
        decodeWord_length, Nat.add_comm] using hbudget
    · simp only [word, eval_undo _ _ inverseTurn_action, List.map_append, eval_append, mul_inv_rev,
        mul_assoc]
      exact h12
  obtain ⟨reply, hc⟩ := checked_joint_reply ha hb hbLen (Nat.lt_of_not_le hbudget)
  simp only [DiameterJoint.checkReply, show DiameterJoint.pairImage = tailImage from rfl,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨hLen, hOld⟩, hFirst⟩, hSecond⟩ := hc
  let first := wordAction (tailWord a)
  let second := wordAction (tailWord b)
  have hfirst : first * (first⁻¹ * p) = p := by group
  have hboth : first * (second * (second⁻¹ * (first⁻¹ * p))) = p := by group
  have hAgree (row : WordLevel) (hr : row ∈ wordLevels.take 12) :
      wordAction reply.word (stickerAt row.1) = p (stickerAt row.1) := by
    have hfull := hr
    have hsplit : wordLevels.take 12 =
        (wordLevels.take 8 ++ [wordLevels[8], wordLevels[9]]) ++ [wordLevels[10], wordLevels[11]] := by
      rfl
    rw [hsplit, List.mem_append, List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · have hf : (wordLevels.take 8).map Prod.fst = pair8Fixed := by decide +kernel
      have hm : row.1 ∈ pair8Fixed := hf ▸ List.mem_map_of_mem hr
      rw [suffix_fixes hp hr, ← jointImage_matches, hOld _ hm]
    · have hmem : row ∈ wordLevels.take 10 := by
        change row ∈ wordLevels.take 8 ++ [wordLevels[8], wordLevels[9]]
        exact List.mem_append_right _ hr
      have hm : row.1 ∈ ([3, 5] : List (Fin 54)) := List.mem_map_of_mem (f := Prod.fst) hr
      rw [← hfirst, Equiv.Perm.mul_apply, suffix_fixes h10 hmem]
      change wordAction reply.word (stickerAt row.1) =
        wordAction (tailWord a) (stickerAt row.1)
      rw [← jointImage_matches reply, ← tailImage_matches a, hFirst _ hm]
    · have hm : row.1 ∈ ([8, 10] : List (Fin 54)) := List.mem_map_of_mem (f := Prod.fst) hr
      rw [← hboth, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, suffix_fixes h12 hfull]
      change wordAction reply.word (stickerAt row.1) =
        wordAction (tailWord a) (wordAction (tailWord b) (stickerAt row.1))
      rw [← tailImage_matches b, ← tailImage_matches a, ← jointImage_matches reply, hSecond _ hm]
  refine ⟨undo inverseTurn (reply.word.map turnAt), ?_, ?_⟩
  · simpa only [undo_length, List.length_map, DiameterJoint.Reply.word, decodeWord_length] using hLen
  · rw [eval_undo _ _ inverseTurn_action]
    exact matching_word_drops 12 hp reply.word hAgree

/-- The corners take at most thirteen turns, the first four edge levels
take at most eighteen, and the remaining edge levels take at most twenty-six. -/
theorem outerDiameter_le_57 : OuterDiameterLE 57 := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨setup, hs, h8⟩ := corner_solved_in_edge_chain w
  obtain ⟨middle, hm, h12⟩ := solve_first_four_edges h8
  obtain ⟨last, hl, hsolve⟩ := solve_after_pairs h12
  refine ⟨setup ++ middle ++ last, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · simpa only [eval_append, mul_assoc] using hsolve

/-- The 58-turn bound follows from the 57-turn bound. -/
theorem outerDiameter_le_58 : OuterDiameterLE 58 := by
  intro w hw
  obtain ⟨u, hlen, houter, hsolve⟩ := outerDiameter_le_57 w hw
  exact ⟨u, hlen.trans (by decide), houter, hsolve⟩

/-- Every outer-turn scramble of a 3×3×3 cube can be solved within 163 face turns. -/
theorem outerDiameter_le_163 : OuterDiameterLE 163 := by
  apply outerDiameter_of_word_bound
  intro w
  have hw := word_mem_cubeGroup w
  change eval action w ∈ (cubeGroup : Set PositionPerm) at hw
  rw [cubeGroup_eq_products] at hw
  obtain ⟨v, hv, hval⟩ := word_of_products wordLevels hw
  have hb : budget wordLevels = 163 := by decide +kernel
  refine ⟨undo inverseTurn v, ?_, ?_⟩
  · simpa only [undo_length, hb] using hv
  · rw [eval_undo _ _ inverseTurn_action, hval, inv_mul_cancel]

/-- The 330-turn bound follows from the shorter stabilizer representatives. -/
theorem outerDiameter_le_330 : OuterDiameterLE 330 := by
  intro w hw
  obtain ⟨u, hlen, houter, hsolve⟩ := outerDiameter_le_163 w hw
  exact ⟨u, hlen.trans (by decide), houter, hsolve⟩

end Rubik.Cube.Odd.HTM

namespace Rubik.Cube.Odd

/-- The reduced stickers of an odd cube can be solved in at most 59 moves,
including face-center alignment. -/
theorem solve_reduced_le_59 {m : ℕ} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 59 ∧
      ∀ s : Sticker m, ReducedSticker s → execute word (execute scramble solved) s = solved s :=
  solve_reduced HTM.outerDiameter_le_57 scramble

/-- The reduced stickers of an odd cube can be solved in at most 60 moves,
including face-center alignment. -/
theorem solve_reduced_le_60 {m : ℕ} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 60 ∧
      ∀ s : Sticker m, ReducedSticker s → execute word (execute scramble solved) s = solved s :=
  solve_reduced HTM.outerDiameter_le_58 scramble

/-- The reduced stickers of an odd cube can be solved in at most 62 moves,
including face-center alignment. -/
theorem solve_reduced_le_62 {m : ℕ} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 62 ∧
      ∀ s : Sticker m, ReducedSticker s → execute word (execute scramble solved) s = solved s :=
  solve_reduced HTM.outerDiameter_le_60 scramble

/-- The reduced stickers of an odd cube can be solved in at most 64 moves,
including face-center alignment. -/
theorem solve_reduced_le_64 {m : ℕ} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 64 ∧
      ∀ s : Sticker m, ReducedSticker s → execute word (execute scramble solved) s = solved s :=
  solve_reduced HTM.outerDiameter_le_62 scramble

/-- The reduced stickers of an odd cube can be solved in at most 71 moves,
including face-center alignment. -/
theorem solve_reduced_le_71 {m : ℕ} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 71 ∧
      ∀ s : Sticker m, ReducedSticker s → execute word (execute scramble solved) s = solved s :=
  solve_reduced HTM.outerDiameter_le_69 scramble

/-- The reduced stickers of an odd cube can be solved in at most 100 moves,
including face-center alignment. -/
theorem solve_reduced_le_100 {m : ℕ} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 100 ∧
      ∀ s : Sticker m, ReducedSticker s → execute word (execute scramble solved) s = solved s :=
  solve_reduced HTM.outerDiameter_le_98 scramble

/-- The reduced stickers of an odd cube can be solved in at most 165 moves,
including face-center alignment. -/
theorem solve_reduced_le_165 {m : ℕ} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 165 ∧
      ∀ s : Sticker m, ReducedSticker s → execute word (execute scramble solved) s = solved s :=
  solve_reduced HTM.outerDiameter_le_163 scramble

/-- The reduced stickers of an odd cube can be solved in at most 332 moves,
including face-center alignment. -/
theorem solve_reduced_le_332 {m : ℕ} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 332 ∧
      ∀ s : Sticker m, ReducedSticker s → execute word (execute scramble solved) s = solved s :=
  solve_reduced HTM.outerDiameter_le_330 scramble

end Rubik.Cube.Odd
