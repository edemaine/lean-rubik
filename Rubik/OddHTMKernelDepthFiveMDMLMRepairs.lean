module

public import Rubik.OddHTMKernelDepthFiveMDMLMEntries
public import Rubik.OddHTMKernelCosetSolutionWords
public import Rubik.OddHTMKernelRawCosetColumnCover
import Mathlib.Tactic

/-! Saved solutions for the eight outer-edge columns left by the MDMLM entries. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMDMLMHoleColumns : List (Fin 40320 × Fin 40320) :=
  [(7981, 10515), (8801, 6309), (11004, 38765), (11015, 38764), (19065, 6309), (19156, 31029), (37552, 14115), (39069, 31029)]

def depthFiveMDMLMRowHoles (corner : Fin 40320) : List (Fin 40320) :=
  (depthFiveMDMLMHoleColumns.filter fun pair => pair.1 == corner).map Prod.snd

def depthFiveMDMLMHolePositions : List DensePhaseTwo :=
  depthFiveMDMLMHoleColumns.flatMap fun (c,e) =>
    (List.finRange 12).map fun m => (c,e,m)

def depthFiveMDMLMUndo : List (Fin 18) := [14, 9, 14, 5, 14]

private theorem depthFiveMDMLMUndo_correct :
    eval action (depthFiveMDMLMUndo.map turnAt) = (eval action (depthFiveMDMLMBase.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

def depthFiveMDMLMRepairPart0 : List CosetSolutionWord := [
  ⟨(7981, 10515, 0), 20, 0x619a823c7109a0b0a1a1440e1⟩,
  ⟨(7981, 10515, 1), 20, 0x62c2923c7109a0b0a48d4b541⟩,
  ⟨(7981, 10515, 2), 20, 0x619a823c7109a0b0a48d4b541⟩,
  ⟨(7981, 10515, 3), 20, 0x619a823c710ac860a48d4b541⟩,
  ⟨(7981, 10515, 4), 20, 0x619a823c710ac8b825a1440e1⟩,
  ⟨(7981, 10515, 5), 19, 0x11ea8a82c3918468e2301e22⟩,
  ⟨(7981, 10515, 6), 20, 0x619a823c7109a066a60443541⟩,
  ⟨(7981, 10515, 7), 20, 0x611e36298f43604311014c0ed⟩,
  ⟨(7981, 10515, 8), 20, 0x619a823c7109a066a08d4b541⟩,
  ⟨(7981, 10515, 9), 20, 0x62c2923c710ac860a48d4b541⟩,
  ⟨(7981, 10515, 10), 20, 0x619a823c710ac8b820304c0e1⟩,
  ⟨(7981, 10515, 11), 19, 0x11ea8a82c0bc2768e2301e22⟩,
]

private theorem depthFiveMDMLMRepairPart0_checked :
    depthFiveMDMLMRepairPart0.all (CosetSolutionWord.check depthFiveMDMLMUndo 20) = true := by
  decide +kernel

def depthFiveMDMLMRepairPart1 : List CosetSolutionWord := [
  ⟨(8801, 6309, 0), 20, 0x62d8389d914412469c880a606⟩,
  ⟨(8801, 6309, 1), 19, 0xd857922382a044b42d0a42a⟩,
  ⟨(8801, 6309, 2), 20, 0x62d8389d914410d0aa086a206⟩,
  ⟨(8801, 6309, 3), 20, 0x62d8389d914853021e086a206⟩,
  ⟨(8801, 6309, 4), 20, 0x60d0e2ac6e80601584e4505a9⟩,
  ⟨(8801, 6309, 5), 20, 0x62d8389d914410d0aa086a42b⟩,
  ⟨(8801, 6309, 6), 19, 0xd857922381da14c09022487⟩,
  ⟨(8801, 6309, 7), 20, 0x62d8389d914410d0aa092202b⟩,
  ⟨(8801, 6309, 8), 20, 0x62d8389d914410d09da90a606⟩,
  ⟨(8801, 6309, 9), 20, 0x62d8389d914412469c896a206⟩,
  ⟨(8801, 6309, 10), 20, 0x62d8389d914850469c880a606⟩,
  ⟨(8801, 6309, 11), 19, 0xd857922381da1411a46a02a⟩,
]

private theorem depthFiveMDMLMRepairPart1_checked :
    depthFiveMDMLMRepairPart1.all (CosetSolutionWord.check depthFiveMDMLMUndo 20) = true := by
  decide +kernel

def depthFiveMDMLMRepairPart2 : List CosetSolutionWord := [
  ⟨(11004, 38765, 0), 19, 0x3cf053051385644410d3856d⟩,
  ⟨(11004, 38765, 1), 19, 0x3cf053051310c1591103056d⟩,
  ⟨(11004, 38765, 2), 19, 0x3cf053051310c1341015856d⟩,
  ⟨(11004, 38765, 3), 19, 0xd85792250b430491016c0e1⟩,
  ⟨(11004, 38765, 4), 19, 0x3cf05305131170311103056d⟩,
  ⟨(11004, 38765, 5), 19, 0x3cf053051311705b5303056d⟩,
  ⟨(11004, 38765, 6), 19, 0xd85792250b430435216c0e1⟩,
  ⟨(11004, 38765, 7), 19, 0x3cf053051384d04b4c43c12d⟩,
  ⟨(11004, 38765, 8), 19, 0x3cf053051310c1591105c0cd⟩,
  ⟨(11004, 38765, 9), 19, 0x3cf053051384d0405305056d⟩,
  ⟨(11004, 38765, 10), 19, 0x3cf05305138564440c15412d⟩,
  ⟨(11004, 38765, 11), 19, 0x3cf053051311705b5305c0cd⟩,
]

private theorem depthFiveMDMLMRepairPart2_checked :
    depthFiveMDMLMRepairPart2.all (CosetSolutionWord.check depthFiveMDMLMUndo 20) = true := by
  decide +kernel

def depthFiveMDMLMRepairPart3 : List CosetSolutionWord := [
  ⟨(11015, 38764, 0), 19, 0xd85792250b430490ca2360a⟩,
  ⟨(11015, 38764, 1), 19, 0xd85792250b430434eb2360a⟩,
  ⟨(11015, 38764, 2), 20, 0x6bcf053051385644410d3856d⟩,
  ⟨(11015, 38764, 3), 18, 0x6c2bc91285a1824880b607⟩,
  ⟨(11015, 38764, 4), 19, 0xd85792250b4304912d090cb⟩,
  ⟨(11015, 38764, 5), 20, 0x62d8389d914110d0a0304b510⟩,
  ⟨(11015, 38764, 6), 18, 0x6c2bc91285a1821a90b607⟩,
  ⟨(11015, 38764, 7), 20, 0x6bcf053051310c1591105c0cd⟩,
  ⟨(11015, 38764, 8), 19, 0xd85792236a2080b4c16a1a7⟩,
  ⟨(11015, 38764, 9), 19, 0xd85792236a209690cd2260a⟩,
  ⟨(11015, 38764, 10), 19, 0xd85792250b43032a092360a⟩,
  ⟨(11015, 38764, 11), 20, 0x62d8389d914110d0a03040530⟩,
]

private theorem depthFiveMDMLMRepairPart3_checked :
    depthFiveMDMLMRepairPart3.all (CosetSolutionWord.check depthFiveMDMLMUndo 20) = true := by
  decide +kernel

def depthFiveMDMLMRepairPart4 : List CosetSolutionWord := [
  ⟨(19065, 6309, 0), 19, 0x40ec230e462a0470a2d04582⟩,
  ⟨(19065, 6309, 1), 20, 0x619a823c7109a066a604434e4⟩,
  ⟨(19065, 6309, 2), 20, 0x62c2923c710ac860a48d4b4e4⟩,
  ⟨(19065, 6309, 3), 20, 0x619a823c7109a0b0a1a144144⟩,
  ⟨(19065, 6309, 4), 20, 0x719a823c6f6a08d81d643410d⟩,
  ⟨(19065, 6309, 5), 20, 0x619a823c710ac8b820304c144⟩,
  ⟨(19065, 6309, 6), 20, 0x62c2923c7109a0b0a48d4b4e4⟩,
  ⟨(19065, 6309, 7), 20, 0x619a823c710ac8b825a144144⟩,
  ⟨(19065, 6309, 8), 19, 0xce4541a038ced2380a71624⟩,
  ⟨(19065, 6309, 9), 20, 0x619a823c7109a0b0a48d4b4e4⟩,
  ⟨(19065, 6309, 10), 20, 0x619a823c710ac860a1a144144⟩,
  ⟨(19065, 6309, 11), 20, 0x619a823c7109a066a08d4b4e4⟩,
]

private theorem depthFiveMDMLMRepairPart4_checked :
    depthFiveMDMLMRepairPart4.all (CosetSolutionWord.check depthFiveMDMLMUndo 20) = true := by
  decide +kernel

def depthFiveMDMLMRepairPart5 : List CosetSolutionWord := [
  ⟨(19156, 31029, 0), 20, 0x619a823c71691ab82e088110d⟩,
  ⟨(19156, 31029, 1), 20, 0x619a823c6f6a08d822085112d⟩,
  ⟨(19156, 31029, 2), 18, 0x1513c4e48860a78a2d04582⟩,
  ⟨(19156, 31029, 3), 20, 0x619a823c6f6a08d824266994d⟩,
  ⟨(19156, 31029, 4), 19, 0x30cd411e37b5046c1105c10d⟩,
  ⟨(19156, 31029, 5), 19, 0x3161491e37b5300912d3112d⟩,
  ⟨(19156, 31029, 6), 20, 0x619a823c6f6a08d8194d3112d⟩,
  ⟨(19156, 31029, 7), 19, 0x30cd411e37b5300912d3112d⟩,
  ⟨(19156, 31029, 8), 20, 0x619a823c71691a6099a92352d⟩,
  ⟨(19156, 31029, 9), 20, 0x62c2923c6f6a08d824266994d⟩,
  ⟨(19156, 31029, 10), 20, 0x619a823c6f699416c10d3112d⟩,
  ⟨(19156, 31029, 11), 20, 0x619a823c6f6a08d81d643410d⟩,
]

private theorem depthFiveMDMLMRepairPart5_checked :
    depthFiveMDMLMRepairPart5.all (CosetSolutionWord.check depthFiveMDMLMUndo 20) = true := by
  decide +kernel

def depthFiveMDMLMRepairPart6 : List CosetSolutionWord := [
  ⟨(37552, 14115, 0), 20, 0x619a823c71691a60ac2968510⟩,
  ⟨(37552, 14115, 1), 20, 0x62c2923c71691ab8182968510⟩,
  ⟨(37552, 14115, 2), 20, 0x619a823c71691ab8182968510⟩,
  ⟨(37552, 14115, 3), 20, 0x62c2923c71691a6099a868510⟩,
  ⟨(37552, 14115, 4), 19, 0x4090208e06895053caa78181⟩,
  ⟨(37552, 14115, 5), 20, 0x62c2923c6f699416c10d5b510⟩,
  ⟨(37552, 14115, 6), 20, 0x619a823c71691a6099a868510⟩,
  ⟨(37552, 14115, 7), 20, 0x619a823c6f699416c10d5b510⟩,
  ⟨(37552, 14115, 8), 19, 0x44278a88c23d513960c1c584⟩,
  ⟨(37552, 14115, 9), 20, 0x619a823c71691a60ac280c130⟩,
  ⟨(37552, 14115, 10), 20, 0x62c2923c6f69d6d0913030530⟩,
  ⟨(37552, 14115, 11), 20, 0x719a823c710ac8b825a1440e1⟩,
]

private theorem depthFiveMDMLMRepairPart6_checked :
    depthFiveMDMLMRepairPart6.all (CosetSolutionWord.check depthFiveMDMLMUndo 20) = true := by
  decide +kernel

def depthFiveMDMLMRepairPart7 : List CosetSolutionWord := [
  ⟨(39069, 31029, 0), 20, 0x6056260dc03352d090eb0aa04⟩,
  ⟨(39069, 31029, 1), 20, 0x60d0e2ac6c812086a42a810f0⟩,
  ⟨(39069, 31029, 2), 20, 0x3442f4346c21c30490cd4b42b⟩,
  ⟨(39069, 31029, 3), 20, 0x6056260dc0334eb804890aa04⟩,
  ⟨(39069, 31029, 4), 20, 0x3442f4346c21c30434c148606⟩,
  ⟨(39069, 31029, 5), 20, 0x3442f4346c21c304916148606⟩,
  ⟨(39069, 31029, 6), 19, 0x302b1306e02c28804890aa04⟩,
  ⟨(39069, 31029, 7), 20, 0x6056260dc0585100917050544⟩,
  ⟨(39069, 31029, 8), 20, 0x3442f4346c2288d4416d4b42b⟩,
  ⟨(39069, 31029, 9), 20, 0x6056260dc0335016c0ca21e04⟩,
  ⟨(39069, 31029, 10), 20, 0x3442f4346c2288d440c44342b⟩,
  ⟨(39069, 31029, 11), 20, 0x3442f4346c21c30490cd40606⟩,
]

private theorem depthFiveMDMLMRepairPart7_checked :
    depthFiveMDMLMRepairPart7.all (CosetSolutionWord.check depthFiveMDMLMUndo 20) = true := by
  decide +kernel

def depthFiveMDMLMRepairWords : List CosetSolutionWord :=
  depthFiveMDMLMRepairPart0 ++
  depthFiveMDMLMRepairPart1 ++
  depthFiveMDMLMRepairPart2 ++
  depthFiveMDMLMRepairPart3 ++
  depthFiveMDMLMRepairPart4 ++
  depthFiveMDMLMRepairPart5 ++
  depthFiveMDMLMRepairPart6 ++
  depthFiveMDMLMRepairPart7

private theorem depthFiveMDMLMRepairWords_checked :
    depthFiveMDMLMRepairWords.all (CosetSolutionWord.check depthFiveMDMLMUndo 20) = true := by
  simp only [depthFiveMDMLMRepairWords, List.all_append, Bool.and_self,
    depthFiveMDMLMRepairPart0_checked,
    depthFiveMDMLMRepairPart1_checked,
    depthFiveMDMLMRepairPart2_checked,
    depthFiveMDMLMRepairPart3_checked,
    depthFiveMDMLMRepairPart4_checked,
    depthFiveMDMLMRepairPart5_checked,
    depthFiveMDMLMRepairPart6_checked,
    depthFiveMDMLMRepairPart7_checked]

private theorem depthFiveMDMLMRepairWords_positions :
    depthFiveMDMLMRepairWords.map CosetSolutionWord.position = depthFiveMDMLMHolePositions := by
  decide +kernel

theorem depthFiveMDMLMRepairRows_sound (c : Fin 40320) :
    CosetRowSound (eval action (depthFiveMDMLMBase.map turnAt)) 20 c
      (rawColumnHoleBits c (depthFiveMDMLMRowHoles c)) := by
  have cert := CosetSolutionWord.rows_sound depthFiveMDMLMUndo_correct depthFiveMDMLMRepairWords_checked c
  apply rawColumnHoleBits_sound_of_positions (positions := depthFiveMDMLMHolePositions)
  · simpa only [CosetSolutionWord.rows, ← depthFiveMDMLMRepairWords_positions, List.map_map,
      Function.comp_def] using cert
  · intro e he m
    obtain ⟨⟨c',e'⟩, used, eq⟩ := List.mem_map.mp he
    obtain ⟨inColumns, sameRow⟩ := List.mem_filter.mp used
    change e' = e at eq
    have hc' : c' = c := beq_iff_eq.mp sameRow
    subst c'
    subst e'
    exact List.mem_flatMap.mpr ⟨(c,e), inColumns, List.mem_map_of_mem (List.mem_finRange m)⟩

theorem depthFiveMDMLM_solved_of_columns {columns : Fin 40320 → Nat}
    (shared : ∀ c, RawCosetColumnSound (eval action (depthFiveMDMLMBase.map turnAt)) 20 c (columns c))
    (coverage : ∀ c, columns c ||| rawColumnHoleMask (depthFiveMDMLMRowHoles c) = rawFullColumns)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action (depthFiveMDMLMBase.map turnAt))) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFiveMDMLMBase _ reachable phase
  intro c
  exact (shared c).with_holes (depthFiveMDMLMRepairRows_sound c) (coverage c)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
