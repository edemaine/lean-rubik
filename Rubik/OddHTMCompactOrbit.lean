module

public import Rubik.OddHTMCompactPhase
public import Rubik.OddHTMFastAxial
public meta import Rubik.OddHTMCompactPhase
public meta import Rubik.OddHTMFastAxial

/-! Compute axial orbit keys using the compact phase-one state. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def compactOrbitKeys (w : List Turn) : List JobIndex :=
  let phase := compactPhase w
  fastAxialOrbitKeys (phase.edges, fun i => phase.corners[i.val])

theorem compactOrbitKeys_eq (w : List Turn) :
    compactOrbitKeys w = fastAxialOrbitKeys (jobKey w) := by
  have h : ((compactPhase w).edges, fun i : Fin 7 => (compactPhase w).corners[i.val]) =
      jobKey w := by
    rw [compactPhase_correct]
    simp only [CompactPhase.ofWord, Vector.getElem_ofFn]
    rfl
  exact congrArg fastAxialOrbitKeys h

end Rubik.Cube.Odd.HTM
