module

public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart1
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart2
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart3
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart4
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart5
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart6
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart7
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart8
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart9
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart10
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart11
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart12
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart13
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart14
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart15
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart16
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart17
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart18
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart19
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart20
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart21
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart22
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart23
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart24
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart25
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart26
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart27
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart28
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart29
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart30
public import Rubik.OddHTMRoutedPhaseFusedMoveOrbitPart31
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def savedMoveOrbitBank (axis : Fin 16) (invert : Bool) : Option (Vector RawColumnRoute 10) :=
  if invert then
    (#v[some fusedMoveOrbit16Table, some fusedMoveOrbit17Table, some fusedMoveOrbit18Table, some fusedMoveOrbit19Table, some fusedMoveOrbit20Table, some fusedMoveOrbit21Table, some fusedMoveOrbit22Table, some fusedMoveOrbit23Table, some fusedMoveOrbit24Table, some fusedMoveOrbit25Table, some fusedMoveOrbit26Table, some fusedMoveOrbit27Table, some fusedMoveOrbit28Table, some fusedMoveOrbit29Table, some fusedMoveOrbit30Table, some fusedMoveOrbit31Table] : Vector (Option (Vector RawColumnRoute 10)) 16)[axis.val]
  else
    (#v[none, some fusedMoveOrbit1Table, some fusedMoveOrbit2Table, some fusedMoveOrbit3Table, some fusedMoveOrbit4Table, some fusedMoveOrbit5Table, some fusedMoveOrbit6Table, some fusedMoveOrbit7Table, some fusedMoveOrbit8Table, some fusedMoveOrbit9Table, some fusedMoveOrbit10Table, some fusedMoveOrbit11Table, some fusedMoveOrbit12Table, some fusedMoveOrbit13Table, some fusedMoveOrbit14Table, some fusedMoveOrbit15Table] : Vector (Option (Vector RawColumnRoute 10)) 16)[axis.val]

def savedMoveOrbitRoute (axis : Fin 16) (invert : Bool) (turn : Fin 10) : Option RawColumnRoute :=
  (savedMoveOrbitBank axis invert).map fun table => table[turn.val]

theorem savedMoveOrbitRoute_valid (axis : Fin 16) (invert : Bool) (turn : Fin 10) (route : RawColumnRoute)
    (found : savedMoveOrbitRoute axis invert turn = some route) :
    route.Valid (orbitRawEdgePull axis invert ∘ rawEdgeMul (recordedInverse turn)) := by
  cases invert <;> fin_cases axis
  · cases found
  · change some fusedMoveOrbit1Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit1Table_valid turn
  · change some fusedMoveOrbit2Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit2Table_valid turn
  · change some fusedMoveOrbit3Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit3Table_valid turn
  · change some fusedMoveOrbit4Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit4Table_valid turn
  · change some fusedMoveOrbit5Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit5Table_valid turn
  · change some fusedMoveOrbit6Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit6Table_valid turn
  · change some fusedMoveOrbit7Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit7Table_valid turn
  · change some fusedMoveOrbit8Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit8Table_valid turn
  · change some fusedMoveOrbit9Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit9Table_valid turn
  · change some fusedMoveOrbit10Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit10Table_valid turn
  · change some fusedMoveOrbit11Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit11Table_valid turn
  · change some fusedMoveOrbit12Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit12Table_valid turn
  · change some fusedMoveOrbit13Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit13Table_valid turn
  · change some fusedMoveOrbit14Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit14Table_valid turn
  · change some fusedMoveOrbit15Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit15Table_valid turn
  · change some fusedMoveOrbit16Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit16Table_valid turn
  · change some fusedMoveOrbit17Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit17Table_valid turn
  · change some fusedMoveOrbit18Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit18Table_valid turn
  · change some fusedMoveOrbit19Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit19Table_valid turn
  · change some fusedMoveOrbit20Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit20Table_valid turn
  · change some fusedMoveOrbit21Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit21Table_valid turn
  · change some fusedMoveOrbit22Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit22Table_valid turn
  · change some fusedMoveOrbit23Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit23Table_valid turn
  · change some fusedMoveOrbit24Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit24Table_valid turn
  · change some fusedMoveOrbit25Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit25Table_valid turn
  · change some fusedMoveOrbit26Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit26Table_valid turn
  · change some fusedMoveOrbit27Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit27Table_valid turn
  · change some fusedMoveOrbit28Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit28Table_valid turn
  · change some fusedMoveOrbit29Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit29Table_valid turn
  · change some fusedMoveOrbit30Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit30Table_valid turn
  · change some fusedMoveOrbit31Table[turn.val] = some route at found
    cases Option.some.inj found
    exact fusedMoveOrbit31Table_valid turn

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
