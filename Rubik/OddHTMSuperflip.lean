module

public import Rubik.OddHTMEdgeModel

/-! The action of the published superflip word on each edge marker. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.EdgeEleven

/-- The twenty-turn superflip sequence from the [cube diameter computation](https://www.cube20.org/). -/
def superflip : List Turn :=
  [((.x, true), .negative), ((.x, false), .positive), ((.y, true), .half),
   ((.z, true), .negative), ((.y, true), .positive), ((.y, false), .positive),
   ((.z, true), .half), ((.x, true), .half), ((.z, false), .half),
   ((.x, false), .positive), ((.y, true), .half), ((.z, true), .positive),
   ((.z, false), .negative), ((.y, true), .negative), ((.x, true), .half),
   ((.y, false), .positive), ((.z, true), .half), ((.y, true), .negative),
   ((.x, true), .half), ((.y, true), .negative)]

set_option maxRecDepth 4096 in
private theorem superflip_checked :
    (edgeStickers.all fun e =>
      (eval action superflip (edgeSticker e)).val == (edgeSticker (e.1, e.2 + 1)).val) = true := by
  decide +kernel

theorem superflip_edges (e : EdgeSticker) :
    eval action superflip (edgeSticker e) = edgeSticker (e.1, e.2 + 1) :=
  Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp superflip_checked e (mem_edgeStickers e)))

end Rubik.Cube.Odd.HTM.EdgeEleven
