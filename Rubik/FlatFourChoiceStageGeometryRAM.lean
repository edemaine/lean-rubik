module

public import Rubik.FlatTernaryStageGeometryRAM
public import Rubik.FlatFourChoiceStageSound

/-! Both solvers use the same stage geometry, with the strip width supplied at runtime. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.StageGeometryRAM

export Rubik.Flat.Ternary.StageGeometryRAM (args expressions idx dest code eval_fields exec)

end Rubik.Flat.FourChoice.StageGeometryRAM
