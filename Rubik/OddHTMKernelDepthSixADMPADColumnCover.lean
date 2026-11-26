module

public import Rubik.OddHTMKernelDepthSixADMPADColumnRows
public import Rubik.OddHTMKernelDepthSixADMPADAxialRepresentatives

/-! Transfer the checked representative rows to the entire ADMPAD coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

theorem depthSixADMPAD_solved_of_column_blocks (blocks : Fin 173 → ADMPADColumnBlock)
    (checked : ∀ b, checkADMPADColumnBlock b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup) (phase : phaseOne g = phaseOne depthSixADMPADPosition) :
    SolvedBy 20 g :=
  solvedBy_of_full_coset_rows depthSixADMPADBase
    (depthSixADMPAD_full_of_representative_rows (depthSixADMPAD_representative_rows_of_column_blocks blocks checked))
    reachable phase

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
