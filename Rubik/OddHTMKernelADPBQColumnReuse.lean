module

public import Rubik.OddHTMKernelADMHQADPBQSharedEntries
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCover
public import Rubik.OddHTMKernelDepthFiveADPBQColumnCover

/-! Reuse the verified ADMHQ rows and check the remaining ADPBQ rows directly. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

abbrev ADPBQColumnExceptions := List (Fin 64 × List (CosetColumnSource 121))

def adpbqColumnBlockFromADMHQ (prior : ADMHQColumnBlock)
    (exceptions : ADPBQColumnExceptions) : ADPBQColumnBlock :=
  Vector.ofFn fun j =>
    (exceptions.lookup j).getD (prior[j.val].map fun source => source.remap admhqToAdpbqEntry)

def checkADPBQColumnReuse (prior : CosetColumnRows 121) (b : Fin 630) (block : ADMHQColumnBlock)
    (exceptions : ADPBQColumnExceptions) : Bool :=
  (List.finRange 64).all fun j =>
    let c := adpbqBlockCorner b j
    match exceptions.lookup j with
    | some sources =>
      checkCosetColumnsAt depthFiveADPBQCornerImage depthFiveADPBQColumnShift prior c
        (depthFiveADPBQHoles c) sources
    | none =>
      block[j.val].all (fun source => admhqToAdpbqCompatible source.entry) &&
        decide (depthFiveADPBQHoles c = depthFiveADMHQHoles c)

theorem checkADPBQColumnBlock_of_reuse {oldPrior : CosetColumnRows 110} {newPrior : CosetColumnRows 121}
    {b : Fin 630} {block : ADMHQColumnBlock} {exceptions : ADPBQColumnExceptions}
    (priorEq : ∀ i, admhqToAdpbqCompatible i = true → newPrior (admhqToAdpbqEntry i) = oldPrior i)
    (covered : checkADMHQColumnBlock oldPrior b block = true)
    (reuse : checkADPBQColumnReuse newPrior b block exceptions = true) :
    checkADPBQColumnBlock newPrior b (adpbqColumnBlockFromADMHQ block exceptions) = true := by
  unfold checkADPBQColumnBlock
  apply List.all_eq_true.mpr
  intro j used
  have check := List.all_eq_true.mp reuse j used
  cases found : exceptions.lookup j with
  | some sources =>
    simpa only [checkADPBQColumnReuse, adpbqColumnBlockFromADMHQ, Vector.getElem_ofFn, Fin.eta, found,
      Option.getD_some] using check
  | none =>
    have permitted : (block[j.val].all fun source => admhqToAdpbqCompatible source.entry) = true ∧
        decide (depthFiveADPBQHoles (adpbqBlockCorner b j) = depthFiveADMHQHoles (adpbqBlockCorner b j)) =
          true := by
      simpa only [checkADPBQColumnReuse, found, Bool.and_eq_true] using check
    have matched (source : CosetColumnSource 110) (member : source ∈ block[j.val]) :
        depthFiveADPBQCornerImage (admhqToAdpbqEntry source.entry) = depthFiveADMHQCornerImage source.entry ∧
          depthFiveADPBQColumnShift (admhqToAdpbqEntry source.entry) = depthFiveADMHQColumnShift source.entry ∧
          newPrior (admhqToAdpbqEntry source.entry) = oldPrior source.entry := by
      have ok := List.all_eq_true.mp permitted.1 source member
      obtain ⟨images, route, _⟩ := admhqToAdpbqEntry_eq source.entry ok
      exact ⟨images, route, priorEq source.entry ok⟩
    simp only [adpbqColumnBlockFromADMHQ, Vector.getElem_ofFn, Fin.eta, found, Option.getD_none]
    rw [of_decide_eq_true permitted.2,
      checkCosetColumnsAt_remap_eq admhqToAdpbqEntry (adpbqBlockCorner b j)
        (depthFiveADMHQHoles (adpbqBlockCorner b j)) block[j.val] matched]
    exact List.all_eq_true.mp covered j used

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
