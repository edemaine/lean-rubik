module

public import Rubik.Slotnet61SplitMasks
public import Rubik.Slotnet61Widths

/-! The choices scored by the sparse-stage selector. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

noncomputable def rareBit (stage : Fin 61) (q : BalancedColoring) : Bool :=
  if stage = 0 then split24FirstOn.testBit (firstInput q).val.toNat else
  if stage = 1 then split24SecondOn.testBit (firstInput q).val.toNat else
  if stage = 2 then split24ThirdOn.testBit (firstInput q).val.toNat else
  if stage = 3 then split24FourthOn.testBit (firstInput q).val.toNat else
  if stage = 4 then split24FifthOn.testBit (firstInput q).val.toNat else
  if stage = 31 then split16FirstOn.testBit (secondInput q).val.toNat else
  if stage = 32 then split16SecondOn.testBit (secondInput q).val.toNat else
  if stage = 33 then split16ThirdOn.testBit (secondInput q).val.toNat else
  if stage = 24 then (finisherOn 0).testBit (finisherInput 0 q).val.toNat else
  if stage = 47 then (finisherOn 1).testBit (finisherInput 1 q).val.toNat else
  if stage = 54 then (finisherOn 2).testBit (finisherInput 2 q).val.toNat else
  false

end Rubik.Cube.Slotnet61
