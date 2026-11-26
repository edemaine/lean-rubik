module

public import Rubik.OddHTMKernelDepthSixADMPGJFastRows

/-! Check dense ADMPGJ rows in sections of eight residual columns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def checkADMPGJRowGeometry (corner : Fin 40320) (packet : ADMPGJRowPacket) : Bool :=
  (List.finRange packet.sourceCount).all fun i =>
    (packet.source i).checkPacked recordedCornerRankTable depthSixADMPGJEntryCorners corner

def checkADMPGJRowColumns (packet : ADMPGJRowPacket) : Bool :=
  (admpgjFastColumnUnion packet.columnSources ||| rawColumnHoleMask (packet.holes.map CosetColumnHole.edge)) ==
    rawFullColumns

def checkADMPGJHoleSection (corner : Fin 40320) (packet : ADMPGJRowPacket)
    (part : Fin ((packet.holeCount + 7) / 8)) : Bool :=
  let bits := fastADMPGJRepairBits corner packet.repairs
  ((packet.holes.drop (8 * part.val)).take 8).all fun hole =>
    (List.finRange 12).all (checkADMPGJHoleFast corner packet bits hole)

theorem checkADMPGJRowFast_of_sections {corner : Fin 40320} {packet : ADMPGJRowPacket}
    (geometry : checkADMPGJRowGeometry corner packet = true)
    (columns : checkADMPGJRowColumns packet = true)
    (repairs : checkADMPGJRepairRow corner packet.repairs = true)
    (sections : ∀ part, checkADMPGJHoleSection corner packet part = true) :
    checkADMPGJRowFast corner packet = true := by
  simp only [checkADMPGJRowFast, Bool.and_eq_true]
  refine ⟨⟨⟨geometry, columns⟩, repairs⟩, List.all_eq_true.mpr ?_⟩
  intro hole used
  obtain ⟨i, bound, atIndex⟩ := List.getElem_of_mem used
  have count : packet.holes.length = packet.holeCount := by simp [ADMPGJRowPacket.holes]
  let s : Fin ((packet.holeCount + 7) / 8) := ⟨i / 8, by omega⟩
  let off := i % 8
  have hit : 8 * s.val + off = i := Nat.div_add_mod _ _
  have inRange : off < ((packet.holes.drop (8 * s.val)).take 8).length := by
    simp only [List.length_take, List.length_drop]
    have : off < 8 := Nat.mod_lt _ (by decide)
    omega
  have inSection : ((packet.holes.drop (8 * s.val)).take 8)[off] = hole := by
    rw [List.getElem_take, List.getElem_drop]
    simpa only [hit] using atIndex
  exact List.all_eq_true.mp (sections s) hole (List.mem_of_getElem inSection)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
