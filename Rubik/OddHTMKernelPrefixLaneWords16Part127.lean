module

public import Rubik.OddHTMKernelPhaseLaneWordsCompact
public import Rubik.OddHTMRoutedPhaseBatches
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def prefixLaneWordRows16_127 : List SubgroupLaneWordRow := [
  ⟨19122, [
    ⟨(19122, 11660, 1), 16, 0x30561685a782da66a201⟩, ⟨(19122, 11660, 2), 16, 0xb4c1485043920482429⟩, ⟨(19122, 11660, 3), 16, 0xb4c1441243920482429⟩,
    ⟨(19122, 11660, 4), 16, 0xb4c1485303c0300a029⟩, ⟨(19122, 11660, 5), 16, 0x30561685aa698260a601⟩, ⟨(19122, 11660, 6), 16, 0xb4c14410d540300a5a8⟩,
    ⟨(19122, 11660, 7), 16, 0xb57041101385a16a1a8⟩, ⟨(19122, 11660, 8), 16, 0xb4c14410d540300a029⟩, ⟨(19122, 11660, 9), 16, 0xb5704112d540300a5a8⟩,
    ⟨(19122, 11660, 10), 16, 0xb570411015120482429⟩, ⟨(19122, 15849, 1), 16, 0x240d033604485a86a607⟩, ⟨(19122, 15849, 2), 16, 0xc1214048d5c086219aa⟩,
    ⟨(19122, 15849, 3), 16, 0xc1104360134086219aa⟩, ⟨(19122, 15849, 4), 16, 0xc1104848d3060682daa⟩, ⟨(19122, 15849, 5), 16, 0xc11043601591a66ae07⟩,
    ⟨(19122, 15849, 6), 16, 0xc1104848d5c086219aa⟩, ⟨(19122, 15849, 7), 16, 0x240d05848d41208825aa⟩, ⟨(19122, 15849, 8), 16, 0xc1214b6043342b82daa⟩,
    ⟨(19122, 15849, 9), 16, 0xc110436013408b6ae07⟩, ⟨(19122, 15849, 10), 16, 0xc1214b6043342609a07⟩, ⟨(19122, 15849, 11), 16, 0xc1104848d3060b219aa⟩,
    ⟨(19122, 25976, 0), 16, 0xb488228868189033530⟩, ⟨(19122, 25976, 1), 16, 0x241215b4d0540300ada6⟩, ⟨(19122, 25976, 2), 16, 0xb48982a060ac9033530⟩,
    ⟨(19122, 25976, 3), 16, 0xb48821c2b09a015b530⟩, ⟨(19122, 25976, 4), 16, 0xb48981dab6ae0131110⟩, ⟨(19122, 25976, 5), 16, 0xb48821c2b09a0131110⟩,
    ⟨(19122, 25976, 6), 16, 0xb48821c266982d59110⟩, ⟨(19122, 25976, 7), 16, 0xb48821c266ae0131110⟩, ⟨(19122, 25976, 8), 16, 0x24121310c139204819a6⟩,
    ⟨(19122, 25976, 9), 16, 0x24110334d0540300988b⟩, ⟨(19122, 25976, 10), 16, 0xb48982a0609a0131110⟩, ⟨(19122, 25976, 11), 16, 0xb48982a0609a015b530⟩
  ], #v[((1 <<< 25976)), 0, 0, (decodePositions 3 0x195e01ef482d8c), 0, (decodePositions 3 0x195e01ef482d8c), 0, (decodePositions 3 0x195e01ef482d8c), (decodePositions 3 0x195e01ef482d8c), 0, (decodePositions 3 0x195e01ef482d8c), 0, 0, (decodePositions 3 0x195e01ef482d8c), (decodePositions 3 0x195e01ef482d8c), 0, (decodePositions 3 0x195e01ef482d8c), 0, 0, (decodePositions 3 0x195e01ef482d8c), ((1 <<< 15849) ||| (1 <<< 25976)), 0, (decodePositions 3 0x195e01ef482d8c), 0]⟩
]

private theorem prefixLaneWordRows16_127_checked : prefixLaneWordRows16_127.all (SubgroupLaneWordRow.checkCompact 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_127_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_127 c) :=
  savedLaneWordRows_sound_compact prefixLaneWordRows16_127_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
