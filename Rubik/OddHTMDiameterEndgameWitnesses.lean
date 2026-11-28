module

public import Rubik.OddHTMDiameterEndgameWitnessPart0
public import Rubik.OddHTMDiameterEndgameWitnessPart1
public import Rubik.OddHTMDiameterEndgameWitnessPart2
public import Rubik.OddHTMDiameterEndgameWitnessPart3
public import Rubik.OddHTMDiameterEndgameWitnessPart4
public import Rubik.OddHTMDiameterEndgameWitnessPart5
public import Rubik.OddHTMDiameterEndgameWitnessPart6
public import Rubik.OddHTMDiameterEndgameWitnessPart7
public import Rubik.OddHTMDiameterEndgameWitnessPart8
public import Rubik.OddHTMDiameterEndgameWitnessPart9
public import Rubik.OddHTMDiameterEndgameWitnessPart10
public import Rubik.OddHTMDiameterEndgameWitnessPart11
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! Collect the verified front records and representative words. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame

private theorem front_block_checked (i : Fin 84) : checkFrontBlock i = true := by
  fin_cases i
  · exact frontBlock0
  · exact frontBlock1
  · exact frontBlock2
  · exact frontBlock3
  · exact frontBlock4
  · exact frontBlock5
  · exact frontBlock6
  · exact frontBlock7
  · exact frontBlock8
  · exact frontBlock9
  · exact frontBlock10
  · exact frontBlock11
  · exact frontBlock12
  · exact frontBlock13
  · exact frontBlock14
  · exact frontBlock15
  · exact frontBlock16
  · exact frontBlock17
  · exact frontBlock18
  · exact frontBlock19
  · exact frontBlock20
  · exact frontBlock21
  · exact frontBlock22
  · exact frontBlock23
  · exact frontBlock24
  · exact frontBlock25
  · exact frontBlock26
  · exact frontBlock27
  · exact frontBlock28
  · exact frontBlock29
  · exact frontBlock30
  · exact frontBlock31
  · exact frontBlock32
  · exact frontBlock33
  · exact frontBlock34
  · exact frontBlock35
  · exact frontBlock36
  · exact frontBlock37
  · exact frontBlock38
  · exact frontBlock39
  · exact frontBlock40
  · exact frontBlock41
  · exact frontBlock42
  · exact frontBlock43
  · exact frontBlock44
  · exact frontBlock45
  · exact frontBlock46
  · exact frontBlock47
  · exact frontBlock48
  · exact frontBlock49
  · exact frontBlock50
  · exact frontBlock51
  · exact frontBlock52
  · exact frontBlock53
  · exact frontBlock54
  · exact frontBlock55
  · exact frontBlock56
  · exact frontBlock57
  · exact frontBlock58
  · exact frontBlock59
  · exact frontBlock60
  · exact frontBlock61
  · exact frontBlock62
  · exact frontBlock63
  · exact frontBlock64
  · exact frontBlock65
  · exact frontBlock66
  · exact frontBlock67
  · exact frontBlock68
  · exact frontBlock69
  · exact frontBlock70
  · exact frontBlock71
  · exact frontBlock72
  · exact frontBlock73
  · exact frontBlock74
  · exact frontBlock75
  · exact frontBlock76
  · exact frontBlock77
  · exact frontBlock78
  · exact frontBlock79
  · exact frontBlock80
  · exact frontBlock81
  · exact frontBlock82
  · exact frontBlock83

theorem frontMetadataChecked (i : FrontIndex) : checkFront i = true := by
  let batch : Fin 84 := ⟨i.val / 32, by have := i.isLt; omega⟩
  let offset : Fin 32 := Fin.ofNat 32 i.val
  have hi : frontBlockIndex batch offset = i := Fin.ext (Nat.div_add_mod _ _)
  have h := List.all_eq_true.mp (front_block_checked batch) offset (List.mem_finRange offset)
  rwa [hi] at h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem direct_block_checked (i : Fin 193) : checkDirectBlock i = true := by
  fin_cases i
  · exact directBlock0
  · exact directBlock1
  · exact directBlock2
  · exact directBlock3
  · exact directBlock4
  · exact directBlock5
  · exact directBlock6
  · exact directBlock7
  · exact directBlock8
  · exact directBlock9
  · exact directBlock10
  · exact directBlock11
  · exact directBlock12
  · exact directBlock13
  · exact directBlock14
  · exact directBlock15
  · exact directBlock16
  · exact directBlock17
  · exact directBlock18
  · exact directBlock19
  · exact directBlock20
  · exact directBlock21
  · exact directBlock22
  · exact directBlock23
  · exact directBlock24
  · exact directBlock25
  · exact directBlock26
  · exact directBlock27
  · exact directBlock28
  · exact directBlock29
  · exact directBlock30
  · exact directBlock31
  · exact directBlock32
  · exact directBlock33
  · exact directBlock34
  · exact directBlock35
  · exact directBlock36
  · exact directBlock37
  · exact directBlock38
  · exact directBlock39
  · exact directBlock40
  · exact directBlock41
  · exact directBlock42
  · exact directBlock43
  · exact directBlock44
  · exact directBlock45
  · exact directBlock46
  · exact directBlock47
  · exact directBlock48
  · exact directBlock49
  · exact directBlock50
  · exact directBlock51
  · exact directBlock52
  · exact directBlock53
  · exact directBlock54
  · exact directBlock55
  · exact directBlock56
  · exact directBlock57
  · exact directBlock58
  · exact directBlock59
  · exact directBlock60
  · exact directBlock61
  · exact directBlock62
  · exact directBlock63
  · exact directBlock64
  · exact directBlock65
  · exact directBlock66
  · exact directBlock67
  · exact directBlock68
  · exact directBlock69
  · exact directBlock70
  · exact directBlock71
  · exact directBlock72
  · exact directBlock73
  · exact directBlock74
  · exact directBlock75
  · exact directBlock76
  · exact directBlock77
  · exact directBlock78
  · exact directBlock79
  · exact directBlock80
  · exact directBlock81
  · exact directBlock82
  · exact directBlock83
  · exact directBlock84
  · exact directBlock85
  · exact directBlock86
  · exact directBlock87
  · exact directBlock88
  · exact directBlock89
  · exact directBlock90
  · exact directBlock91
  · exact directBlock92
  · exact directBlock93
  · exact directBlock94
  · exact directBlock95
  · exact directBlock96
  · exact directBlock97
  · exact directBlock98
  · exact directBlock99
  · exact directBlock100
  · exact directBlock101
  · exact directBlock102
  · exact directBlock103
  · exact directBlock104
  · exact directBlock105
  · exact directBlock106
  · exact directBlock107
  · exact directBlock108
  · exact directBlock109
  · exact directBlock110
  · exact directBlock111
  · exact directBlock112
  · exact directBlock113
  · exact directBlock114
  · exact directBlock115
  · exact directBlock116
  · exact directBlock117
  · exact directBlock118
  · exact directBlock119
  · exact directBlock120
  · exact directBlock121
  · exact directBlock122
  · exact directBlock123
  · exact directBlock124
  · exact directBlock125
  · exact directBlock126
  · exact directBlock127
  · exact directBlock128
  · exact directBlock129
  · exact directBlock130
  · exact directBlock131
  · exact directBlock132
  · exact directBlock133
  · exact directBlock134
  · exact directBlock135
  · exact directBlock136
  · exact directBlock137
  · exact directBlock138
  · exact directBlock139
  · exact directBlock140
  · exact directBlock141
  · exact directBlock142
  · exact directBlock143
  · exact directBlock144
  · exact directBlock145
  · exact directBlock146
  · exact directBlock147
  · exact directBlock148
  · exact directBlock149
  · exact directBlock150
  · exact directBlock151
  · exact directBlock152
  · exact directBlock153
  · exact directBlock154
  · exact directBlock155
  · exact directBlock156
  · exact directBlock157
  · exact directBlock158
  · exact directBlock159
  · exact directBlock160
  · exact directBlock161
  · exact directBlock162
  · exact directBlock163
  · exact directBlock164
  · exact directBlock165
  · exact directBlock166
  · exact directBlock167
  · exact directBlock168
  · exact directBlock169
  · exact directBlock170
  · exact directBlock171
  · exact directBlock172
  · exact directBlock173
  · exact directBlock174
  · exact directBlock175
  · exact directBlock176
  · exact directBlock177
  · exact directBlock178
  · exact directBlock179
  · exact directBlock180
  · exact directBlock181
  · exact directBlock182
  · exact directBlock183
  · exact directBlock184
  · exact directBlock185
  · exact directBlock186
  · exact directBlock187
  · exact directBlock188
  · exact directBlock189
  · exact directBlock190
  · exact directBlock191
  · exact directBlock192

theorem directChecked (i : DirectIndex) : checkStored i = true := by
  let batch : Fin 193 := ⟨i.val / 32, by have := i.isLt; omega⟩
  let offset : Fin 32 := Fin.ofNat 32 i.val
  have hi : directBlockIndex batch offset = i := Fin.ext (Nat.div_add_mod _ _)
  have h := List.all_eq_true.mp (direct_block_checked batch) offset (List.mem_finRange offset)
  rwa [hi] at h

end Rubik.Cube.Odd.HTM.DiameterEndgame
