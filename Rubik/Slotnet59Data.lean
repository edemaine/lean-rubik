module

public import Rubik.OneTurnStage

/-! The 59 one-column-turn stages from the slotnet59 appendix, in table order. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

def batch0 : List OneTurnStage := [
  ⟨singmaster (speffzFace 4) 2 .clockwise,
    unpackReferenceWord 27 0x25a819dd0c2a6b16601a9124ec4d2147a530aa993, unpackReferenceWord 6 0x4c64d7ad7,
    [[9, 14, 22, 23]], [[0, 1, 4, 10]]⟩,
  ⟨singmaster (speffzFace 2) 2 .clockwise,
    unpackReferenceWord 27 0xba49021e6026544aa8542b1269296f0445c95e8, unpackReferenceWord 6 0x56a540664,
    [[4, 8, 9, 18]], [[2, 4, 11, 21]]⟩,
  ⟨singmaster (speffzFace 4) 2 .clockwise,
    unpackReferenceWord 24 0x8905b294c2106a264e5181a6e152989092, unpackReferenceWord 6 0x4c64e4b80,
    [[3, 10, 6, 18]], [[6, 16, 22, 13]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 22 0x43ba794a117b57a292454c22e64c0ae4, unpackReferenceWord 6 0xee9d2ad2,
    [[4, 21, 14, 17]], [[1, 19, 5, 4]]⟩,
  ⟨singmaster (speffzFace 4) 2 .clockwise,
    unpackReferenceWord 26 0x1b903b270cb9e4b80a47165281043aa7957697, unpackReferenceWord 6 0x4c64d7ad7,
    [[4, 19, 13, 21]], [[0, 12, 7, 14]]⟩,
  ⟨singmaster (speffzFace 2) 2 .clockwise,
    unpackReferenceWord 26 0x2e90a9e9b050c85585431a79c60c20c4aa89e6, unpackReferenceWord 6 0x56a540664,
    [[1, 20, 21, 15]], [[1, 9, 18, 10]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 29 0x2656f542117ad7a25986081a5c1649ad080727a0b103, unpackReferenceWord 6 0x4c64d7ad7,
    [[0, 19, 10, 13]], [[4, 14, 23, 16]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 25 0x292055465671839080032a70079000961d69a4, unpackReferenceWord 6 0xee9d2ad2,
    [[2, 17, 5, 6]], [[2, 9, 15, 16]]⟩
]

def batch1 : List OneTurnStage := [
  ⟨singmaster (speffzFace 4) 2 .clockwise,
    unpackReferenceWord 25 0x25281b8322701b92416da404e7a834d3986093, unpackReferenceWord 6 0x4c64e4b80,
    [[0, 4, 3, 22]], [[3, 12, 10, 8]]⟩,
  ⟨singmaster (speffzFace 2) 2 .clockwise,
    unpackReferenceWord 15 0x27203b24987080724a2b100, unpackReferenceWord 6 0x4a952ad2,
    [[2, 12, 11, 5]], [[12, 17, 23, 20]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 29 0x256014c64c00452299640ec9e96459976570a8159a44, unpackReferenceWord 6 0x4c64d7ad7,
    [[4, 12, 9, 7]], [[0, 17, 21, 11]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 25 0x27203a481521d2943aa706e097b579a45ab580, unpackReferenceWord 6 0x56a552ad2,
    [[5, 12, 6, 18]], [[1, 11, 23, 3]]⟩,
  ⟨singmaster (speffzFace 4) 2 .clockwise,
    unpackReferenceWord 19 0x10ec9e502d929ac54972174a4280, unpackReferenceWord 6 0x94a057ad7,
    [[8, 16, 10, 21]], [[6, 14, 21, 12]]⟩,
  ⟨singmaster (speffzFace 2) 2 .clockwise,
    unpackReferenceWord 21 0x36270972579932d392b000a291c5124, unpackReferenceWord 6 0x4a952ad2,
    [[5, 11, 16, 14]], [[3, 17, 20, 11]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 24 0x4d84c16250a85c75c49851e99ca0c4147a68, unpackReferenceWord 6 0x9ee0d7ad7,
    [[6, 17, 7, 9]], [[6, 19, 13, 8]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 22 0x487483118a27b81765515a95524987080, unpackReferenceWord 6 0x56a540ba4,
    [[1, 8, 4, 9]], [[8, 20, 23, 15]]⟩
]

def batch2 : List OneTurnStage := [
  ⟨singmaster (speffzFace 4) 2 .clockwise,
    unpackReferenceWord 22 0x2c9012259441a8065a8190a01512fa15, unpackReferenceWord 6 0x4c64e4b80,
    [[3, 21, 22, 18]], [[0, 9, 22, 16]]⟩,
  ⟨singmaster (speffzFace 2) 2 .clockwise,
    unpackReferenceWord 24 0xa6c1432a7001ba59255465410c52a99d2652, unpackReferenceWord 6 0x56a540664,
    [[5, 14, 6, 23]], [[1, 5, 2, 17]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 22 0xef9d7ad794462805221202c9130aa993, unpackReferenceWord 6 0x91b013193,
    [[4, 9, 11, 8]], [[0, 18, 8, 13]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 17 0x25b014ef4c0ba416da44a6d168, unpackReferenceWord 6 0x56a540ba4,
    [[3, 20, 19, 4]], [[2, 21, 20, 9]]⟩,
  ⟨singmaster (speffzFace 4) 2 .clockwise,
    unpackReferenceWord 23 0x246c0701625008913086993958053998093, unpackReferenceWord 6 0x91b013193,
    [[6, 10, 23, 21]], [[6, 13, 22, 8]]⟩,
  ⟨singmaster (speffzFace 2) 2 .clockwise,
    unpackReferenceWord 21 0x6e96416ea55a061154ec4d309d993, unpackReferenceWord 6 0x4a952ad2,
    [[9, 16, 14, 23]], [[3, 19, 16, 18]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 23 0x12252983be709511da150176579025c75e6, unpackReferenceWord 6 0x9ee0d7ad7,
    [[7, 11, 10, 12]], [[8, 10, 22, 9]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 22 0x199271830ca9e96c54a92054a5a6c141, unpackReferenceWord 6 0x56a540ba4,
    [[9, 15, 23, 21]], [[1, 6, 3, 15]]⟩
]

def batch3 : List OneTurnStage := [
  ⟨singmaster (speffzFace 4) 2 .clockwise,
    unpackReferenceWord 27 0x26492e025b810686049526d24d4a944e65c75c2, unpackReferenceWord 6 0x4c64d7ad7,
    [[4, 23, 9, 6]], [[8, 10, 22, 13]]⟩,
  ⟨singmaster (speffzFace 2) 2 .clockwise,
    unpackReferenceWord 29 0x24640680ba406e94256a5664dd4e76030ea9e40ab980, unpackReferenceWord 6 0x56a540ba4,
    [[4, 10, 21, 23]], [[12, 20, 14, 21]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 23 0x13a930a964599c5eb5c1b25148a53598593, unpackReferenceWord 6 0x4c64d7ad7,
    [[0, 18, 17, 1]], [[6, 12, 7, 19]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 30 0xa5b157257967a6c1430671839a7183092a471522812e5, unpackReferenceWord 6 0x56a552ad2,
    [[3, 16, 20, 21]], [[2, 19, 17, 12]]⟩,
  ⟨singmaster (speffzFace 4) 2 .clockwise,
    unpackReferenceWord 26 0x2c91312aa130a85eb5c49a5b819dc0d6a47156, unpackReferenceWord 6 0x94a057ad7,
    [[12, 18, 17, 22]], [[0, 7, 4, 22]]⟩,
  ⟨singmaster (speffzFace 2) 2 .clockwise,
    unpackReferenceWord 29 0x151954a61c24800ab9a49ec0e5b010422e6964a59140, unpackReferenceWord 6 0x56a552ad2,
    [[1, 17, 11, 20]], [[4, 5, 8, 23]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 19 0x136130ef9d212da12005ae99291c5, unpackReferenceWord 6 0x94a057ad7,
    [[10, 13, 17, 11]], [[0, 21, 11, 1]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 25 0x5ba992c015a061154cb4e654654292b027683, unpackReferenceWord 6 0x56a552ad2,
    [[9, 14, 16, 12]], [[5, 21, 11, 6]]⟩
]

def batch4 : List OneTurnStage := [
  ⟨singmaster (speffzFace 4) 2 .clockwise,
    unpackReferenceWord 14 0x3b2790854b556a47156, unpackReferenceWord 6 0x4c64d7ad7,
    [[11, 19, 22, 12]], [[0, 9, 18, 17]]⟩,
  ⟨singmaster (speffzFace 2) 2 .clockwise,
    unpackReferenceWord 22 0x4cb4c5ba94a6ac2495295a5b166546542, unpackReferenceWord 6 0x4a952ad2,
    [[11, 20, 14, 19]], [[1, 15, 20, 21]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 17 0x296459ee0d2b520ef9d356c553, unpackReferenceWord 8 0x925281029b85,
    [[1, 10, 11, 13]], [[1, 21, 13, 3]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 21 0x16ea640d6a969c1be5a6c1669ea0c2, unpackReferenceWord 6 0x56a540ba4,
    [[4, 9, 19, 11]], [[6, 12, 9, 17]]⟩,
  ⟨singmaster (speffzFace 4) 2 .clockwise,
    unpackReferenceWord 21 0x3b279692850642402a4a6b1402a5a81, unpackReferenceWord 6 0x9ee0d7ad7,
    [[0, 10, 7, 21]], [[3, 18, 17, 10]]⟩,
  ⟨singmaster (speffzFace 2) 2 .clockwise,
    unpackReferenceWord 25 0x1212ba12095106a15985ba9925b0100110ba25, unpackReferenceWord 6 0x4a952ad2,
    [[8, 18, 19, 10]], [[2, 16, 14, 18]]⟩,
  ⟨singmaster (speffzFace 2) 2 .clockwise,
    unpackReferenceWord 11 0x25b0190800315ca67, unpackReferenceWord 6 0xa6c167b03,
    [[1, 3, 6, 4]], [[2, 3, 6, 5]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 9 0x1765791b003227, unpackReferenceWord 6 0xa4a143227,
    [[0, 7, 1, 3]], [[1, 6, 4, 7]]⟩
]

def batch5 : List OneTurnStage := [
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 6 0xee9e4640, unpackReferenceWord 8 0x4a9649c80c0,
    [[1, 2, 5, 3]], [[2, 6, 4, 3]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 8 0x91b0249ee0c0, unpackReferenceWord 6 0x4d84c1625,
    [[0, 1, 7, 4]], [[1, 6, 4, 7]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 8 0x9c80c114aa65, unpackReferenceWord 9 0x272030d89c0ba4,
    [[1, 5, 3, 2]], [[2, 5, 6, 4]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 8 0x5d95e7a5c143, unpackReferenceWord 8 0x6c94315aa67,
    [[0, 7, 1, 4]], [[0, 1, 6, 3]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 9 0x12a5ba7a5a143, unpackReferenceWord 3 0x56e9,
    [[2, 4, 3, 6]], [[3, 6, 5, 4]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 10 0x4ab4940c46289d4, unpackReferenceWord 9 0x15a9592c027a83,
    [[8, 14, 11, 15]], [[9, 12, 11, 14]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 11 0x3be7489496a59156, unpackReferenceWord 6 0xa6e165a81,
    [[8, 11, 10, 13]], [[9, 14, 11, 10]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 11 0x2718300a924987080, unpackReferenceWord 11 0x241c05c95e5a48141,
    [[9, 11, 15, 14]], [[8, 15, 10, 11]]⟩
]

def batch6 : List OneTurnStage := [
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 9 0xb640ef9c0b24, unpackReferenceWord 11 0x29285946053998093,
    [[10, 11, 12, 13]], [[8, 9, 13, 12]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 14 0x9951950a7a8316ea57257, unpackReferenceWord 8 0x4b96496c040,
    [[8, 14, 12, 10]], [[9, 10, 14, 11]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 12 0x5eb5c1118a25695bd5, unpackReferenceWord 8 0x48948312fa27,
    [[8, 12, 9, 11]], [[10, 12, 11, 13]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 11 0x2718300a924987080, unpackReferenceWord 5 0x12a6b152,
    [[9, 11, 15, 14]], [[8, 9, 11, 15]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 12 0x99272830489571d7, unpackReferenceWord 10 0x4ea4e4097ad7980,
    [[16, 21, 18, 23]], [[16, 22, 17, 18]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 12 0x15ba572579ea0d3bd3, unpackReferenceWord 11 0x27a835ed5c4a49168,
    [[16, 19, 23, 17]], [[19, 20, 23, 21]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 8 0x56f566159a42, unpackReferenceWord 9 0x2518196e069645,
    [[18, 21, 19, 22]], [[17, 22, 21, 23]]⟩,
  ⟨singmaster (speffzFace 4) 2 .half,
    unpackReferenceWord 12 0x5eb5e5998081b952d5, unpackReferenceWord 8 0xcb9c4a6b168,
    [[17, 18], [19, 23]], [[17, 23], [18, 22]]⟩
]

def batch7 : List OneTurnStage := [
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 13 0x246406a7a834ef4d21d2, unpackReferenceWord 8 0x907027a6c143,
    [[17, 21, 19, 18]], [[17, 20, 21, 18]]⟩,
  ⟨singmaster (speffzFace 4) 2 .counterclockwise,
    unpackReferenceWord 14 0x946065b81159a445eb5e8, unpackReferenceWord 7 0x139a8184093,
    [[17, 19, 23, 21]], [[16, 19, 18, 21]]⟩,
  ⟨singmaster (speffzFace 2) 2 .counterclockwise,
    unpackReferenceWord 13 0x32a79e8a840d2147a52, unpackReferenceWord 10 0x9c4aa80e816da44,
    [[16, 20, 23, 18]], [[19, 21, 20, 23]]⟩
]

def stages : List OneTurnStage :=
  batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7

theorem stages_length : stages.length = 59 := by decide

end Rubik.Cube.Slotnet59
