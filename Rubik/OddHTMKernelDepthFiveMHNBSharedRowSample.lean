module

public import Rubik.OddHTMKernelDepthFiveMHNBSharedRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbSharedRow3 : List (CosetColumnSource 85 × Nat) := [
  (⟨0, 3, 0, false, 3⟩, 0x0),
  (⟨1, 4371, 10, false, 47⟩, 0x0)
]

theorem mhnbSharedRow3_checked :
    checkMHNBSharedRow mhnbBasePrior 3 mhnbSharedRow3 2 false = true := by
  decide +kernel

theorem mhnbSharedRow3_sound (m : Fin 2) :
    CosetRowSound (mhnbFamilyPosition m) 20 3 physicalBits :=
  checkMHNBSharedRow_sound m mhnbBasePrior_sound mhnbSharedRow3_checked

def mhnbSharedRow10 : List (CosetColumnSource 85 × Nat) := [
  (⟨0, 10, 13, false, 3⟩, 0x0),
  (⟨1, 4378, 7, false, 47⟩, 0x0)
]

theorem mhnbSharedRow10_checked :
    checkMHNBSharedRow mhnbBasePrior 10 mhnbSharedRow10 2 false = true := by
  decide +kernel

theorem mhnbSharedRow10_sound (m : Fin 2) :
    CosetRowSound (mhnbFamilyPosition m) 20 10 physicalBits :=
  checkMHNBSharedRow_sound m mhnbBasePrior_sound mhnbSharedRow10_checked

def mhnbSharedRow3616 : List (CosetColumnSource 85 × Nat) := [
  (⟨0, 3616, 13, false, 40⟩, 0x0),
  (⟨1, 3669, 10, true, 1473⟩, 0x0),
  (⟨2, 34096, 15, false, 1943⟩, 0x0),
  (⟨3, 34149, 2, true, 5937⟩, 0x0),
  (⟨4, 3616, 13, false, 40⟩, 0x0),
  (⟨5, 3616, 13, false, 40⟩, 0x0),
  (⟨6, 3616, 13, false, 40⟩, 0x0),
  (⟨7, 3616, 13, false, 40⟩, 0x0),
  (⟨8, 3616, 13, false, 40⟩, 0x0),
  (⟨9, 3669, 10, true, 1473⟩, 0x0),
  (⟨10, 3669, 10, true, 1473⟩, 0x0),
  (⟨11, 3669, 10, true, 1473⟩, 0x0),
  (⟨12, 3669, 10, true, 1473⟩, 0x0),
  (⟨13, 3669, 10, true, 1473⟩, 0x0),
  (⟨14, 12724, 15, false, 2048⟩, 0x0),
  (⟨16, 12790, 7, false, 5831⟩, 0x0),
  (⟨18, 18367, 9, false, 5228⟩, 0x0),
  (⟨20, 21124, 1, true, 1428⟩, 0x0),
  (⟨22, 21190, 5, true, 1269⟩, 0x0),
  (⟨24, 27311, 5, true, 7409⟩, 0x0),
  (⟨28, 34096, 15, false, 1943⟩, 0x0)
]

theorem mhnbSharedRow3616_checked :
    checkMHNBSharedRow mhnbBasePrior 3616 mhnbSharedRow3616 21 false = true := by
  decide +kernel

theorem mhnbSharedRow3616_sound (m : Fin 2) :
    CosetRowSound (mhnbFamilyPosition m) 20 3616 physicalBits :=
  checkMHNBSharedRow_sound m mhnbBasePrior_sound mhnbSharedRow3616_checked

def mhnbSharedRow4480 : List (CosetColumnSource 85 × Nat) := [
  (⟨0, 4480, 10, false, 2014⟩, 0x0),
  (⟨1, 401, 0, false, 401⟩, 0x0),
  (⟨2, 34696, 1, false, 5344⟩, 0x0),
  (⟨3, 30664, 2, false, 2014⟩, 0x0),
  (⟨4, 4480, 10, false, 2014⟩, 0x0),
  (⟨5, 4480, 10, false, 2014⟩, 0x0),
  (⟨6, 4480, 10, false, 2014⟩, 0x0),
  (⟨7, 4480, 10, false, 2014⟩, 0x0),
  (⟨8, 4480, 10, false, 2014⟩, 0x0),
  (⟨9, 401, 0, false, 401⟩, 0x0),
  (⟨10, 401, 0, false, 401⟩, 0x0),
  (⟨11, 401, 0, false, 401⟩, 0x0),
  (⟨12, 401, 0, false, 401⟩, 0x0),
  (⟨13, 401, 0, false, 401⟩, 0x0),
  (⟨14, 14524, 8, true, 1507⟩, 0x0),
  (⟨15, 14524, 8, true, 1507⟩, 0x0),
  (⟨16, 10492, 11, true, 1284⟩, 0x0),
  (⟨17, 10492, 11, true, 1284⟩, 0x0),
  (⟨18, 17507, 3, true, 7769⟩, 0x0),
  (⟨19, 16422, 3, false, 5444⟩, 0x0),
  (⟨20, 24688, 12, false, 5855⟩, 0x0),
  (⟨21, 24688, 12, false, 5855⟩, 0x0),
  (⟨22, 20603, 2, false, 2145⟩, 0x0),
  (⟨23, 20603, 2, false, 2145⟩, 0x0),
  (⟨24, 27745, 5, false, 5440⟩, 0x0),
  (⟨25, 26487, 8, true, 7769⟩, 0x0),
  (⟨26, 34696, 1, false, 5344⟩, 0x0),
  (⟨27, 34696, 1, false, 5344⟩, 0x0),
  (⟨31, 30664, 2, false, 2014⟩, 0x0),
  (⟨32, 30664, 2, false, 2014⟩, 0x0),
  (⟨33, 30664, 2, false, 2014⟩, 0x0),
  (⟨38, 4480, 10, false, 2014⟩, 0x0),
  (⟨60, 24688, 12, false, 5855⟩, 0x0)
]

theorem mhnbSharedRow4480_checked :
    checkMHNBSharedRow mhnbBasePrior 4480 mhnbSharedRow4480 33 false = true := by
  decide +kernel

theorem mhnbSharedRow4480_sound (m : Fin 2) :
    CosetRowSound (mhnbFamilyPosition m) 20 4480 physicalBits :=
  checkMHNBSharedRow_sound m mhnbBasePrior_sound mhnbSharedRow4480_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
