module

public import Rubik.OddHTMDiameterEndgameRaw
public import Rubik.OddHTMDiameterEndgameNineteenData

/-! Check the upgraded routes using packed sticker images. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame.Nineteen

abbrev ShortIndex := Fin (32 * 887)

def shortRecord (i : ShortIndex) : Nat := packedRecord shortWords 122 i

def shortFront (i : ShortIndex) : FrontIndex := Fin.ofNat 2688 (shortRecord i % 2^22)

def shortTail (i : ShortIndex) : TailIndex := Fin.ofNat 960 (shortRecord i % 2^22 / 2688)

def shortIndex (code : Nat) : ShortIndex := Fin.ofNat _ ((code - directStart) / 32)

def targetRoute (code : Nat) : Route :=
  if code < directStart then pairRoute code
  else
    let i := shortIndex code
    ⟨Fin.ofNat 16 (code - directStart), shortFront i, shortTail i⟩

def targetReversed (code : Nat) : Bool :=
  if code < directStart then pairReversed code else directReversed code

def checkUpgradeRecords (frontCode tailCode code : Nat) : Bool :=
  let route := targetRoute code
  let c := frontRecord route.front
  let d := tailRecord route.tail
  (decide (directStart ≤ code) || decide (lengthOf c + lengthOf d ≤ 19)) &&
    checkMatchRecords frontCode tailCode c d route.symmetry (targetReversed code)

def checkUpgrade (i : FrontIndex) (j : TailIndex) (code : Nat) : Bool :=
  checkUpgradeRecords (frontRecord i) (tailRecord j) code

def upgradeTails (frontLength : Nat) : List TailIndex :=
  tailsByLength[(Fin.ofNat 13 frontLength).val]

def checkUpgradeCases (frontCode : Nat) : List TailIndex → Nat → Bool
  | [], _ => true
  | j :: js, row => checkUpgradeRecords frontCode (tailRecord j) (row % 2 ^ 27) &&
      checkUpgradeCases frontCode js (row >>> 27)

def checkUpgradeRow (i : FrontIndex) (row : Nat) : Bool :=
  let a := frontRecord i
  checkUpgradeCases a (upgradeTails (lengthOf a)) row

def oldCode (d : DirectIndex) : Nat := packedRecord oldRoutes 27 d

def checkOld (d : DirectIndex) : Bool :=
  checkUpgrade (directFront d) (directTail d) (oldCode d)

end Rubik.Cube.Odd.HTM.DiameterEndgame.Nineteen
