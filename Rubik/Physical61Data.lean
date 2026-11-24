module

public import Rubik.CenterGrid
public import Rubik.WireEmbedding
public import Rubik.Permnet61Color
public meta import Rubik.BatchCertificate
public meta import Rubik.WireEmbedding
public meta import Rubik.Permnet61Color

/-! Reference stages for permnet61 in the orientations used on the complete
24-position orbit. All geometric checks are rerun after reorientation. -/

@[expose] public section

namespace Rubik.Cube

def faceIndex : Face → Network.Color
  | (.y, true) => 0
  | (.x, false) => 1
  | (.z, true) => 2
  | (.x, true) => 3
  | (.z, false) => 4
  | (.y, false) => 5

/-- Read a reorientation as the image of the six Speffz face indices.
Changing the sign of the face reverses the absolute angle of a quarter turn. -/
def reorient (faces : Array ℕ) (move : Move 2) : Move 2 :=
  let f := speffzFace (faces[(faceIndex (move.1, move.2.1.2)).val]?.getD 0)
  let angle := if move.2.1.2 = f.2 then move.2.2 else (inverse move).2.2
  (f.1, (move.2.1.1, f.2), angle)

def reindexWires {n : ℕ} (labels : Array ℕ) (stages : List (List (Fin n × Fin n))) :
    List (List (Fin n × Fin n)) :=
  stages.map (Network.liftSwaps (fun i => ⟨labels[i.val]?.getD 0 % n, Nat.mod_lt _ i.pos⟩))

def middleSplit : List (List (Fin 16 × Fin 16)) :=
  reindexWires #[4, 5, 6, 7, 1, 2, 3, 0, 13, 14, 15, 12, 11, 8, 9, 10] Network.split16to8

def middlePairSplit : List (List (Fin 8 × Fin 8)) :=
  reindexWires #[2, 3, 0, 1, 7, 4, 5, 6] Network.split8to4

def finalPairSplit : List (List (Fin 8 × Fin 8)) :=
  reindexWires #[3, 0, 1, 2, 6, 7, 4, 5] Network.split8to4

/-- The representative word and its expected transpositions in the full orbit. -/
structure StageTemplate where
  parsed : Option (List (Move 2))
  swaps : List (Fin 24 × Fin 24)

def stageTemplates {n : ℕ} (f : Fin n → Fin 24) (faces : Array ℕ)
    (words : List String) (stages : List (List (Fin n × Fin n))) : List StageTemplate :=
  (words.zip stages).map fun (text, swaps) =>
    ⟨(parseReferenceWord text).map (List.map (reorient faces)), Network.liftSwaps f swaps⟩

/-- Read successive six-bit turn codes from an offline transcription of the reference words. -/
def unpackReferenceWord : Nat → Nat → List (Move 2)
  | 0, _ => []
  | n + 1, code =>
    let digit := code % 64
    let face := speffzFace (digit % 6)
    let depth := Fin.ofNat 3 (digit / 6 % 3)
    let suffix := match digit / 18 with
      | 0 => Suffix.clockwise
      | 1 => Suffix.half
      | _ => Suffix.counterclockwise
    singmaster face depth suffix :: unpackReferenceWord n (code / 64)

def stageTemplatesOfWords {n : ℕ} (f : Fin n → Fin 24) (faces : Array ℕ)
    (words : List (List (Move 2))) (stages : List (List (Fin n × Fin n))) : List StageTemplate :=
  (words.zip stages).map fun (word, swaps) =>
    ⟨some (word.map (reorient faces)), Network.liftSwaps f swaps⟩

def physical61Templates : List StageTemplate :=
  let firstWords := [
    unpackReferenceWord 20 0x9e9a013a591cb4007296425c004143,
    unpackReferenceWord 18 0x1036423e66425ec5f39972179e8,
    unpackReferenceWord 20 0xc2a13bd35f44d72c95d3417b449a7,
    unpackReferenceWord 26 0x441679a452c57051520755431552b0020e9a25,
    unpackReferenceWord 26 0xa05966927292533494baa5123d41920c0081a44,
    unpackReferenceWord 26 0x9a40681675ef5b35d62c85973d65ec0e9125002,
    unpackReferenceWord 26 0xe9a019264aa4f24931894d23934ad080944167,
    unpackReferenceWord 26 0xc49250a952c4f55132094d445352d166040a27,
    unpackReferenceWord 20 0xa0390a4d4c1352ead44cc5074c09c4,
    unpackReferenceWord 24 0x1039a996e5d4c5750abd45cd50b5c11429e8,
    unpackReferenceWord 26 0x1259260e9295535554bad515454255167080068,
    unpackReferenceWord 12 0x53a4a6e005ca4a4a,
    unpackReferenceWord 20 0x25967b010c58a99672010c58a9064,
    unpackReferenceWord 12 0xd4a93393193c93527,
    unpackReferenceWord 8 0x96e06094a060,
    unpackReferenceWord 8 0xc971d7397ad7,
    unpackReferenceWord 8 0xd17257417b57,
    unpackReferenceWord 8 0x4b14ac48d488,
    unpackReferenceWord 8 0x429b45d29245,
    unpackReferenceWord 8 0x327b03c27203,
    unpackReferenceWord 8 0x645869645869,
    unpackReferenceWord 8 0x817ad78171d7,
    unpackReferenceWord 8 0xd15a95415195,
    unpackReferenceWord 8 0xe09ee0e09ca
  ]
  let middleWords := [
    unpackReferenceWord 16 0xb81089cad9a52896013a562d,
    unpackReferenceWord 25 0x26967007bc2c262c79c80c23269ec643903042,
    unpackReferenceWord 17 0x2d4add494ad569295455b856d5,
    unpackReferenceWord 18 0x4ee9599ee2c1325bca070643293,
    unpackReferenceWord 22 0x9259ac4c84edd5326c4e4b51240202040,
    unpackReferenceWord 15 0x1c5596af0f09cb68330365c,
    unpackReferenceWord 16 0x453a99672810c5ca9967b83,
    unpackReferenceWord 10 0xb5a4f54da4d1253,
    unpackReferenceWord 8 0x96c075948051,
    unpackReferenceWord 8 0x94607296a04e,
    unpackReferenceWord 8 0x6096e06094a,
    unpackReferenceWord 8 0x92c034908010,
    unpackReferenceWord 8 0x429b45d29245,
    unpackReferenceWord 8 0x6295a06295a,
    unpackReferenceWord 8 0x3e8bc4ce82c4,
    unpackReferenceWord 8 0x6095c06095c
  ]
  let pairWords := [
    unpackReferenceWord 8 0xd25201425b01,
    unpackReferenceWord 10 0x924280ca4b80380,
    unpackReferenceWord 16 0x4da174a65b01150a65201693,
    unpackReferenceWord 8 0x3290a00e92e,
    unpackReferenceWord 8 0xd25201425b01,
    unpackReferenceWord 8 0x7494805096c,
    unpackReferenceWord 8 0xca42803a4b80
  ]
  stageTemplatesOfWords id #[0, 1, 2, 3, 4, 5] firstWords Network.split24to8 ++
  stageTemplatesOfWords (Fin.castAdd 16) #[0, 1, 2, 3, 4, 5] pairWords Network.split8to4 ++
  stageTemplatesOfWords (Fin.natAdd 8) #[3, 2, 5, 4, 0, 1] middleWords middleSplit ++
  stageTemplatesOfWords (Fin.natAdd 8 ∘ Fin.castAdd 8) #[2, 3, 0, 1, 5, 4] pairWords middlePairSplit ++
  stageTemplatesOfWords (Fin.natAdd 8 ∘ Fin.natAdd 8) #[4, 5, 1, 0, 3, 2] pairWords finalPairSplit

def StageTemplate.word (stage : StageTemplate) : List (Move 2) := stage.parsed.getD []

def StageTemplate.check (stage : StageTemplate) : Bool :=
  stage.parsed.isSome &&
  (stage.word.countP (fun t => t.2.1.1 == 0) ≤ 30) &&
  (stage.word.countP (fun t => t.2.1.1 == 1) ≤ 8) &&
  (stage.word.countP (fun t => t.2.1.1 == 2) = 2) &&
  checkBatch stage.word (Network.wirePermutation stage.swaps)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem physical61Templates_check : physical61Templates.all StageTemplate.check = true := by
  decide +kernel

theorem physical61Templates_length : physical61Templates.length = 61 := by decide

end Rubik.Cube
