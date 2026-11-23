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

def physical61Templates : List StageTemplate :=
  stageTemplates id #[0, 1, 2, 3, 4, 5] words24to8 Network.split24to8 ++
  stageTemplates (Fin.castAdd 16) #[0, 1, 2, 3, 4, 5] words8to4 Network.split8to4 ++
  stageTemplates (Fin.natAdd 8) #[3, 2, 5, 4, 0, 1] words16to8 middleSplit ++
  stageTemplates (Fin.natAdd 8 ∘ Fin.castAdd 8) #[2, 3, 0, 1, 5, 4] words8to4 middlePairSplit ++
  stageTemplates (Fin.natAdd 8 ∘ Fin.natAdd 8) #[4, 5, 1, 0, 3, 2] words8to4 finalPairSplit

def StageTemplate.word (stage : StageTemplate) : List (Move 2) := stage.parsed.getD []

def StageTemplate.check (stage : StageTemplate) : Bool :=
  stage.parsed.isSome &&
  (stage.word.countP (fun t => t.2.1.1 == 0) ≤ 30) &&
  (stage.word.countP (fun t => t.2.1.1 == 1) ≤ 8) &&
  (stage.word.countP (fun t => t.2.1.1 == 2) = 2) &&
  checkBatch stage.word (Network.wirePermutation stage.swaps)

theorem physical61Templates_check : physical61Templates.all StageTemplate.check = true := by
  decide +native

theorem physical61Templates_length : physical61Templates.length = 61 := by decide

end Rubik.Cube
