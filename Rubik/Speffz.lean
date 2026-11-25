module

public import Rubik.CenterMoves

/-! The paper's 24 center positions in Speffz order. -/

@[expose] public section

namespace Rubik.Cube

def speffzFace : ℕ → Face
  | 0 => upFace
  | 1 => leftFace
  | 2 => frontFace
  | 3 => rightFace
  | 4 => backFace
  | _ => downFace

/-- Put a sticker at face-relative coordinates (right, up). -/
def faceSticker {m : ℕ} (f : Face) (h v : Coord m) : Sticker m :=
  match f with
  | (.y, true) => ⟨((h, (0, true), reflect v), (.y, true)), rfl⟩
  | (.x, false) => ⟨(((0, false), v, h), (.x, false)), rfl⟩
  | (.z, true) => ⟨((h, v, (0, true)), (.z, true)), rfl⟩
  | (.x, true) => ⟨(((0, true), v, reflect h), (.x, true)), rfl⟩
  | (.z, false) => ⟨((reflect h, v, (0, false)), (.z, false)), rfl⟩
  | (.y, false) => ⟨((h, (0, false), v), (.y, false)), rfl⟩

/-- Speffz indexes the six faces by U, L, F, R, B, D, starting in the
top-left quadrant and proceeding clockwise on each face. -/
def speffz {m : ℕ} (rowDepth colDepth : Fin (m + 1)) (i : Fin 24) : Sticker m :=
  let face := speffzFace (i.val / 4)
  let a : Coord m := (colDepth, false)
  let b : Coord m := (rowDepth, true)
  match i.val % 4 with
  | 0 => faceSticker face a b
  | 1 => faceSticker face b (reflect a)
  | 2 => faceSticker face (reflect a) (reflect b)
  | _ => faceSticker face (reflect b) a

/-- Read a turn in the appendix's notation. The leading depths in this
certificate are at most three, including depth one when omitted. -/
def parseReferenceTurnChars (token : List Char) : Option (Move 2) := do
  let (depth, core) : Fin 3 × List Char := match token with
    | '2' :: rest => (1, rest)
    | '3' :: rest => (2, rest)
    | rest => (0, rest)
  let letter ← core.head?
  let side ← match letter with
    | 'U' => some upFace
    | 'L' => some leftFace
    | 'F' => some frontFace
    | 'R' => some rightFace
    | 'B' => some backFace
    | 'D' => some downFace
    | _ => none
  let suffix ← match core.drop 1 with
    | [] => some Suffix.clockwise
    | ['2'] => some Suffix.half
    | ['\''] => some Suffix.counterclockwise
    | _ => none
  pure (singmaster side depth suffix)

def parseReferenceTurn (token : String) : Option (Move 2) :=
  parseReferenceTurnChars token.toList

/-- Split at literal spaces, retaining empty tokens so the parser rejects them. -/
def splitReferenceTokens : List Char → List Char → List (List Char)
  | [], acc => [acc.reverse]
  | c :: rest, acc =>
    if c = ' ' then acc.reverse :: splitReferenceTokens rest []
    else splitReferenceTokens rest (c :: acc)

def parseReferenceWord (text : String) : Option (List (Move 2)) :=
  (splitReferenceTokens text.toList []).mapM parseReferenceTurnChars

end Rubik.Cube
