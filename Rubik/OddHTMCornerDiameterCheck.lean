module

public import Rubik.OddHTMCornerAnchor
public import Rubik.OddHTMBitmap
public meta import Rubik.OddHTMCornerAnchor
public meta import Rubik.OddHTMBitmap
import Mathlib.Tactic

/-! Enumerate the 3,674,160 oriented corner states that fix a reference corner.
The permutation and twist transition tables are computed separately. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace CornerAnchor

open CosetBitmap

def step (t : Turn) (k : Key) : Key := encode ((decode k).comp (generatorCornerAction t))

structure MoveTable where
  permutation : Vector (Fin 5040) 5040
  twist : Vector (Fin 729) 729

def table (t : Turn) : MoveTable :=
  ⟨Vector.ofFn fun p : Fin 5040 =>
    (denseKey (step t ((permIndex 7).symm p, fun _ => 0))).1,
   Vector.ofFn fun q : Fin 729 =>
    (denseKey (step t (1, twistIndex.symm q))).2⟩

def MoveTable.apply (table : MoveTable) (index : Index) : Index :=
  let (c, e) := (finProdFinEquiv (m := 5040) (n := 729)).symm index
  finProdFinEquiv (table.permutation[c.val], table.twist[e.val])

def moveTables : List (Turn × MoveTable) := moves.map fun t => (t, table t)

structure SearchState where
  visited : ByteArray
  frontier : Array Index

def insertNew (s : SearchState) (i : Index) : SearchState :=
  if marked s.visited i.val then s
  else ⟨CosetBitmap.insert s.visited i.val, s.frontier.push i⟩

def nextFrontier (s : SearchState) : SearchState :=
  s.frontier.foldl (fun acc i =>
    moveTables.foldl (fun prior (_, table) => insertNew prior (table.apply i)) acc)
    ⟨s.visited, #[]⟩

def startIndex : Index := rank (encode (wordCornerAction []))

def start : SearchState :=
  ⟨CosetBitmap.insert (CosetBitmap.empty 3674160) startIndex.val, #[startIndex]⟩

def search (radius : Nat) : SearchState := radius.fold (fun _ _ s => nextFrontier s) start

def check (radius : Nat) : Bool :=
  let s := search radius
  (List.finRange 3674160).all fun i => marked s.visited i.val

set_option maxRecDepth 8192 in
theorem fixedCorner_checked : check 11 = true := by
  decide +native

end CornerAnchor
end Rubik.Cube.Odd.HTM
