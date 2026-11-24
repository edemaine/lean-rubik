module

public import Rubik.OddHTMJobCover
public meta import Rubik.OddHTMJobCover
public meta import Rubik.OddHTMCoverTable
import Mathlib.Tactic

/-! Count the selected representatives by the edge stabilizer, as in
section 80 of the published hcoset program. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def stabilizerMask (views : List PreparedCoverView) (key : CoverKey) : ℕ :=
  views.foldr (fun view n => 2 * n + (view.key key.2 == key).toNat) 0

def twistCode (b : TwistKey) : ℕ :=
  (List.ofFn fun i => (b i).val).foldl (fun n d => 3 * n + d) 0

def countCanonicalTwists (views : List AxialJobView) (mask : ℕ) : ℕ :=
  let stabilizer := (views.zipIdx.filter fun (_, i) => mask.testBit i).map Prod.fst
  (twistVectors 7).countP fun b =>
    let n := twistCode b
    let full := extendTwists b
    stabilizer.all fun view => n ≤ twistCode (view.twist full)

def countSelectedJobs (data : ByteArray) : ℕ :=
  let edges := preparedAxialViews
  let corners := axialSymmetries.map axialJobView
  let (_, total, _) := foldKeys (A := ℕ × ℕ × Std.HashMap ℕ ℕ) (fun (cursor, total, cache) key =>
    if canonicalCode edges key = key.code then
      if data[cursor]?.getD 48 == 48 then (cursor + 1, total, cache)
      else
        let mask := stabilizerMask (edges[key.1.toNat]?.getD []) key
        match cache[mask]? with
        | some count => (cursor + 1, total + count, cache)
        | none =>
          let count := countCanonicalTwists corners mask
          (cursor + 1, total + count, cache.insert mask count)
    else (cursor, total, cache)) (0, 0, {})
  total

set_option maxRecDepth 16384 in
theorem countSelectedJobs_published : countSelectedJobs publishedTrits = 55882296 := by
  decide +native

end Rubik.Cube.Odd.HTM
