# Rubik's Cube algorithms formalized in Lean

## Jeremy Mrzyglocki, Tomas Rokicki, Maxine Perroni-Scharf, and Erik D. Demaine

Lean 4 formalization of our paper [*Solving Large Rubik's Cubes within a Factor of 1.15 + o(1) of Optimal*](https://arxiv.org/abs/2611.11018).

## Main results

For $n \times n \times n$ cubes and $n \times n \times 1$ flat cubes, a leading coefficient $c$ gives a worst-case bound of $(c+\varepsilon)n^2/\log_2 n$ slice turns for every $\varepsilon>0$ and all sufficiently large $n$.

| Result | Puzzle | Move coefficient | Ratio to counting lower bound | Running time |
| --- | --- | ---: | ---: | --- |
| [Original paper](https://arxiv.org/abs/2611.11018v1) | n×n×n | 30.5 | <2.37 | O(n²) |
| [Revised paper](https://arxiv.org/abs/2611.11018v2) | n×n×n | 14.75 | <1.15 | O(n²) |
| Lean solver ([even](Rubik/Slotnet61GeometryQuadratic.lean#L16), [odd](Rubik/Slotnet61GeometryQuadratic.lean#L36)) | n×n×n | 13.884 | ≈1.07779 | O(n²) |
| Lean lookahead solver ([even](scripts/slotnet61/Certified.lean#L61), [odd](scripts/slotnet61/Certified.lean#L81)) | n×n×n | 13.46494 | <1.04526 | O(n²) |
| [Original paper](https://arxiv.org/abs/2611.11018v1) | n×n×1 | 1.5 | <2.322 | — |
| [Revised paper](https://arxiv.org/abs/2611.11018v2) | n×n×1 | 0.75 | <1.161 | — |
| Lean solver ([even](Rubik/FlatTernaryRAMTheorem.lean#L247), [odd](Rubik/FlatTernaryRAMTheorem.lean#L267)) | n×n×1 | 413/626 ≈ 0.659744 | <1.021 | O(n²) |
| Lean four-choice solver ([even](Rubik/FlatFourChoiceRAMTheorem.lean#L247), [odd](Rubik/FlatFourChoiceRAMTheorem.lean#L267)) | n×n×1 | 209871/319742 ≈ 0.656376 | <1.0157 | O(n²) |
| Lean 21-pass solver ([even](Rubik/FlatJointRAMTheorem.lean#L262), [odd](Rubik/FlatJointOddRAMTheorem.lean#L200)) | n×n×1 | 34349/53152 ≈ 0.64624097 | <1.00000054 | O(n²) |

The Lean word-RAM solvers start from encoded colors and fixed lookup tables. The n×n×n programs also take a fixed number of scalar registers derived from the dimensions. The time bounds include geometry descriptor generation, including odd-cube padding. The lookahead, three-choice, and four-choice solvers also build their score tables within those bounds. The 21-pass solver uses a routing table of constant size in n whose existence follows from the covering proof.

## Ideas beyond the revised paper

- **Wider strips for biased stages.** In the n×n×n solver, a stage whose default choice is common can group more rows together because most columns need only a few exceptions. The solver chooses row preparations to keep the number of costly columns small. [Strip widths](Rubik/Slotnet61Widths.lean) · [Row selection](Rubik/Slotnet61RowSelection.lean)
- **Splitting 24 wires.** Work backward from the desired eight wires. Each twelve-wire block has a quartet and an octet. Three switches choose one of eight patterns. Seven mark one fixed wire in the quartet and one representative from each XOR translation class of triples in the octet. The eighth marks three wires in the quartet and one in the octet. Three switches translate each octet. We alternate XOR translations of one quartet with rotations of the other by one and two positions. The unique marked or missing wire in the second quartet reveals the rotation. We can then undo its final swaps with the first quartet and read the XOR translation. This keeps all 65,536 cuts distinct while mixing wires between blocks. The next four switches reach 130,896, 242,525, 404,413, and 583,765 cuts. Four more cover all 735,471. Within the first six switches traced backward, we can change the order of the marked wires without changing any of the 64 cuts. We choose the order to make the finisher cheaper. [24-wire splitter](Rubik/Slotnet61LookaheadSplitter.lean#L25)
- **Splitting 16 wires.** Again working backward, six switches on one group of eight and five on the other give 64 and 32 ways to pick four wires from each. The next switch doubles these 2,048 combinations. The last four switches reach 7,492, 11,006, 12,720, and finally all 12,870 splits. Only 150 require the first switch to be on. After the last seven switches are traced backward, wires 0, 6, 12, and 13 are always on the same side of the cut, as are wires 2, 7, 8, and 15. Reordering within either quartet at the preceding switch gives the finishers a cheaper sticker order. [16-wire splitter](Rubik/Slotnet61LookaheadSplitter.lean#L57) · [Quartet invariant](scripts/slotnet61/Certified.lean#L142)
- **Lookahead when splitting colors.** The 24-wire splitter starts with its cheapest route to the requested cut. The first finishing switch can stay off for 32 of the 35 complementary palette pairs. For each of the other three, the solver chooses the cheapest splitter route that puts the stickers in an accepted order. This keeps the first finishing switch off for every coloring and uses at most four splitter routes per cut. To compare opening switches, we count the cheapest route’s cost 32 times and add the three fallback costs. This favors switches that make the exceptions cheap too. The 16-wire phase scores both eight-wire finishers and uses at most seven routes per cut. [Fixed switch](scripts/slotnet61/Certified.lean#L123) · [Route generation](scripts/slotnet61/generate_first.cpp#L114)
- **Three choices in the first pass for n×n×1.** A column turn can be applied directly or conjugated by either of two row turns. A weighted covering argument lets this pass use wider strips before two binary passes finish the board. [Three-choice pass](Rubik/FlatTernaryActions.lean) · [Covering argument](Rubik/FlatTernaryCover.lean)
- **Four choices in the first pass for n×n×1.** Conjugating by both rows adds a fourth choice. The covering argument charges a base cost per row and adds surcharges for requests of mass at most nine and at most seven. Concentrating these cumulative counts gives first-pass strips of asymptotic width 1.59871 log₂ n. [Four-choice pass](Rubik/FlatFourChoiceActions.lean) · [Covering argument](Rubik/FlatFourChoiceCover.lean)
- **Joint route selection across 21 passes for n×n×1.** For each of the six orbit states, either 349,525 or 349,526 of the 2,097,152 routes solve it. Lean counts how often two successful routes agree on any subset of passes. At each pass it reuses the counts for each pair of orbit states. A second-moment argument then gives small palettes that work for every block of rows. This lets the solver handle about 8.124 log₂ n rows per strip, enough to offset the extra passes. [Orbit recurrence](Rubik/FlatJointRouting.lean) · [Overlap proof](Rubik/FlatJointCover.lean) · [Block palettes](Rubik/FlatJointBlocks.lean)

## Other bounds

- The original $n \times n \times n$ solver has leading coefficient 30.5. Its word-RAM implementation takes $O(N)$ time and $O(\sqrt{N}\log N)$ auxiliary words on an encoded coloring of size $N = \Theta(n^2)$. [Formal abstract](Rubik/Abstract.lean) · [Even](Rubik/RawRAMAsymptotics.lean#L19) · [Odd](Rubik/OddRawRAMAsymptotics.lean#L77)
- The original solver is within a factor of 2.37 of optimal for all but a vanishing fraction of reachable states. [Even](Rubik/Approximation.lean#L111) · [Odd](Rubik/OddApproximation.lean#L119)
- The development includes a [finite Gray-code bound for flat cubes](Rubik/FlatGrayOdd.lean), [finite bounds for even cubes](Rubik/EvenFinite.lean#L181), and a [14-turn bound for solving their corners](Rubik/CornerDiameter.lean#L85).
- Lean proves a [42-face-turn bound for 3×3×3 outer-turn scrambles](Rubik/OddHTMDiameterBound.lean#L1505) and a [44-move bound for the reduced pieces of odd cubes](Rubik/OddHTMDiameterBound.lean#L1618), including center alignment. Development toward the exact 20-turn bound lives on the `twenty` branch.

## Build

With Elan installed, run `lake build` from the repository root. The library entry point is [`Rubik.lean`](Rubik.lean).

To limit memory use on a cold build, check the 3×3×3 certificates in pairs before the full build.

```bash
parts=(
  Rubik.OddHTMDiameterEndgamePart{0..83}
  Rubik.OddHTMDiameterEndgameWitnessPart{0..11}
  Rubik.OddHTMDiameterEndgameNineteenPart{0..83}
  Rubik.OddHTMDiameterEndgameNineteenWitnessPart{0..55}
  Rubik.OddHTMCornerElevenPart{0..23}
  Rubik.OddHTMDiameterOrbitThirteenPart{0..21}
  Rubik.OddHTMDiameterOrbitTwelvePart{0..21}
  Rubik.OddHTMDiameterOrbitBeltPart{0..7}
)
for ((i=0; i<${#parts[@]}; i+=2)); do
  lake build "${parts[@]:i:2}" || exit 1
done
lake build
```

Import `Rubik.Abstract` for the self-contained cube definitions and move-bound theorem. Lean checks the proof through [`Rubik.AbstractBridge`](Rubik/AbstractBridge.lean).

For the 13.46494 bound, run `python scripts/slotnet61/verify.py` with NumPy and a C++20 compiler installed. This generates and checks the route certificates in `.lake` and builds the module `Rubik.Slotnet61LookaheadCertified` with the move and word-RAM theorems for both parities.

The certificate checks 35 of the 70 palettes directly in each phase. [Complementing a palette](Rubik/Slotnet61LookaheadFinisherCircuit.lean#L102) flips just the last two switches of its eight-wire finisher. Neither affects the branch counts used to set strip widths, so Lean derives the other 35 cases with the same counts. The 16-wire splitter also shares its selector across complements of the second palette. Lean reconstructs the finisher choices from three Boolean circuits and stores sparse route data only on the cuts where it changes.

## License

Copyright 2026 the Lean Rubik authors. Released under the [Apache License 2.0](LICENSE).
