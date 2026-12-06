# Rubik's Cube algorithms formalized in Lean

## Jeremy Mrzyglocki, Tomas Rokicki, Maxine Perroni-Scharf, and Erik D. Demaine

Lean 4 formalization of our paper [*Solving Large Rubik's Cubes within a Factor of 1.15 + o(1) of Optimal*](https://arxiv.org/abs/2611.11018).

## Main results

- Every reachable cube of sufficiently large side length $n$ can be solved in at most $(30.5 + \varepsilon)n^2/\log_2 n$ slice turns for any $\varepsilon > 0$. [Formal abstract](Rubik/Abstract.lean)
- The solution length is within a factor of 2.37 of optimal for all but a vanishing fraction of reachable states. [Even](Rubik/Approximation.lean#L111) · [Odd](Rubik/OddApproximation.lean#L119)
- The formalized word-RAM solver achieves the same move bound in $O(N)$ time and $O(\sqrt{N}\log N)$ auxiliary words from an encoded coloring of size $N = \Theta(n^2)$. [Even](Rubik/RawRAMAsymptotics.lean#L36) · [Odd](Rubik/OddRawRAMAsymptotics.lean#L77)
- The checked lookahead policy solves sufficiently large reachable cubes in at most $(13.63744 + \varepsilon)n^2/\log_2 n$ slice turns, about $1.05865$ times the counting lower-bound coefficient. [Even and odd](scripts/slotnet61/Certified.lean)
- A deterministic solver uses at most $(13.884 + \varepsilon)n^2/\log_2 n$ slice turns for sufficiently large cubes, about $1.0778$ times the counting lower-bound coefficient. It runs in $O(n^2)$ word-RAM time from encoded colors and fixed lookup tables, including geometry descriptor generation. [Even](Rubik/Slotnet61GeometryQuadratic.lean#L16) · [Odd](Rubik/Slotnet61GeometryQuadratic.lean#L36)

## Other bounds

- Every reachable flat cube of sufficiently large side length $n$ can be solved in at most $(413/626 + \varepsilon)n^2/\log_2 n$ slice turns for any $\varepsilon > 0$. The coefficient is about $0.659744$, less than $1.021$ times the counting lower-bound coefficient. [Even and ratio](Rubik/FlatTernaryAsymptotics.lean) · [Odd](Rubik/FlatTernaryOdd.lean) · [Finite Gray-code bound](Rubik/FlatGrayOdd.lean)
- The development includes [finite bounds for even cubes](Rubik/EvenFinite.lean#L181) and a [14-turn bound for solving their corners](Rubik/CornerDiameter.lean#L85).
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

For the 13.63744 bound, run `python scripts/slotnet61/verify.py` with NumPy and a C++20 compiler installed. This generates and checks the route certificates in `.lake` and builds the module `Rubik.Slotnet61LookaheadCertified`.

## License

Copyright 2026 the Lean Rubik authors. Released under the [Apache License 2.0](LICENSE).
