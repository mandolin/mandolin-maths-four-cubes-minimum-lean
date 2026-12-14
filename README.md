# The Minimum Number of Free Integer Parameters for the Four-Cube Equation

Wang Mite · [Preprint v1.1](https://hexagonmath.org/2612.00896v1) · [Theorem on page 1](https://mandolin.github.io/mandolin-maths-base/four-cubes/four-cubes-minimum-v1.1-en.pdf#page=1) · [Provenance](formalization.yaml)

How many unrestricted integer inputs does a polynomial parametrization of
$x^3+y^3+z^3+w^3=0$ need if we may use finitely many maps?

| Targets | Least possible maximum number of inputs per map |
| --- | ---: |
| Primitive integer solutions | **10** |
| All integer solutions | **11** |

For example, a finite family of ten-input maps can cover the primitive solutions.
Even if we add arbitrarily many more ten-input maps while keeping the family finite,
we cannot cover all integer solutions.

## Reading the statement

[Challenge.lean](Challenge.lean) defines the question using Mathlib alone.
[Solution.lean](Solution.lean) proves the single compared theorem
`FourCubesMinimum.Palomar.sharp_parameters`. Each of the two `IsLeast` assertions
gives both an attainable bound and an obstruction to every smaller bound.

Each coordinate is a rational polynomial. At **every** integer input the four
values must be integers and solve the equation. A target may be attained up to
permutation, which is equivalent here to including all 24 permutations of each
map. A primitive quadruple has coordinate gcd one. The first family may also
produce nonprimitive solutions. The second must reach every integer solution,
including zero. There is no bound on polynomial degree or on the size of the
finite family. The theorem does not minimize the number of maps.

## From construction to optimality

The [companion paper](https://hexagonmath.org/2612.00824v1) supplies a construction.
Its global multiplier accounts for the extra input for arbitrary content.
The lower bounds must work for every competing finite family. The proof recovers
auxiliary gcd data, analyzes branches over a test family and bounds the number
of parameters needed for a polynomial inverse using a cotangent space.

| Part of the argument | Lean entry points |
| --- | --- |
| Attainment and minimum bounds | [MinimumAttainment](FourCubes/MinimumAttainment.lean) |
| Recovering the table and bounding inverse dimension | [MinimumGcdTable](FourCubes/MinimumGcdTable.lean), [MinimumCotangent](FourCubes/MinimumCotangent.lean), [MinimumBranchComponents](FourCubes/MinimumBranchComponents.lean) |
| Counting branches and separating the two target sets | [MinimumBranchCounting](FourCubes/MinimumBranchCounting.lean), [MinimumPrimitiveCover](FourCubes/MinimumPrimitiveCover.lean), [MinimumIntegerCover](FourCubes/MinimumIntegerCover.lean) |
| Reduction to integral coefficients on residue classes | [MinimumIntegerValuedCover](FourCubes/MinimumIntegerValuedCover.lean) |
| Passage to the statement and analytic inputs | [MinimumStatementBridge](FourCubes/MinimumStatementBridge.lean), [MinimumHilbertPrime](FourCubes/MinimumHilbertPrime.lean), [Solution](Solution.lean) |

The earlier [Prove2Me theorem](https://prove2.me/theorems/074df13f-45f0-5a55-8eb8-36f021a495ea)
has a separate [acceptance record](https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/tree/e3798b47801326642cb07a4144659451c6d20438/prove2me/acceptance).
This branch contains the substantive Lean 4.35 development. It builds the two
Tau Ceti inputs from pinned sources. The prime-counting limit and Chebotarev
density theorem supply the local `DensityInputs ℚ` instance in the proof.
The final statement has no analytic hypotheses.

## Reproducing the verification

Use a clean checkout of the exact commit with Git, Python 3, Elan and a Linux
environment supporting bubblewrap. Versions are fixed in [lean-toolchain](lean-toolchain)
and [lake-manifest.json](lake-manifest.json). Run from the repository root.

```bash
python3 scripts/check_snapshot.py
lake resolve-deps
lake exe cache get
lake build FourCubes Solution
lake build Challenge
lake env lean PalomarUpstreamCheck.lean
bash scripts/compare.sh
```

The [workflow](.github/workflows/palomar.yml) checks the pinned revisions,
audits the two upstream results and the final theorem, and runs Comparator
with Lean, con-ron and NanoDa. The only permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`. The single `sorry` in the independent
Challenge is the expected statement placeholder. Solution does not import it.

[The source candidate passed these checks](https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/actions/runs/49385441648)
before packaging. See the [branch verification runs](https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/actions/workflows/palomar.yml?query=branch%3Apalomar)
for checks of the packaged commits. Registry review and registration are separate.

## Attribution and review

Wang Mite directed the work. ChatGPT and Codex contributed to argument development,
symbolic checks, writing, Lean implementation and migration. As recorded in the
[paper's provenance statement](https://hexagonmath.org/2612.00896v1#provenance),
the author reviewed the strategy and selected steps. Detailed human checking of
the lower bound remains incomplete.

The original code is licensed under [Apache 2.0](LICENSE). The adapted Hilbert
irreducibility files credit Bastiaan J. Braams. See [NOTICE](NOTICE),
[third-party license](third-party/TauCeti-LICENSE),
[lean-POLY](https://github.com/bjbraams/lean-POLY/tree/ee86ee8a5ef656c99cbf2ad1663ff06b8be8a5cd)
and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/1f9b4414105d86e487a4ac4c3d3397076a44d0d2).
