# Sharp parameter counts for the four-cube equation

Lean 4 formalization accompanying Wang Mite, *The Minimum Number of Free Integer Parameters for the Four-Cube Equation*, preprint v1.1.

[Paper (Theorem, p. 1)](https://mandolin.github.io/mandolin-maths-base/four-cubes/four-cubes-minimum-v1.1-en.pdf#page=1) · [Related eleven-parameter coverage library](https://github.com/mandolin/mandolin-maths-four-cubes-lean) · [Final Prove2Me theorem](https://prove2.me/theorems/074df13f-45f0-5a55-8eb8-36f021a495ea) · [Accepted proof](https://prove2.me/submissions/6374dc20-0f27-41e8-9053-6c0ed8d0d01e)

## Main theorem

For the integer equation

```math
x^3+y^3+z^3+w^3=0,
```

consider finite families of rational-coefficient polynomial maps, each of which maps every unrestricted integer input to an integral solution. Coverage of the specified target set is required up to permutation of the four coordinates. The arity of a cover is the largest number of inputs of any map in the family.

| Target set | Least arity |
| --- | ---: |
| Primitive solutions (coordinate gcd one) | **10** |
| All integer solutions | **11** |

Both bounds are attained. A primitive cover is allowed to produce nonprimitive solutions. The statement concerns the maximum arity of a finite family, not a minimum number of maps, nor a single polynomial map covering every ordered solution.

## Formal verification

- **Prove2Me:** the unconditional theorem `FourCubesMinimum.sharp_parameters` was accepted on 2026-12-13 at 23:19 UTC. The platform records its status as `Proved`.
- **Verification graph:** 45 definition bundles and 194 proved theorems, including the unconditional target. Two previously proved upstream theorems provide the prime-counting limit and Chebotarev density inputs.
- **Independent reconciliation:** on 2026-12-14, all 239 records and both upstream theorem statuses were checked again against the exact submitted sources. All passed.
- **Local verification:** the pinned source build completed 3,885 jobs; the 238 supporting nodes passed isolated declaration replay and axiom checks.
- **Mission:** the formal proof is complete; the public Mission catalog review is a separate editorial step. Formal verification is not a claim of mathematical journal peer review.

[Acceptance record](prove2me/acceptance/README.md) · [Final receipt](prove2me/acceptance/FINAL_PROVED.json) · [Reconciliation record](prove2me/acceptance/RECONCILED.json) · [Exact accepted closing proof](prove2me/acceptance/solution.lean)

## Reproduce the local verification

Requires Python 3, Elan, Lean `v4.33.1`, and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root:

~~~sh
python3 fetch_formalpedia.py
lake exe cache get
lake build
~~~

The source theorem in [MinimumHilbertPrime.lean](FourCubes/MinimumHilbertPrime.lean) uses the explicit `DensityInputs ℚ` interface. The local audit in [Prove2MeUpstreamAudit.lean](Prove2MeUpstreamAudit.lean) proves the implication from the exact analytic input types; it does not claim that the complete Chebotarev proof is vendored locally. The accepted platform closing proof supplies the two already proved upstream results. The platform's statement mirrors are not themselves proofs.

[Source statement](FourCubes/MinimumStatement.lean) · [Density adapter](ChebotarevBridge.lean)

## Repository layout

- `FourCubes/`: polynomial parametrization, arithmetic, geometry and sharp lower bounds.
- `POLY/` and `TauCeti/`: adapted Hilbert irreducibility and auxiliary polynomial results.
- `prove2me/acceptance/`: formal acceptance evidence.
- `prove2me/`: reproducibility and historical declaration-level import tooling. The historic authenticated staging workflows are archived outside the active CI directory; they are not needed for the normal local build.

## Attribution and license

The original project code is released under the [Apache License 2.0](LICENSE). The proof of Hilbert prime avoidance adapts lean-POLY and Tau Ceti sources. Their original credits and applicable license are retained in the vendored files and [third-party license](third-party/TauCeti-LICENSE). See [lean-POLY source, pinned revision](https://github.com/bjbraams/lean-POLY/tree/ee86ee8a5ef656c99cbf2ad1663ff06b8be8a5cd) and [NOTICE](NOTICE).

Please cite the accompanying preprint and the formalization repository. The software license does not establish independent peer review or a separate license for the paper.
