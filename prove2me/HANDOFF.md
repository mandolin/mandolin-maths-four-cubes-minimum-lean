# Prove2Me private verification handoff

Verify **FourCubesMinimum.sharp_parameters** in Mathlib environment **0df444a360eaa60ab8c11dca51a86af692955474** and Lean **v4.33.1**. Its type is FourCubesStatement.SharpParameters. Both minima include an attained upper bound and a matching lower bound. The Lean definitions specify the class of maps and allow output permutations. [Final target payload](target.json) · [Source statement](../FourCubes/MinimumStatement.lean) · [Source proof](../FourCubes/MinimumHilbertPrime.lean)

## Proven platform dependencies

- TauCeti.tendsto_primeCount_univ_atTop uses platform module **Theorems.Thm_TauCeti_tendsto_primeCount_univ_atTop**. [Theorem](https://prove2.me/theorems/04e0d88a-b139-4bb2-8964-cf98e0be9822) · [Accepted proof](https://prove2.me/submissions/7ac0b0bb-22a9-42cf-9a04-a53495b88454)
- NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet uses platform module **Theorems.Thm_NumberField_Chebotarev_hasNaturalDensity_frobeniusPrimeSet**. [Theorem](https://prove2.me/theorems/5498c618-d588-450e-92d3-c92a702e123e) · [Accepted proof](https://prove2.me/submissions/b9d21077-4c9c-408c-ab7c-9ef976c8948c)

The density adapter turns these statements into NumberField.Chebotarev.DensityInputs ℚ. The source proof uses that interface and establishes the sharp bounds. The final platform solution discharges the interface by importing both proved nodes. [Density adapter](../ChebotarevBridge.lean) · [Final solution template](../Prove2MeSolution.lean.in)

## Reproduce the local extraction

After the source build in the project README, run these commands from the project root:

~~~powershell
python prove2me/prepare.py graph
python prove2me/prepare.py sketch
python prove2me/prepare.py statement
python prove2me/prepare.py smoke
~~~

The graph and per-module sketch facts come from the official Lean extractors at revision dfbaf3535e0970a4fef6a3cc3512b9d8dc13919a. A copy of the stage-one graph may be placed at .lake/prove2me/decl_graph.jsonl and processed with the plan subcommand. The sketch subcommand accepts explicit Lean module names to resume a smaller batch. Generated data live under .lake/prove2me. [Official full-project import workflow](https://prove2.me/references/upload_full_project.md)

The statement command builds the exact target and its independent definition module in the platform layout. The smoke command uses the two Formalpedia statement mirrors under their server module names and checks the final solution template against the locally built proof. The mirrors contain the platform's intentional statement stubs, so sorryAx in this smoke check is expected. The separate local proof audit reports only propext, Classical.choice and Quot.sound. The platform verifier resolves the proved upstream nodes during official verification.

## Continue the platform run

1. Use GET /api/v1/environments and confirm the pinned environment. Use the two theorem IDs above and confirm both are Proved in that environment.
2. Finish declaration-level planning and generation using the compiler facts. Emit definition bundles, theorem statements and solutions in dependency order. Keep source namespaces and command scopes. Mirror published dependencies under their platform import names. Make each solution expose a top-level theorem solution.
3. Build the generated upload text and compare every proposed theorem type against the source. The template's import of FourCubes.MinimumHilbertPrime is a local stand-in for the generated supporting declarations. Rewrite that import before sending the final solution to Prove2Me.
4. Use private submissions for this verification. Publish the definition and theorem nodes in dependency order, attach proofs leaves-first, and record the job and submission IDs before polling. Verify the final target by theorem ID once the generated dependencies are Proved. Save its verdict and link. [Private verification and API](https://raw.githubusercontent.com/prove2me/prove2me_workspace/dfbaf3535e0970a4fef6a3cc3512b9d8dc13919a/references/contribute.md#private-submissions)

The source repository and this handoff contain no credentials. At handoff the platform compilation verdict is pending. Use an authenticated Prove2Me session for the official run.
