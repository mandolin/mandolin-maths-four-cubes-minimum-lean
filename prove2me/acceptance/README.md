# Final acceptance record — 2026-12-13 UTC

**Status: formally accepted by Prove2Me.** The original acceptance was private; the public Mission catalog review is a separate editorial step.

The unconditional target `FourCubesMinimum.sharp_parameters` has status `Proved`, and its exact submitted solution has verdict `ACCEPTED` (23:19:22 UTC; verified read-back at 23:19:23 UTC; final receipt at 23:19:25 UTC).

The result concerns finite families of rational-coefficient polynomial maps taking every integer input to an integral four-cube solution, with coverage up to coordinate permutation. The least maximum arity is 10 for primitive targets and 11 for all targets. A primitive cover need not have exclusively primitive outputs. This is not a claim of a single ordered parametrization with ten inputs, or of a minimum number of maps.

- Source baseline: `25a146921be2073eea105332d30aa22cc43df7ac`.
- Lean 4.33.1; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- Complete source build: 3,885 jobs.
- Independent local replay: 45 definition bundles and 193 supporting theorems.
- Renamed platform-payload replay: 238 supporting nodes passed; final interface smoke used a Chebotarev statement mirror and was not a closed local proof.
- Formal server verification: 45 private definition bundles, 194 proved private theorems including the final unconditional target, and two reused upstream proved nodes.
- Conditional `FourCubesStatement.sharp_parameters` is applied with the analytic `DensityInputs ℚ` instance constructed from both upstream theorems.
- Final run: https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/actions/runs/49174986149
- Final queue commit: `841aa6bd803046d932316e7be8f903d10b617edd`.
- Final artifact: ID 16703166138; SHA-256 `2332e31d1e941211ecdd1ccb2b1cae7579b857d785f22ff2981db68989d20d07` (temporary Actions artifact; preserve offline).
- Full independent replay: artifact 16691119992, SHA-256 `cb270df5baded61c2c42eeef4b6bf101ab53a88e225bee15a4069687b6a78e16`.
- Renamed payload replay: artifact 16698630961, SHA-256 `845773ba40a1d7b4ecd7a7e9e77f4a6e2bb2c3fdc948c28c9c722afcc7539cfb`.

`FINAL_PROVED.json` is the recorded private platform receipt. `solution.lean` contains the exact accepted closure source copied from the final artifact. This directory is an archival record, not a new standalone Lake module.

The subsequent read-only reconciliation passed on 2026-12-14 at 05:06 UTC: [reconciliation record](RECONCILED.json) and [successful run](https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/actions/runs/49216436805). The JSON receipts preserve the original private verification context, not the current live visibility. The public Mission catalog review and any other validation service are separate from this proof acceptance.
