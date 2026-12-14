# Migration status — after run 49366058791

The run verified the Tau Ceti cache hit, both upstream axiom audits, and successful builds of all previously repaired modules, including MinimumTestFamily and MinimumTestFunctionField.

Only MinimumRationalFunctionField and MinimumCoverGcd failed. Both exposed definitions called IsFractionRing.lift using an inaccessible private injectivity theorem. The subsequent type errors occurred when trying to apply lift_algebraMap to those broken definitions.

This revision makes those two existing proof declarations public under unique file-specific names. It also promotes five private proof declarations referenced by exposed data definitions in MinimumHilbertNormalization, MinimumTableVariety and MinimumRationalTableField, as identified by a source-level audit of the nineteen downstream modules changed in the last batch. No mathematical expressions, hypotheses, challenge statement or proof assumptions are weakened. New changes are pending compilation and independent-kernel verification. The Prove2Me main branch is unchanged.
