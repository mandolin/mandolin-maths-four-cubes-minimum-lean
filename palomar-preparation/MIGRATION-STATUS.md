# Migration status — after run 49372245135

The last run passed the upstream closed-proof audit and all earlier project targets. MinimumRationalTableField is still the only failed target, but its diagnostics fell from seven to two. The local localization-algebra preference and generic scalar tower construction successfully removed the scalar-tower failures.

The two remaining errors occur at the projections of existing algebra equivalences to ring equivalences in the nine-variable rational-table construction. Mathlib's AlgEquiv has two algebra instance arguments; the previous field-notation projections attempted to synthesize a competing rational algebra on the intermediate field. This revision supplies the projection's implicit arguments explicitly as metavariables so that the existing equivalence supplies the instances by unification. It preserves the composed ring equivalence and the generic proof that it commutes with rational coefficients. No mathematical definition, hypothesis, challenge or trusted axiom is changed.

The repair is pending a fresh build. The Prove2Me main branch is unchanged.
