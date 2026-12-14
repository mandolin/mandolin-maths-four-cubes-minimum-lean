# Migration status — after run 49384366915

The table inclusion now compiles in MinimumBranchComponents. MinimumBranchDenominator, MinimumDensity, MinimumBranchCounting, MinimumPrimitiveCover, MinimumIntegerCover and MinimumCoverVariants passed, as did the upstream closed-proof audit.

The only failed target was MinimumIntegerValuedCover. After rewriting with MvPolynomial.coeff_zero, the coefficient function applied to m left the goal 0 m = 0. The port now finishes this reduction explicitly. The statement definitions agree with the accepted baseline. Full Lean verification and the independent Comparator checks are pending this run.
