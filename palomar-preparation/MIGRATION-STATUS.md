# Migration status — 2026-12-14

Run 49357487756 confirmed successful compilation of both pinned upstream theorems with exactly the three standard axioms, and of FiniteFieldElimination, PolynomialShear, IntegerSieveProduct, ChebotarevBridge and HilbertIntegral after their compatibility repairs.

The only reported failed module was FourCubes.Forward. The first error was a private SixFactors structure used by public formula helpers. The follow-on errors involved unresolved projections and elaboration. This revision exposes that structure, matching the already registered main-paper port, and specifies integer zeros at its six degenerate-factor equalities. No defining expression, theorem statement or proof assumption is changed. Remaining compatibility errors must be assessed from the next full compile.

A cache keyed to the immutable Lean/Tau Ceti/Mathlib versions is used only for repeat diagnostic builds; the upstream axiom audit runs every time. The final registry submission must use the actual source and pass the official independent-kernel verification. The original main branch stays untouched.
