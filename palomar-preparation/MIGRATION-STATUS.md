# Migration status — 2026-12-14, after run 49364466803

Run 49364466803 verified the Tau Ceti cache hit and both upstream axiom audits. The previously failing MinimumGradedSquare and MinimumGcdTable modules built successfully. The next failing module was MinimumTestFamily, with a cascade beginning at private aliases and definitions used by public declarations.

This revision ports the 27 private data declarations in MinimumTestFamily and proactively applies the same visibility transformation to audited downstream files. File-specific prefixes prevent common aliases from colliding. RationalTableField's short aliases are instead defined in a dedicated locally opened namespace so local binders and named arguments are not changed. No new mathematical assumptions, replacement proof stubs or changes to the challenge are introduced. The port remains experimental until a complete build and official verification succeed.

The original main branch and Prove2Me acceptance are unchanged.
