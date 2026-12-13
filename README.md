# Minimum parameter counts for the four-cube equation

This standalone Lean 4 project formalizes the sharp bounds for finite polynomial covers. The minimum is 10 free integer parameters for all primitive solutions and 11 for all integer solutions. Each polynomial map may have rational coefficients and must give an integer solution at every integer input. A target may be reached up to coordinate permutation. [Preprint v1.1, Section 1](https://mandolin.github.io/mandolin-maths-base/four-cubes/four-cubes-minimum-v1.1-en.pdf#page=1)

The Prove2Me checkout pins Lean v4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. It was exported from HIA-Diophantine commit 6705adb, which passed the full 3885-job build. The final local audit uses the accepted prime-count proof and the exact type of the accepted Chebotarev density theorem. [Lean statement](FourCubes/MinimumStatement.lean) · [Local audit](Prove2MeUpstreamAudit.lean)

From the project root, with Python 3 and Elan installed:

~~~powershell
python fetch_formalpedia.py
lake exe cache get
lake build
~~~

The proof of Hilbert prime avoidance adapts the upstream lean-POLY and Tau Ceti sources. The vendored Lean files retain the original credits and their applicable license is included alongside them. [lean-POLY source](https://github.com/bjbraams/lean-POLY/tree/ee86ee8a5ef656c99cbf2ad1663ff06b8be8a5cd) · [Upstream license text](third-party/TauCeti-LICENSE)

[Prove2Me handoff](prove2me/HANDOFF.md) · [Original standalone coverage library](https://github.com/mandolin/mandolin-maths-four-cubes-lean)
