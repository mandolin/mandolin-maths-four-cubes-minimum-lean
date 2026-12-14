# Migration status — after run 49381083237

Lean 4.35 accepted the pinned upstream proof audit and the table variety. The only failed target was MinimumBranchComponents. Generated line 273 corresponds to baseline line 267 inside hpol, where minimumRationalTableField.val and aeval use incompatible rational algebra instances. The earlier attribution to the subsequent inverse bound was incorrect.

The candidate now packages the canonical inclusion using the rational ring-map helper verified in MinimumTableVariety. The statement, independent challenge and accepted source are unchanged. Full build and independent kernel checks are pending.
