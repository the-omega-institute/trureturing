---
bibkey: atlas2026atomless
authors: Meta Platforms, Inc. and affiliates
year: 2026
title: Atlas Lean exact-mass selection for genuinely atomless measures
doi: null
url: https://github.com/facebookresearch/atlas-lean/blob/98d835d6f29281bab2cf368ad447fc4ccd0114ee/MathlibExt/MeasureTheory/Measure/Atomless.lean
claim: A finite measure with strict splitting of every positive measurable set attains every intermediate subset mass.
strata_touched:
  - D5/S3/Topology/Measures/AtomlessMassPort
  - D5/S3/Topology/Measures/AtomlessNestedCuts
license: Apache-2.0 with the preserved upstream intended-use notice
triage: anchor
---

The source defines genuine atomlessness by strict splitting of every positive
measurable set. Its `isAtomless_exists_subset_measure_eq` theorem produces a
measurable subset of any prescribed mass bounded by the measurable carrier's
mass, for an arbitrary finite measure on an arbitrary measurable space.
Singleton-nullness alone is not the hypothesis on arbitrary measurable spaces.

The adapted definition and proof live in `AtomlessMassPort`. Copyright and the
complete license and intended-use notice remain in the source and
`docs/reports/lovasz-suppliers/atlas-LICENSE.txt`. The exact source revision uses
Lean v4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The nested-family theorem consumes exact-mass selection in its successive
halving construction. It adds compatibility across all real cut levels,
literal endpoints and the exact symmetric-difference distance.

## Verified locator

https://github.com/facebookresearch/atlas-lean/blob/98d835d6f29281bab2cf368ad447fc4ccd0114ee/MathlibExt/MeasureTheory/Measure/Atomless.lean
