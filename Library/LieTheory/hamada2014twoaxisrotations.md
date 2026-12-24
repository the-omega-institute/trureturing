---
bibkey: hamada2014twoaxisrotations
authors: M. Hamada
year: 2014
title: The minimum number of rotations about two axes for constructing an arbitrarily fixed rotation
doi: 10.1098/rsos.140145
url: https://arxiv.org/pdf/1401.0153v2
claim: Theorem 1 gives the sharp uniform length in SO(3), and Lemma 6 gives the odd and even endpoint minima in Theorem 2 coordinates.
strata_touched:
  - D5/S3/Geometry/Rotations/TwoAxisPaidRotation
  - D5/S3/Geometry/Rotations/AxisWordLatitude
  - D5/S3/Geometry/Rotations/TwoAxisUniformRotation
license: citation-only
triage: anchor
---

<!-- GID: D5/L/LieTheory/hamada2014twoaxisrotations -->
# Rotation factor counts for two axes

The fixed-operator problem uses two axes and minimizes over factor lists. The
prescribed-axis latitude theorem characterizes transfer of a unit input to a unit
target for one ordered list.

In the coordinates of Theorem 2, Lemma 6 equation (48) gives the minimum
odd A-endpoint length in SO(3) as 2⌈β/(2δ)⌉+1, where δ is the acute
axis separation and β is the first-axis displacement. For a labeled word
with m B letters, retain every B letter, combine the A factors in each gap
and insert identities in empty A gaps. This gives an alternating word of
length 2m+1, and conversely such a word has m B letters. The labeled minimum
is therefore ⌈β/(2δ)⌉. The ABA criterion is the case of at most one B
letter, using identity padding.

The local proof specializes the exact prescribed-axis latitude band to
alternating slots and completes the product by merging the first-axis
residual into its rightmost A slot.

Lemma 6 equation (49) gives the even minimum for the leftmost B factor
and rightmost A factor in ordinary operator order. Thus the chronological
starting axis is A and the terminal axis is B in that case. Reversing the
choice of the two axes covers the other endpoint order. Padding by two
identity factors preserves both endpoints. The local endpoint criterion
uses the angle from the terminal axis to the image of the starting axis.
In Hamada's notation this is β for the odd A-endpoint word and
f(α, β, δ) for the even word from A to B. The two-slot case has the
single permitted endpoint angle d.

Theorem 1 gives Lowenthal's uniform cost ⌈π/d⌉ + 1, where
d = arccos |⟨a,b⟩|. Appendix F uses equation (70) for the upper bound
and the following parity cases for equality. The local proof uses the
latitude band for the upper bound and proper line reflections for the
lower bound. For odd ceilings the chosen line is perpendicular to the
axes. For even ceilings the line of a − b interchanges the negatives
of the acute axis representatives.

## Verified locator

- https://doi.org/10.1098/rsos.140145
- https://arxiv.org/pdf/1401.0153v2, Theorem 2 and Lemma 6, equation (48) (PDF page 10).
- https://arxiv.org/pdf/1401.0153v2, Theorem 1 and Appendix F, equation (70) and the equality witnesses immediately below it (PDF page 16).
- F. Lowenthal, *Uniform finite generation of the rotation group*, Rocky Mountain J. Math. 1 (1971), 575–586, §I and §III, theorem (8). For d = π/2 the uniform length is 3. For π/(k+1) ≤ d < π/k it is k+2, matching the ceiling formula also at the included lower endpoint. https://doi.org/10.1216/RMJ-1971-1-4-575
