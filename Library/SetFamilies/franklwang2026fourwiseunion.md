---
bibkey: franklwang2026fourwiseunion
authors: Peter Frankl and Jian Wang
year: 2026
title: The Minimum Degree of Four-wise Union Families
doi: null
url: https://arxiv.org/pdf/2612.09658v1
claim: A strict minimum-degree bound when a four-wise union downset has triple deficit two and pair deficit at least four.
strata_touched:
  - D5/S3/Combinatorics/SetFamilies/FourWiseDeficit
  - D5/S3/Combinatorics/SetFamilies/FourWiseHole
  - D5/S3/Combinatorics/SetFamilies/ThreeWiseDegree
  - D5/S3/Combinatorics/SetFamilies/FourWiseLargeTripleDeficit
  - D5/S3/Combinatorics/SetFamilies/FourWiseMinimumDegree
license: arXiv perpetual non-exclusive license
triage: anchor
---

# The minimum degree of four-wise union families

## Verified locator

Peter Frankl and Jian Wang establish the strict bound in Proposition 2.5,
Section 2, page 3 of arXiv:2612.09658v1. The PDF SHA-256 is
8ea0b08f718add929d01346db26b05f2f97e18e9dbec32cada4c351dac46649c.
Observation 2.6 supplies the complement count and the boundary case used
in the proof. The formal statement retains the covering and downward
closure assumptions and expresses each union deficit by a cardinality
inequality. The conclusion scales the strict degree inequality by 32.
[Fixed edition](https://arxiv.org/pdf/2612.09658v1#page=3)

Proposition 2.3 in the same section gives the degree bound and the
Brace–Daykin equality case when a four-wise union downset has a three-point
hole. Its proof uses the cross two-union bound on the three hole links.
[Proposition 2.3](https://arxiv.org/pdf/2612.09658v1#page=2)


Section 4 derives the minimum-degree bound with coefficient 63/736 for
covering three-wise union families. The proof uses the size estimate in
Theorem 1.3(i), the four-point hole case and the cubic Walsh moment.
The formal statement also covers a nonempty ground set with an omitted
point, which has degree zero.
[Section 4](https://arxiv.org/html/2612.09658v1#S4)

The proof of Theorem 1.5 in Section 3 uses the assumption that each union
of three members omits at least three points. In that case Lemma 3.1 and
Theorem 1.3(ii) give the square-root estimate and the strict coefficient
0.932. The formal theorem records both bounds for one point.
[Theorem 1.5 and Lemma 3.1](https://arxiv.org/html/2612.09658v1#S3)

The size estimate in Theorem 1.3(ii) comes from Theorem 4(ii) in Peter
Frankl's Some exact results for multiply intersecting families. On taking
complements, the condition of empty total intersection becomes covering.
The simultaneous size estimate used in the Lean proof comes from
Theorem 4(i).
[Frankl, Theorem 4](https://www.renyi.hu/~pfrankl/2017-1.pdf#page=3)

Theorem 1.5 states the sharp minimum-degree bound for four-wise union
families. Its proof combines Section 2 with the strict triple-deficit
case in Section 3. The classification in Lean uses Proposition 2.3
for the downward closure. The full links through the five fixed points
characterize equality in the original family.
[Theorem 1.5 and its proof](https://arxiv.org/html/2612.09658v1#S3)
