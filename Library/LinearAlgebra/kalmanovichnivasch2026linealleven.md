---
bibkey: kalmanovichnivasch2026linealleven
authors: Daniel Kalmanovich; Gabriel Nivasch
year: 2026
title: "Line-all-even sets in all dimensions"
doi: null
url: https://arxiv.org/html/2612.11566v1
claim: "Problem 5.1 asks for the minimum cardinality of a non-planar line-all-even set in real three-space. Section 5 gives bounds of ten and forty."
strata_touched:
  - D5/S3/Geometry/LineAllEvenTenPoint/CoordinateExclusion
license: citation-only
triage: anchor
---

## Verified locator

Source: https://arxiv.org/html/2612.11566v1

Section 1 defines line-all-even sets and gives the parity observation. Section 5 states the lower and upper bounds and poses Problem 5.1.

## Published question

> What is the smallest cardinality of a non-planar line-all-even set in ℝ³?

Section 5, Problem 5.1 asks this question. The preceding paragraph states that every spanning line-all-even set has at least ten points and reports a construction with forty points. Section 1 observes that a generic direction identifies no pair of points, so every finite line-all-even set has even cardinality. [Problem 5.1](https://arxiv.org/html/2612.11566v1#S5.Thmtheorem1) · [Parity observation](https://arxiv.org/html/2612.11566v1#S1.p2)

## Ten-point endpoint

The Tier 2 endpoint asks whether a finite set of exactly ten distinct points affinely spans real three-space and has an even number of occupied parallel lines in every direction. For a nonzero direction vector, the quotient by its real span identifies precisely points on the same parallel line. The Lean statement uses a finite set in `Fin 3 → ℝ` and takes the affine-span hypothesis and cardinality literally. [Issue #42059](https://github.com/the-omega-institute/trureturing/issues/42059)

The ten-point exclusion and the paper's parity observation give the lower bound twelve. The construction reported in Section 5 supplies the upper bound forty. The exact minimum in Problem 5.1 remains open between these bounds.
