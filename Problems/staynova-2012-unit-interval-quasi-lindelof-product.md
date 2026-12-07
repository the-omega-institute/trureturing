---
slug: staynova-2012-unit-interval-quasi-lindelof-product
bibkey: staynova2012quasilindelof
doi: 10.48550/arXiv.1212.2869
url: https://arxiv.org/abs/1212.2869v1
triage: theorem
motivation_gids:
  - D5/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct.staynova_unitInterval_prod
---

# Staynova's quasi-Lindelöf interval product

## Problem

“Is the product of the unit interval [0,1] with a quasi-Lindelöf space,
quasi-Lindelöf?” This is the second unnumbered Open Question after
Proposition 1.12. Note 0.1 supplies the Hausdorff convention and
Definition 1.2 supplies quasi-Lindelöfness.
[Versioned source](https://arxiv.org/pdf/1212.2869v1) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/37160)

| Source clause | Lean interpretation |
| --- | --- |
| Hausdorff quasi-Lindelöf space | Arbitrary `X : Type u` with `TopologicalSpace X`, `T2Space X` and `IsQuasiLindelof X`. |
| Unit interval as first factor | `unitInterval × X`, with the real `Icc 0 1` subtype and the product topology. |
| Any closed set and any open cover | `∀ F : Set X, IsClosed F → ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → F ⊆ ⋃₀ 𝒰 → …`. |
| Countable selection and ambient closure | `∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ F ⊆ closure (⋃₀ 𝒱)`. The same predicate is used for the product. |

## Motivation

The source asks separately about an arbitrary compact factor. Song's
2013 Example 2.2 gives a counterexample to that broader statement.
The interval admits a countable compact network refining every open
neighborhood at every point.
[Versioned source](https://arxiv.org/pdf/1212.2869v1) · [Song 2013](https://doi.org/10.1017/S0004972713000385)

## Gap

For a closed subset of the product and an arbitrary ambient-open
cover, the countable choice must recover closure in the product
topology. A projected closed set supplies a horizontal closure
condition, and localization inside a compact slice supplies the
vertical condition.

## Route

Use the closures of a countable base of the unit interval as compact
network members, with regular shrinking to refine open neighborhoods.
For each compact slice, apply quasi-Lindelöfness to its closed first
projection and the cover by horizontal sections. Select one
representative original cover member and height per chosen section.
The union of these selections is countable. Each product neighborhood
of a point in the closed set meets the selected union using a slice
contained in its vertical neighborhood. Exchange product coordinates
by a homeomorphism.

## Falsifier

A Hausdorff quasi-Lindelöf space with an ambient-open cover of a
closed subset of its interval product would give a negative answer
if, for every countable subfamily of the cover, some point of the
closed set lies outside the ambient closure of the subfamily’s union.

## Evidence

`staynova_unitInterval_prod` proves the affirmative statement.
[Lean source](../D5/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct.lean)

## Triage

### What the proof establishes

The compact-network argument yields quasi-Lindelöfness of the product
when the second factor has a countable family of compact subsets
refining open neighborhoods pointwise. Applying it to the interval
and interchanging factors yields the stated result.

## ASSUMED-UNVERIFIED

Publication priority for the exact interval statement remains open.
Full-text coverage is incomplete for Song's 2017 follow-up,
Xuan–Song (2021, *Houston Journal of Mathematics* 47(3), 711–721),
and Alas–Gutiérrez-Domínguez–Junqueira–Wilson (2024, *Houston Journal
of Mathematics* 50(3), 709–723).
[Song 2017](https://doi.org/10.2989/16073606.2017.1334158)
