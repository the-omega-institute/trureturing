---
slug: badica-2026-jaccard-arbitrary-lattices-item-3
bibkey: badica2026jaccardlattices
doi: 10.48550/arXiv.2608.18194
url: https://arxiv.org/abs/2608.18194v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.result
---

# Bădică–Bădică, Section 8 item 3

## Problem

Does the symmetric-difference Jaccard formula of Eqs. (41)–(42) retain the triangle inequality on arbitrary lattices? The [joint dossier](badica-2026-jaccard-arbitrary-lattices.md#section-8-item-3-symmetric-difference) gives the exact source and formal scopes. [Published question](https://arxiv.org/html/2608.18194v1#S8.I1.i3)

## Motivation

Theorem 3 uses sectional complementation and distributivity. The extension tests whether the triangle inequality survives on a nondistributive lattice where the formula still has a well-defined value.

## Gap

The published question leaves the treatment of nonunique complements implicit. The preregistered extension allows any valid assignment that makes ordered differences independent of the ambient upper bound. [Issue #43787](https://github.com/the-omega-institute/trureturing/issues/43787)

## Route

Use the six-element sectionally complemented lattice with four atoms. Each of the 81 admissible assignments yields a strict reverse triangle, whose three real quotients have the same positive denominator.

## Falsifier

One lattice and valuation meeting the premises and admitting a valid assignment suffice if every valid assignment fails some triangle.

## Evidence

`BadicaSymmetricDifferenceRefutation.result` proves the negation of the existential-choice claim. The [blueprint](../Blueprint/D5/S3/Combinatorics/Lattices/BadicaSymmetricDifferenceRefutation.md) records the scope and finite certificate.

## Triage

The target is the triangle inequality for Eq. (42), including its zero value at the pair of bottom elements.

## ASSUMED-UNVERIFIED

The literature screen in #43787 is bounded.
