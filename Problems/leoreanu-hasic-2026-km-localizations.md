---
slug: leoreanu-hasic-2026-km-localizations
bibkey: leoreanu2026kernelmultiplication
doi: 10.48550/arXiv.2612.19297
url: https://arxiv.org/abs/2612.19297v1
triage: theorem
motivation_gids:
  - D5/S3/Algebra/KernelMultiplicationLocalization.km_localization_counterexample
  - D5/S3/Algebra/KernelMultiplicationRank.all_localizations_km_iff_fraction_rank
---

# Localization of kernel multiplication modules without finite presentation

## Problem

Section 11, Problem 1, p. 14 asks:

> Under what conditions does the KM property pass to localizations without finite presentation? Theorem 6.1 does not settle this case.

[Versioned source](https://arxiv.org/pdf/2612.19297v1#page=14). See the [source note](../Library/Algebra/leoreanu2026kernelmultiplication.md) and [preregistration #45794](https://github.com/the-omega-institute/trureturing/issues/45794). Definition 2.1 uses the ideal-multiple property for every endomorphism kernel over a commutative unital ring.

## Motivation

Theorem 6.1 gives ascent for finitely presented KM modules. An explicit counterexample without finite presentation isolates the role of this hypothesis. Proposition 4.6 (pp. 4–5) proves KM and Rickart sufficiency for nonzero torsion-free rank-one modules over integral domains, and Corollary 5.6 (p. 6) gives the field criterion. Together with preservation under localization and the zero-module case they yield an exact condition for KM at every localization avoiding zero in this subclass.

## Gap

Without finite presentation, endomorphisms of the localized module need not arise from scalar fractions of original endomorphisms. A module can have rigid endomorphisms even though localization introduces projections with proper nonzero kernels.

## Route

Write D(a) for the rationals whose reduced denominators divide powers of positive a. Take the integer submodule M of the rational plane with x in D(10), y in D(15), and x−y in D(6). The arbitrary two-power divisions of (1,0), three-power divisions of (0,1), and five-power divisions of (1,1) force the images under any endomorphism to be scalar multiples with one common scalar. Coprimality and arbitrarily large prime powers in a reduced numerator force the forbidden coordinates to vanish. Clearing denominators extends the scalar action to every vector. The unit and zero ideals witness KM.

A single generating lattice cannot bound the denominators of these arbitrary divisions. After localization at powers of thirty every pair in D(30) squared clears into the integer lattice in M. The coordinate map is a Mathlib IsLocalizedModule witness, and D(30) itself is the scalar-ring localization. Projection onto the first coordinate has a proper nonzero kernel which is not an ideal multiple.

For the general criterion, localization away from zero preserves torsion-freeness and cardinal rank. Proposition 4.6 proves the nonzero rank-one sufficiency by extension to the fraction field. Rank zero gives the zero module, which is KM. The implemented proof uses a direct independent-pair argument: a vector with nonzero image and a nonzero kernel vector would be linearly independent, so a nonzero endomorphism of a torsion-free rank-at-most-one module has zero kernel. The converse uses the field direction of Corollary 5.6 at the full fraction-field localization, with a basis projection contradicting KM at dimension greater than one.

## Falsifier

A non-scalar endomorphism of the specified integer submodule, an element of the localized rational plane which cannot clear by a power of thirty, or an ideal multiple realizing the projection kernel would contradict the construction. A torsion-free domain module with all localizations KM and fraction-field rank greater than one, or a rank-at-most-one example with a non-KM localization avoiding zero, would contradict the criterion.

## Evidence

The concrete statement is `D5/S3/Algebra/KernelMultiplicationLocalization.km_localization_counterexample`. The general equivalence is `D5/S3/Algebra/KernelMultiplicationRank.all_localizations_km_iff_fraction_rank`. Both use the actual ideal action on the top submodule, and the localized ring and module predicates identify the intended localization.

## Triage

The concrete obstruction rules out unconditional localization ascent even for a torsion-free integer module. The compiled general equivalence formulates the characterization at every localization avoiding zero for torsion-free modules over domains, derived from the rank-one and field ingredients of the source with the preservation and rank-zero cases. The broader Problem 1 for arbitrary rings and modules remains open in this analysis.

## ASSUMED-UNVERIFIED

Exhaustive literature priority is unverified. The source and existing theorem scope are recorded in the source note.
