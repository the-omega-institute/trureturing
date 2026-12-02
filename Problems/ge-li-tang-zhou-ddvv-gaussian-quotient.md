---
slug: ge-li-tang-zhou-ddvv-gaussian-quotient
bibkey: gelitangzhou2024ddvv
doi: 10.11845/sxjz.2024001a
url: https://arxiv.org/abs/2402.01085v1
triage: theorem
motivation_gids:
  - D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.fourth_orthonormal
  - D5/S3/Geometry/DDVV/HermitianCommutatorCount.tensor_energy
---

# The Gaussian DDVV quotient in Ge–Li–Tang–Zhou Question 4.1

## Problem

In §4.1, Jianquan Ge, Fagui Li, Zizhou Tang and Yi Zhou ask “What can
we expect for the quotient” of the ordered sum of squared commutator
norms by the square of the sum of squared matrix norms. Question 4.1
then asks for the expected commutators in ensembles such as GOE, GUE
and GSE. This dossier settles the scalar quotient expectation under the
independent equal-scale Gaussian interpretation. [Versioned source](https://arxiv.org/pdf/2402.01085v1)

## Motivation

The deterministic DDVV quotient measures the commutator energy of a
matrix family after normalization by its total Frobenius energy. Its
Gaussian expectation gives an exact ensemble average for this statistic.

## Gap

The source specifies the statistic and names the ensembles. The
expectation requires a joint sampling law and a norm convention. For
positive matrix order n and sample count m, take m independent centered
Frobenius-isotropic Gaussians on the real space of self-adjoint matrices
over ℝ, ℂ or ℍ. The common standard deviation per real orthonormal
coordinate is σ > 0. The quotient is zero at the all-zero sample.
The represented GSE is the image of the same quaternionic samples under
the standard complex representation, with the ordinary complex Frobenius norm.

## Route

Write β = 1, 2 or 4 for the real scalar dimension and
d = n + β binom(n, 2) for the real dimension of one self-adjoint
space. The shared scale cancels by homogeneity. The three fourth-moment
pairings of the normalized Gaussian in md real coordinates have common
coefficient 1/[md(md+2)]. For distinct samples, only the pairing within
each sample survives in the expected squared commutator norm. Equal
sample indices give zero by alternation. Summing the ordered commutator
energies of the Hermitian basis gives βn(d−1). The m(m−1) ordered
sample pairs then give the expectation βn(m−1)(d−1)/[d(md+2)].

The complex representation preserves multiplication and doubles squared
Frobenius norms. Consequently the represented quotient is half the raw
quaternionic quotient, with d = n + 4 binom(n, 2) in both formulas.

## Falsifier

A positive n, m and σ for which the Gaussian integral in the stated model
differs from the corresponding formula would falsify that formula.
For the norm conversion, any finite quaternionic matrix family whose
represented quotient differs from half the raw quotient would falsify
the pointwise identity.

## Evidence

- GOE, GUE and raw quaternionic GSE
  `D5/S3/Geometry/DDVV/GaussianDDVV.goe_expectation`,
  `D5/S3/Geometry/DDVV/GaussianDDVV.gue_expectation` and
  `D5/S3/Geometry/DDVV/GaussianDDVV.gse_expectation`.
- GSE in the ordinary complex Frobenius norm
  `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.gse_complex_expectation`.
- The four expectation bindings have validated source-equivalence
  registrations with unknown continuation. The 18 supporting theorem
  audits remain open. [Preregistration and audit details](https://github.com/the-omega-institute/trureturing/issues/36508)

## Triage

### What the settlement shows

- **Proved.** The three raw expectation theorems give the same formula
  with the appropriate scalar dimension β. The decisive inputs are the
  normalized Gaussian pairing and the ordered Hermitian basis count.
  The expectation is independent of the common positive scale. It
  vanishes at n = 1 or m = 1. The three exact GIDs are listed in Evidence.
- **Proved.** The half factor holds pointwise for every finite
  quaternionic matrix family by
  `D5/S3/Geometry/DDVV/GaussianDDVVComplexRepresentation.quotient_half`.
  Its Gaussian application uses the represented quaternionic law.
- **Open here.** The separate matrix-valued expectation in Question 4.1
  and the scalar expectation under other joint sampling laws are outside
  the settlement. The cited theorems evaluate an expectation. The
  survey’s deterministic matrix inequalities are separate statements.

## ASSUMED-UNVERIFIED

Publication priority beyond the checked literature is unverified.
