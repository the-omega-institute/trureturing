---
slug: polishchuk-ryan-2026-characteristic-two
bibkey: polishchukryan2026almostinvariant
doi: 10.48550/arXiv.2612.00906
url: https://arxiv.org/abs/2612.00906v1
triage: theorem
motivation_gids:
  - D5/S3/LinearAlgebra/PolishchukRyanCharTwo
---

# The quadratic one-sided bound in characteristic two

## Problem

Summary item (3) on printed page 3 of Polishchuk–Ryan identifies “the case char k = 2” as open for the quadratic one-sided lower bound. For finite-dimensional subspaces write d(U,Z) = dim U − dim(U ∩ Z). Theorem 6.1 on printed page 14 gives a finite orbit at directed radius q and forces the reverse distance q² for division rings of characteristic different from two. [Open case](https://arxiv.org/pdf/2612.00906v1#page=3) · [Theorem 6.1](https://arxiv.org/pdf/2612.00906v1#page=14) · [Issue #38462](https://github.com/the-omega-institute/trureturing/issues/38462)

## Motivation

A quadratic lower bound along unbounded radii rules out any uniform affine-linear upper bound for the second distance, even for finite groups acting by permuting coordinates.

## Gap

In characteristic two coordinate sign changes act trivially. Zarhin's Lemma 3.16, citing Mortimer, gives absolute simplicity of the projective permutation heart over F₂. The distance result uses restriction ranks and a coordinate argument over every division ring of characteristic two. [Zarhin, Lemma 3.16](https://arxiv.org/pdf/math/0201185v1#page=8) · [Mortimer](https://doi.org/10.1112/plms/s3-41.1.1)

## Route

Use the projective plane over F_q and let each line determine the subspace of functions vanishing on that line. Line size q+1 and intersection size one give the directed distance q for distinct orbit members. Each such subspace has dimension q². Double transitivity, translation differences and a sum over the even-sized Singer group of the affine chart show that an invariant subspace with a nonconstant vector contains every coordinate difference. Such differences project surjectively onto the coordinates of any line, forcing the directed distance from that invariant subspace to the line-vanishing subspace to be q+1. Therefore a permitted invariant subspace consists of constant vectors and intersects each line-vanishing subspace trivially.

## Falsifier

The constructed orbit would fail the claimed lower bound if an invariant subspace had directed distances at most q into the orbit and reverse distance less than q² from any member. The zero subspace has distance zero into every member and attains the reverse distance q².

## Evidence

The Lean endpoint gives at least two distinct members of one finite coordinate-permutation orbit, exact directed distances in both orders, and the zero-subspace witness for every odd prime power q. A uniform bound f would satisfy f(q) ≥ q² at all these radii. The subfamily q = 3ⁿ rules out every f(r) = ar+b with natural coefficients.

## Triage

Theorem. The result settles the quadratic asymptotic lower bound in characteristic two. The exact construction is proved for the odd prime powers.

## ASSUMED-UNVERIFIED

Prior-art coverage beyond the cited literature and the even prime-power construction remain unverified.
