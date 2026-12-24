# Dimension of a principal localization of an affine domain

## Abstract

Nonzero principal localizations preserve the dimension of affine domains.

**Theorem 1.1 (Dimension is preserved by localization at a nonzero element).**

Lean statement: `D5/S3/Algebra/CommutativeAlgebra/AffineDomainLocalizationDimension.ringKrullDim_away_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/AffineDomainLocalizationDimension.ringKrullDim_away_eq` (`✓ std3`). ∎

*Citation.* The Stacks Project Authors (2026). *Dimension of nonempty opens and localization of prime spectra*. URL: <https://stacks.math.columbia.edu/tag/0B19>.

*Commentary.*

Let k be any field and A a commutative domain that is a finite-type k-algebra. For every nonzero t in A, the Krull dimension of the actual principal localization A[1/t] equals the Krull dimension of A.

In the geometric formulation, Spec(A) is an irreducible scheme of finite type over k. The zero prime belongs to D(t) because t is nonzero, so D(t) is a nonempty open. The principal open D(t) is affine with coordinate ring A[1/t]. Lemma 33.20.3(3) of the cited source gives equal dimensions for Spec(A) and D(t).

The Lean proof uses Noether normalization to obtain an injective integral algebra homomorphism from a polynomial ring over k in n variables to A. Incomparability makes contraction strict on prime chains. Lying over and going up lift each finite strict prime chain of the polynomial ring to A. Consequently the Krull dimensions agree, and each equals n. Additivity of transcendence degree and the algebraicity of the integral extension also give transcendence degree n for A over k.

The powers of t are nonzero divisors, so the localization is a domain and the map from A is injective. The localization is a finite-type k-algebra and an algebraic extension of A. Additivity of transcendence degree therefore gives the same degree over k for A and A[1/t]. Applying the normalization argument to the localization gives the claimed equality.

## Hypothesis boundaries

These mathematical counterexamples are given without Lean replay.

If t = 0, inverting zero forces 1 = 0. The localization has empty prime spectrum and Krull dimension ⊥, while the domain A has the zero prime and dimension at least zero.

Without the domain hypothesis, take A = k[X] × k and t = (0, 1). This is a finite-type k-algebra and t is nonzero. The spectrum of a product is the disjoint union of the spectra of its factors, so A has dimension one. Inverting the idempotent t makes it equal to 1 and kills the k[X] factor, leaving k of dimension zero.

Without finite type, take the discrete valuation ring A = k[X]_(X) and t = X. The only primes of A are (0) and (X), so A has dimension one. Inverting X gives the fraction field k(X), of dimension zero. Any finite list of elements of A lies in k[X, 1/g] for some common denominator g with g(0) nonzero. The nonconstant polynomial 1 + Xg is a unit in A. It is coprime to g, so its inverse lies outside k[X, 1/g]. Thus no finite list generates A over k.

## Use in Question 2.18

For a polynomial ring over an affine domain, inverting the variable preserves dimension. This provides a dimension input for the component comparison in Question 2.18 of Cummings and Da Silva. <https://arxiv.org/html/2612.22507v1#S2.E18>

## References

- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/AffineDomainLocalizationDimension.ringKrullDim_away_eq`
