---
slug: he-tubbenhauer-2025-unit-induced-tensor-summand
bibkey: he2025tensor
doi: 10.48550/arXiv.2508.04054
url: https://arxiv.org/abs/2508.04054v1
triage: theorem
motivation_gids:
  - D5/S3/HomologicalAlgebra/TensorNullSummand.result
---

# A unit-induced direct summand in a tensor power of a monoid representation

## Problem

David He and Daniel Tubbenhauer state Conjecture 3A.2 on page 11 of *Tensor powers of representations of (diagram) monoids*. [Pinned arXiv v1 PDF](https://arxiv.org/pdf/2508.04054v1#page=11) · [Library note](../Library/Semigroups/he2025tensor.md)

> Let V be a kM-module on which no element apart from 1 ∈ M acts as identity, then there is some n ∈ ℕ such that V^{⊗n} contains a direct summand of the form Ind(W) for a kG-module W.

Let $M$ be a finite monoid with unit group $G=M^\times$, and let $V$ be a finite-dimensional unital representation $\rho$ over an algebraically closed field $k$ of arbitrary characteristic, including characteristic zero. The action of $M$ on $\operatorname{Ind}(W)$ agrees with $W$ on the units and sends every nonunit to the zero endomorphism. The target requires a nonzero direct summand of this form.

| Source clause | Lean counterpart |
| --- | --- |
| Finite monoid, algebraically closed field, finite-dimensional unital representation | `claim` quantifies over `k`, `M`, and `V`, with `Field`, `IsAlgClosed`, `Monoid`, `Finite`, `AddCommGroup`, `Module`, and `FiniteDimensional` instances and `ρ : Representation k M V`. |
| Only the monoid identity acts as the identity | `∀ m : M, ρ m = 1 → m = 1` |
| A direct summand in some tensor power | `∃ n : ℕ, HasIndSummand ρ n`. For `A := tensorPowerRep ρ n`, the witnesses are submodules `L` and `C` of `TensorPower k n V`, with `L ≠ ⊥`, `IsCompl L C`, and invariance of both submodules under every `A m`. |
| Summand of the form $\operatorname{Ind}(W)$ | The invariance witness `hL` defines `A.subrepresentation L hL`. Its restriction along `Units.coeHom M` equals `W : Representation k Mˣ L`. Its action at every nonunit is zero. |

For $V=0$, every action equals the identity endomorphism of the zero space, so the premise forces $M=\{1\}$. The degree-zero tensor power is $k$ and supplies the nonzero summand. Every positive tensor power is zero in that case. For $V\ne 0$, the construction gives positive degree.

## Verified locator

Conjecture 3A.2 and the definition of $\operatorname{Ind}(W)$ appear together in §3A, p. 11. [arXiv:2508.04054v1](https://arxiv.org/pdf/2508.04054v1#page=11) · [DOI 10.48550/arXiv.2508.04054](https://doi.org/10.48550/arXiv.2508.04054)

## Motivation

The existing `TensorNullSummand.result` addresses Conjecture 4.2 for nonempty finite semigroups without a two-sided identity and finite-dimensional nonunital representations whose actions are all singular. It gives a one-dimensional zero-action direct summand in a positive tensor power and proves the corresponding indecomposable-summand ratio limit. Conjecture 3A.2 concerns a unital monoid representation in which units can act nontrivially on the summand. [Conjecture 4.2 dossier](ht2508.md)

## Gap

The monoid counting application in equation (3A.1) remains unformalized here. For nonzero $V$, the paper uses the summand and the tensor identity (3A.3) to deduce $b_M(n)\sim b_G(n)$, where $b_M$ and $b_G$ count indecomposable summands with multiplicity for the monoid action and its restriction to $G$, respectively. The staged `claim` ends at the existence of the direct summand.

## Route

Repetition among powers of a nonunit makes an invertible action incompatible with identity reflection. In the nonzero case, a kernel vector and a covector annihilating the image for each nonunit give a pure tensor and a product covector pairing to one in the same positive degree. The diagonal nonunit actions kill the tensor and are annihilated by the covector. On the units, normalized affine matrix coefficients interpolate the delta function at the identity. Expanding the product splits the regular representation in a finite sum of tensor powers, with one component for each interpolation subset.

Tensoring this splitting with the normalized pair gives a splitting of the regular action extended by zero. The image of the constant regular function has a component that is an eigenvector with nonzero eigenvalue for the corresponding compression of the projection. The stable range and kernel of that equivariant endomorphism give $L$ and $C$ in a single tensor power. The action on $L$ restricts to the witness $W$ and vanishes on the nonunits.

## Falsifier

A finite-dimensional unital representation of a finite monoid over an algebraically closed field would refute `claim` if it reflects the identity and none of its tensor powers in natural degree has a nonzero invariant summand with an invariant complement and zero action by all nonunits.

## Evidence

The Lean theorem `result : claim` proves the existence of the invariant direct summand. Its compiled axiom closure is `Classical.choice`, `Quot.sound`, and `propext`. [Lean source](../D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand.lean) · [Scribe source](../Blueprint/D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand.scribe.cs)

The Reg registration is `declared_validated` for the tensor degree $n$ in `HasIndSummand ρ n`. Its intervention replaces $n$ by $n+1$, which fails for the zero representation. [Reg source](../Reg/D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand.lean)

## Triage

Theorem target for the general arbitrary-characteristic statement of Conjecture 3A.2, with a nonzero summand and natural tensor degree. [Issue #44291](https://github.com/the-omega-institute/trureturing/issues/44291)

## ASSUMED-UNVERIFIED

Global publication and citation-index coverage for Conjecture 3A.2 are unverified.
