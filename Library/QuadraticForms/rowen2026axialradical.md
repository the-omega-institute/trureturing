---
bibkey: rowen2026axialradical
authors: Louis Halle Rowen
year: 2026
title: "The axial radical"
doi: 10.48550/arXiv.2611.29405
url: https://arxiv.org/abs/2611.29405v1
claim: "Question 5.1(3) asks for a nontrivial axial algebra A whose canonical minimal orthogonality relation satisfies A-perp = A."
strata_touched:
  - D5/S3/QuadraticForms/RowenTotalAxialOrthogonality
license: citation-only
triage: anchor
---

# Rowen on total canonical orthogonality

## Verified locator

The cited text is version 1 of *The axial radical*, dated 22 November 2026, at https://arxiv.org/abs/2611.29405v1. The arXiv DOI is 10.48550/arXiv.2611.29405. [Version 1 full text](https://arxiv.org/html/2611.29405v1)

> Does there exist a nontrivial example for which $A^{\perp}=A$?

Here $A^{\perp}$ is relative to the canonical minimal orthogonality associated with the specified generating axes $X$. [Question 5.1(3)](https://arxiv.org/html/2611.29405v1#S5.I1.i3)

- Section 2 takes a commutative Noetherian integral domain $C$ with $1/2$, a faithful commutative $C$-algebra, and a finite spectrum containing 0 and 1 with unit differences between distinct elements. The product need not be associative. An axis is a nonzero idempotent with $\prod_{\lambda\in S}(L_x-\lambda\,\mathrm{id})=0$. An axis is primitive when its 1-eigenspace is $Cx$. Eigenspaces at spectral scalars may vanish. Axiality requires a countable generating set of axes. [Definitions and notation 2.1](https://arxiv.org/html/2611.29405v1#S2.Thmprop1)
- The three basic fusion rules require closure of $A_0(x)$ under products, closure of $A_0(x)+A_1(x)$ under products, and preservation of each $A_\rho(x)$ by left multiplication by an element of $A_0(x)+A_1(x)$. [Remark 2.3](https://arxiv.org/html/2611.29405v1#S2.Thmprop3)
- Orthogonality contains the pairs from distinct eigenspaces at each chosen axis, is symmetric, is closed under linear combinations, and satisfies $u\perp yv\Rightarrow yu\perp v$ for arbitrary $y\in A$. Symmetry gives the reverse transfer. The radical is an ideal by Lemma 3.5. Intersecting all admissible relations gives the staged closure since the intersection satisfies the four conditions and each stage lies in every admissible relation. [Definition 3.4](https://arxiv.org/html/2611.29405v1#S3.Thmprop4) · [Lemma 3.5](https://arxiv.org/html/2611.29405v1#S3.Thmprop5) · [Definition 3.6](https://arxiv.org/html/2611.29405v1#S3.Thmprop6)
- Remark 3.11 raises the possibility $A^\perp=A$ and observes that $A^\perp$ is contained in every Frobenius radical. Question 5.1(2) separately raises anisotropy for Monster type. [Remark 3.11](https://arxiv.org/html/2611.29405v1#S3.Thmprop11) · [Question 5.1(2)](https://arxiv.org/html/2611.29405v1#S5.I1.i2)

## Related example

Bo Peng's two-dimensional example has $a^2=a,\ ab=2b,\ b^2=b$ and concerns equality of the axis-avoiding and Jacobson radicals. For the rational instance, Rowen's distinct-eigenspace seeds give $a\perp b$ at $a$ and $a-2b\perp b$ at $b$. They force $b\perp A$. The multiplication-preserving projection to the $a$-coordinate gives an admissible relation by testing whether the product of the two coordinates vanishes, so the canonical radical is exactly $\mathbb Qb$. Also $(a-2b)^2=a-4b$ lies outside the zero eigenspace of $L_b$. [Peng, arXiv:2608.28653v1, §2](https://arxiv.org/html/2608.28653v1#S2)
