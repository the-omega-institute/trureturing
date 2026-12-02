# Two-Level Laguerre Splitting

## Abstract

Two weak Laguerre tests along the finite derivative tower force real splitting.

**Definition 1.1 (A nonnegative defect at each critical point).**

$$\forall p\in \mathbb{R}[X], \forall r\in \mathbb{R}, \operatorname{E}(p, r) = \operatorname{ite}(p(r) = 0, 0, 2\lfloor \frac{\operatorname{K}(p, r)}{2}\rfloor + \operatorname{ite}(\operatorname{Odd}(\operatorname{K}(p, r)) \land 0 < p(r)\operatorname{H}(p, r), 2, 0))$$

*Formalization.* `D5/S3/Zeros/Symmetry/RolleCriticalDefect.criticalDefect` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write D(p)=p', K(p,r) for the multiplicity of r in p', and H(p,r) for the value at r of the K(p,r)th derivative of p'. Thus H is the first nonzero derivative value when p' is a nonzero polynomial. The natural number E(p,r) is criticalDefect. The operation ite selects its second or third argument according to its first. The floor is natural division by two. Common roots have defect zero. Noncritical points also have defect zero. At a nonzero critical value of even multiplicity k the defect is k. For odd k it is k+1 when p(r)H(p,r) is positive and k-1 when it is negative.

**Theorem 1.2 (Exact accounting without simple critical points).**

$$\forall p\in \mathbb{R}[X], \operatorname{D}(p) \neq 0 \Rightarrow \operatorname{R}(p) + \sum_{r \in \operatorname{C}(\operatorname{D}(p))} \operatorname{E}(p, r) = \operatorname{R}(\operatorname{D}(p)) + 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Symmetry/RolleCriticalDefect.roots_card_add_critical_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here R(q) counts all real roots of q with algebraic multiplicity, and C(q) is its finite set of distinct real roots. The polynomial p is any nonconstant real polynomial, with either sign of its leading coefficient. Neither p nor its derivative is assumed real-rooted. Every defect is an even natural number. The linear case has an empty critical sum and exactly one real root.

The Cauchy index of p'/p is the number of distinct real roots of p. Whole-line index reciprocity shows that this count plus the index of p/p' is one: the degree sum is odd and the leading coefficient signs of p and p' agree. The existing one-sided polynomial signs and Cauchy-index theorems supply this step. At a common root the multiplicities of p and p' differ by one and the index of p/p' has zero jump. At every other point the defect equals the derivative multiplicity plus that jump. Summing this pointwise balance over the union of the two finite real-root sets proves the natural-number identity.

The proof uses classical Sturm-Cauchy index methods. Related literature on nonreal-zero counts includes Ki and Kim, On the number of nonreal zeros of real entire functions and the Fourier-Polya conjecture, Duke Mathematical Journal 104, pages 45-73, https://doi.org/10.1215/S0012-7094-00-10413-9. The theorem isolates the missing critical-point conditions in polynomial Jensen and heat-flow applications. It supplies no estimate of those critical values for the theta heat source and no bound on the de Bruijn-Newman constant.

**Definition 1.3 (The first Laguerre polynomial).**

$$\forall p\in \mathbb{R}[X], \operatorname{A}(p) = \operatorname{D}(p)^{2} - p\operatorname{D}(\operatorname{D}(p))$$

*Formalization.* `D5/S3/Zeros/Symmetry/RolleCriticalDefect.firstLaguerre` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write D(q) for the formal derivative, A(q) for firstLaguerre(q), and J(p,j) for the jth formal derivative of p. The first generalized Laguerre expression is A(q)(x)=q'(x)^2-q(x)q''(x).

**Definition 1.4 (The second Laguerre numerator).**

$$\forall p\in \mathbb{R}[X], \operatorname{B}(p) = 3\operatorname{D}(\operatorname{D}(p))^{2} - 4\operatorname{D}(p)\operatorname{D}(\operatorname{D}(\operatorname{D}(p))) + p\operatorname{D}(\operatorname{D}(\operatorname{D}(\operatorname{D}(p))))$$

*Formalization.* `D5/S3/Zeros/Symmetry/RolleCriticalDefect.secondLaguerreNumerator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write B(q) for secondLaguerreNumerator(q). The second generalized Laguerre expression is B(q)/12; keeping its integer numerator does not change nonnegativity.

**Theorem 1.5 (Two weak tests along the derivative tower suffice).**

$$\forall p\in \mathbb{R}[X], (\forall j\in \mathbb{N}, j + 2 \le \operatorname{natDegree}(p) \Rightarrow \forall x\in \mathbb{R}, 0 \le \operatorname{A}(\operatorname{J}(p, j))(x)) \land (\forall j\in \mathbb{N}, j + 4 \le \operatorname{natDegree}(p) \Rightarrow \forall x\in \mathbb{R}, 0 \le \operatorname{B}(\operatorname{J}(p, j))(x)) \Rightarrow \operatorname{Splits}(p)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Symmetry/RolleCriticalDefect.splits_of_two_laguerre_tower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real polynomial p of actual degree N, assume A(J(p,j))(x) is nonnegative for all real x whenever j+2 is at most N, and B(J(p,j))(x) is nonnegative whenever j+4 is at most N. Then p splits over the reals. Zero polynomials, constants, linear polynomials and repeated roots are included. The zero polynomial splits by the algebraic convention; the equivalent description that all complex zeros are real requires p to be nonzero. The degree cutoffs avoid truncated subtraction and omit derivative levels unnecessary for the induction.

The decisive local step excludes a repeated root r of p' with p(r) nonzero. If its multiplicity is two, A(p) vanishes at r but has nonzero derivative, contradicting a local minimum. If its multiplicity k is at least three, factor A(p)=(X-r)^(k-1)v and B(p)=(X-r)^(k-3)w. Their residual values satisfy w(r)=-(k-1)(k-2)v(r) with v(r) nonzero. Continuity from the right and the two nonnegative expressions force both residual values to be nonnegative, a contradiction.

Induct on actual degree. The derivative inherits the two tests and splits by induction. Every repeated critical root is common, and at a simple critical root A(p)(r)=-p(r)p''(r) is nonnegative. Thus every critical defect vanishes. The exact Rolle identity gives R(p)=R(p')+1=N, which is equivalent to real splitting.

Chamberland, When Are All the Zeros of a Polynomial Real and Distinct?, American Mathematical Monthly 127 (2020), 449-451, https://chamberland.math.grinnell.edu/papers/zeros4.pdf, gives a related strict first-level criterion. Weak first-level tests alone fail, for example for X^4-1. The second-level test here controls flat critical points. This finite-polynomial sufficiency theorem assumes no Riemann hypothesis. Applying it to theta-source Jensen polynomials requires an independent supplier of both inequalities at every required derivative level; no such theta estimate or de Bruijn-Newman bound is asserted.

## References

- Truth anchor: `D5/S3/Zeros/Symmetry/RolleCriticalDefect.criticalDefect`
- Truth anchor: `D5/S3/Zeros/Symmetry/RolleCriticalDefect.firstLaguerre`
- Truth anchor: `D5/S3/Zeros/Symmetry/RolleCriticalDefect.roots_card_add_critical_defect`
- Truth anchor: `D5/S3/Zeros/Symmetry/RolleCriticalDefect.secondLaguerreNumerator`
- Truth anchor: `D5/S3/Zeros/Symmetry/RolleCriticalDefect.splits_of_two_laguerre_tower`
- Dependency: [D5/S3/Geometry/AlgebraicBoundary/TauCeti/Algebra/Polynomial/Sturm/CauchyIndex/Sequence](../../Geometry/AlgebraicBoundary/TauCeti/Algebra/Polynomial/Sturm/CauchyIndex/Sequence.md)
- Dependency: [D5/S3/Geometry/AlgebraicBoundary/TauCeti/FieldTheory/IsRealClosed/Real](../../Geometry/AlgebraicBoundary/TauCeti/FieldTheory/IsRealClosed/Real.md)
