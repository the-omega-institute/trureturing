# A uniform positive-source obstruction for even-square Jensen rows

## Abstract

One positive even four-atom probability source violates the second Laguerre inequality in every degree at least three.

**Definition 1.1 (Paired atomic moments).**

$$\forall n\in \mathbb{N}, \forall w\in \operatorname{Fin}(n) \Rightarrow \mathbb{R}, \forall a\in \operatorname{Fin}(n) \Rightarrow \mathbb{R}, \forall k\in \mathbb{N}, \operatorname{sourceMoment}(w, a, k) = \operatorname{sum}(\operatorname{Fin}(n), i \mapsto \frac{\operatorname{w}(i)}{2} ((\operatorname{a}(i))^{2 k} + (-\operatorname{a}(i))^{2 k}))$$

*Formalization.* `D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction.sourceMoment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The source places mass w(i)/2 at each of a(i) and -a(i). Positive weights with sum one therefore describe an even probability measure; coincident atoms are allowed. The formula is its moment of order 2k, expressed as a finite integral. All its moments exist.

**Definition 1.2 (The normalized even-square row).**

$$\forall n\in \mathbb{N}, \forall w\in \operatorname{Fin}(n) \Rightarrow \mathbb{R}, \forall a\in \operatorname{Fin}(n) \Rightarrow \mathbb{R}, \forall d\in \mathbb{N}, \operatorname{sourceJensen}(w, a, d) = \operatorname{comp}(\operatorname{jensenPolynomial}(k \mapsto \operatorname{factorial}(k) \frac{\operatorname{sourceMoment}(w, a, k)}{\operatorname{factorial}(2 k)}, d, 0), \operatorname{C}(\operatorname{inv}(d)) X)$$

*Formalization.* `D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction.sourceJensen` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here J is the binomial Jensen polynomial jensenPolynomial, with shift zero. Its input at index k is k! times the even moment divided by (2k)!. Composition with X/d gives coefficients (d falling k) m(k)/(d^k (2k)!). This is the even-square source convention of NormalizedJensenDegreeLowering, with arbitrary finite source moments in place of the fixed theta moments. It is not the full Taylor cosine Jensen convention.

**Definition 1.3 (The proposed universal source supplier).**

$$claim \iff (\forall n\in \mathbb{N}, \forall w\in \operatorname{Fin}(n) \Rightarrow \mathbb{R}, \forall a\in \operatorname{Fin}(n) \Rightarrow \mathbb{R}, (\forall i\in \operatorname{Fin}(n), 0 < \operatorname{w}(i)) \Rightarrow (\operatorname{sum}(\operatorname{Fin}(n), i \mapsto \operatorname{w}(i)) = 1) \Rightarrow (\exists d\in \mathbb{N}, (3 \le d \land 0 \le \operatorname{eval}(\operatorname{secondLaguerreNumerator}(\operatorname{sourceJensen}(w, a, d)), 0))))$$

*Formalization.* `D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

B(p)=3(p'')^2-4p'p'''+p p'''' is secondLaguerreNumerator, twelve times the second generalized Laguerre expression. The assertion asks whether every positive even finite probability source has even one degree d at least three with B(P_d)(0) nonnegative. The proposed degree may depend on the source; its negation exhibits one source failing every degree.

**Theorem 1.4 (One fixed source obstructs every degree).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose paired weights (1/82,81/82) and radii (3,1). The four masses are 1/164 at each of 3 and -3 and 81/164 at each of 1 and -1. The first five even moments are 1,45/41,81/41,405/41,81. For every d at least three the exact value is B(P_d)(0)=-27(d-1)(892d^2-680d-5043)/(470680d^3). Writing d=n+3 changes the quadratic factor to 892n^2+4672n+945, which is strictly positive for every natural n. Thus one fixed probability measure defeats every admissible degree, rather than merely a finite list of degrees. The threshold is sharp: at degree three the value is -27/6724, whereas every polynomial of degree at most two has B(p)(0)=3(p''(0))^2 nonnegative.

The polynomial derivatives are obtained from the coefficients of the existing Jensen transform. Only orders zero through four enter B, but the degree is unrestricted. This excludes a supplier based solely on positivity and evenness of the source. It neither refutes a theta-specific relation nor proves a bound on the de Bruijn-Newman constant. Csordas, Fourier transforms of positive definite kernels and the Riemann xi-Function, arXiv:1309.0055, Theorems 3.5 and 3.7, distinguishes kernel admissibility from the additional positive-definiteness conditions. No priority claim for that distinction or for generalized Laguerre inequalities is made.

## References

- Truth anchor: `D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction.claim`
- Truth anchor: `D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction.result`
- Truth anchor: `D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction.sourceJensen`
- Truth anchor: `D5/S3/Weil/CayleyLaguerre/PositiveSourceLaguerreObstruction.sourceMoment`
- Dependency: [D5/S3/Zeros/Jensen/JensenPolynomialObstruction](../../Zeros/Jensen/JensenPolynomialObstruction.md)
- Dependency: [D5/S3/Zeros/Symmetry/RolleCriticalDefect](../../Zeros/Symmetry/RolleCriticalDefect.md)
