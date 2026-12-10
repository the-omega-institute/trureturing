# An explicit positive-time density for uniform average mixing on the eight-vertex path

## Abstract

An explicit smooth probability density gives uniform average mixing on the eight-vertex path.

**Theorem 1.1 (A squared-sinc sampling density).**

$$\begin{aligned}a = 2 \cdot \operatorname{cos}\left(\frac{2 \cdot \pi}{9}\right),\quad b = 2 \cdot \operatorname{cos}\left(\frac{4 \cdot \pi}{9}\right),\quad \mathit{eta} = \frac{1}{1024}\\\forall t: \mathbb{R}, \operatorname{f}\left(t\right) = \frac{2 \cdot \mathit{eta}}{\pi} \cdot \operatorname{sinc}\left(\mathit{eta} \cdot t\right)^{2} \cdot \left(1 - \frac{\operatorname{cos}\left(2 \cdot a \cdot t + b \cdot t\right) + \operatorname{cos}\left(a \cdot t + 2 \cdot b \cdot t\right) + \operatorname{cos}\left(a \cdot t - b \cdot t\right)}{4}\right) \cdot \left(1 - \frac{\operatorname{cos}\left(a \cdot t + b \cdot t - t\right) + \operatorname{cos}\left(a \cdot t + t\right) + \operatorname{cos}\left(b \cdot t + t\right)}{3}\right)\\\forall t: \mathbb{R}, 0 \le \operatorname{f}\left(t\right),\quad f \in C^{\infty}(0,\infty),\quad \operatorname{IntegrableOn}\left(f, (0,\infty)\right)\\\int_{0}^{\infty}\,\operatorname{f}\left(t\right)\,dt = 1\\\forall r: \operatorname{Fin}\left(8\right), \forall s: \operatorname{Fin}\left(8\right), \int_{0}^{\infty}\,\operatorname{f}\left(t\right) \cdot \operatorname{cos}\left(\left(\lambda_{r} - \lambda_{s}\right) \cdot t\right)\,dt = \operatorname{m}\left(r, s\right)\\\forall u: \operatorname{Fin}\left(8\right), \forall v: \operatorname{Fin}\left(8\right), \int_{0}^{\infty}\,\operatorname{f}\left(t\right) \cdot \operatorname{normSq}\left(\operatorname{exp}\left(i \cdot t \cdot A\right)\left(u, v\right)\right)\,dt = \frac{1}{8}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/VirenP8/ExplicitDensity.result` (`✓ std3`). ∎

*Resolves.* `Problems/viren-2026-p8-explicit-sampling-density` (proved) by `D5/S3/Quantum/Walks/VirenP8/ExplicitDensity.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"viren-2026-p8-explicit-sampling-density","declaration_gid":"D5/S3/Quantum/Walks/VirenP8/ExplicitDensity.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shourya Viren (2026). *Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices*. DOI: [10.48550/arXiv.2612.12347](https://doi.org/10.48550/arXiv.2612.12347). URL: <https://arxiv.org/html/2612.12347v1#S7.p3.1>.

*Commentary.*

Viren asks in the third question of Section 7 whether there is a natural explicit sampling density on the eight-vertex path. The matrix A has entry one for consecutive vertices numbered zero through seven and zero otherwise. The real sinc function equals sin(x)/x away from zero and equals one at zero. Use the restriction of the displayed density to positive times.

In the moment formula, m(r,s) equals one for equal mode indices, minus one eighth for distinct indices of the same parity, and zero for opposite parities. Lambda at mode r is twice the cosine of (r+1) pi/9. The moment formula holds for every ordered pair of modes numbered zero through seven.

The cosine upper bound of one makes each trigonometric factor nonnegative. Multiplication by a character for an eigenvalue difference shifts the terms of the product on an integer lattice. The constant coefficient after the shift has numerator 48, minus 6, or 0 over denominator 48. The same computation applies to every ordered pair.

The bound on the lattice indices reduces frequency separation to the integer box of radius ten in the first two coordinates. Rational bounds from the cubic for a and the identity b = a squared minus two give integer approximations at scale one million with error at most one in each scaled coordinate. The nonzero residues stay at least 2500 from multiples of one million, and the perturbation is at most 20. The triangular Fourier transform of the squared-sinc window therefore retains precisely the zero frequency. Evenness of the cosine-weighted integrands gives the factor of two on the positive half-line.

The Dirichlet sine vectors diagonalize the consecutive-vertex adjacency. Expanding the squared complex modulus gives the ordered cosine sum. Completeness of the sine projectors and its reversal-signed form give the two parity contributions. The sum of the squares of the projectors is (2 plus the equality indicator plus the reversal indicator) divided by 18. Combining these sums with the target moments gives one eighth for every pair of vertices.

## References

- Truth anchor: `D5/S3/Quantum/Walks/VirenP8/ExplicitDensity.result`
