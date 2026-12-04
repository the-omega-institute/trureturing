# Cosine differentiation in Chorge–Dixit–Kumar Corollary 5.3

## Abstract

Two integrations by parts justify complex differentiation of the cosine series. At k=1 and w=1 the last addend in (5.8) makes the printed right side exceed the left side by π/2.

**Definition 1.1 (Improper cosine integral).**

$$\forall n: \mathbb{N}, \forall f: \mathbb{R} \to \mathbb{C}, \operatorname{J}\left(n, f\right) = \lim_{T\to+\infty} \int_{0}^{T}f(t)\operatorname{cos}\left(2\pi(n + 1)t\right) dt$$

*Formalization.* `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.cosineIntegral` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

The Lean index n starts at zero and corresponds to m=n+1 in the paper.

**Definition 1.2 (Cosine series).**

$$\forall f: \mathbb{R} \to \mathbb{C}, \operatorname{S}\left(f\right) = \sum_{n = 0}^{\infty}\operatorname{J}\left(n, f\right)$$

*Formalization.* `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.cosineSeries` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

The series sums the separately evaluated improper integrals.

**Definition 1.3 (Principal power kernels).**

$$\forall w: \mathbb{C}, \forall z: \mathbb{C}, \forall t: \mathbb{R}, \operatorname{P}\left(w, z, t\right) = \frac{1}{(t-iw)^{2z + 1}} + \frac{1}{(t + iw)^{2z + 1}}$$

*Formalization.* `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.powerPair` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

Both complex powers use the principal branch.

**Definition 1.4 (Principal logarithmic kernels).**

$$\forall k: \mathbb{N}, \forall w: \mathbb{C}, \forall t: \mathbb{R}, \operatorname{Q}\left(k, w, t\right) = \frac{\operatorname{log}\left(t-iw\right)^{k}}{t-iw} + \frac{\operatorname{log}\left(t + iw\right)^{k}}{t + iw}$$

*Formalization.* `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.logPair` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

Both logarithms are principal.

**Definition 1.5 (Addend in the printed equation).**

$$\forall k: \mathbb{N}, \forall w: \mathbb{C}, \operatorname{A}\left(k, w\right) = \frac{(-2)^{k-2}(\operatorname{log}\left(-iw\right)^{k}-\operatorname{log}\left(iw\right)^{k})}{iw}$$

*Formalization.* `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.printedCorrection` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

The exponent k−2 is an integer, including at k=0 and k=1.

**Definition 1.6 (Printed derivative limit).**

$$\forall k: \mathbb{N}, \forall w: \mathbb{C}, \operatorname{B}\left(k, w\right) = \lim_{z\to0} \frac{d^{k}}{dz^{k}}\operatorname{S}\left((t\mapsto\operatorname{P}\left(w, z, t\right))\right)$$

*Formalization.* `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.printedLeft` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

The derivative is taken over ℂ before the limit through the punctured neighborhood of zero.

**Definition 1.7 (Printed right-hand side).**

$$\forall k: \mathbb{N}, \forall w: \mathbb{C}, \operatorname{C}\left(k, w\right) = (-2)^{k}\operatorname{S}\left((t\mapsto\operatorname{Q}\left(k, w, t\right))\right) + \operatorname{A}\left(k, w\right)$$

*Formalization.* `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.printedRight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

The printed formula adds A(k,w) to the scaled logarithmic cosine series.

**Definition 1.8 (Corollary 5.3, equation (5.8)).**

$$claim = (\forall k: \mathbb{N}, \forall w: \mathbb{R}, 0 < w \implies \operatorname{B}\left(k, w\right) = \operatorname{C}\left(k, w\right))$$

*Formalization.* `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

The printed claim quantifies over all natural orders and all positive real parameters.

**Theorem 1.9 (Corrected identity on the right half-plane).**

$$\forall k: \mathbb{N}, \forall w: \mathbb{C}, 0 < \operatorname{Re}\left(w\right) \implies (\forall z: \mathbb{C}, \left\lVert z \right\rVert < \frac{1}{8} \implies (\forall n: \mathbb{N}, \lim_{T\to+\infty} \int_{0}^{T}(t\mapsto\operatorname{P}\left(w, z, t\right))(t)\operatorname{cos}\left(2\pi(n + 1)t\right) dt = \operatorname{J}\left(n, (t\mapsto\operatorname{P}\left(w, z, t\right))\right)) \land \operatorname{Summable}\left((n\mapsto\operatorname{J}\left(n, (t\mapsto\operatorname{P}\left(w, z, t\right))\right))\right)) \land ((\forall n: \mathbb{N}, \lim_{T\to+\infty} \int_{0}^{T}(t\mapsto\operatorname{Q}\left(k, w, t\right))(t)\operatorname{cos}\left(2\pi(n + 1)t\right) dt = \operatorname{J}\left(n, (t\mapsto\operatorname{Q}\left(k, w, t\right))\right)) \land \operatorname{Summable}\left((n\mapsto\operatorname{J}\left(n, (t\mapsto\operatorname{Q}\left(k, w, t\right))\right))\right)) \land \lim_{z\to0} \frac{d^{k}}{dz^{k}}\operatorname{S}\left((t\mapsto\operatorname{P}\left(w, z, t\right))\right) = (-2)^{k}\operatorname{S}\left((t\mapsto\operatorname{Q}\left(k, w, t\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.corrected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

For fixed k and w with positive real part, the improper power integrals exist and their values are summable for every |z|<1/8. The improper logarithmic integrals also exist and their values are summable. The complex derivative limit equals the logarithmic series scaled by (−2)^k.

The imaginary parts of t−iw and t+iw are −Re(w) and Re(w), so both paths avoid the principal branch cut. Two integrations by parts express each integral as minus the sum of a boundary derivative at zero and an integral of the second spatial derivative, divided by (2π(n+1))². An integrable bound on the second derivative and its parameter derivatives gives a summable bound in n and justifies complex differentiation of the series.

**Theorem 1.10 (Refutation of equation (5.8)).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shashank Chorge, Atul Dixit, and Gaurav Kumar (2026). *An inversion formula for the Lambert series of log^k(n), a mean-value theorem, and the Mittag-Leffler function E_{2,b}(z)*. URL: <https://arxiv.org/abs/2612.05967v1>.

*Commentary.*

At k=1 and w=1 the principal logarithms at −i and i are −iπ/2 and iπ/2. The printed addend is π/2. The corrected identity then gives printed left minus printed right equal to −π/2.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.claim`
- Truth anchor: `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.corrected`
- Truth anchor: `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.cosineIntegral`
- Truth anchor: `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.cosineSeries`
- Truth anchor: `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.logPair`
- Truth anchor: `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.powerPair`
- Truth anchor: `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.printedCorrection`
- Truth anchor: `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.printedLeft`
- Truth anchor: `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.printedRight`
- Truth anchor: `D5/S3/Analytic/Fourier/ChorgeCosineRefutation.result`
