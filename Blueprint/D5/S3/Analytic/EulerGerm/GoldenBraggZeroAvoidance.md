# Fibonacci peaks and zeros of golden Euler factors

## Abstract

Fibonacci frequencies align the phases of golden Euler factors. The resulting zero-free intervals persist on closed right half-planes.

Write P for the primes, phi for the golden ratio and F for the Fibonacci sequence starting at 0 and 1. Set beta(v) = floor((v+1)phi) - 1 - v(1-phi). The sum of p^(-s beta(v)) over natural v starting at zero is L(p,s). The variables x and t denote the real and imaginary parts of s.

**Definition 1.1 (Centers of the peaks).**

$$\forall p\in P, \forall m\in \mathbb{Z}, \forall k\in \mathbb{N}, \operatorname{c}(p,m,k)=\frac{2\pi m\operatorname{F}(k)}{\operatorname{log}(p)}$$

*Formalization.* `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.braggFreq` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiplication by log p turns the center into a whole number of turns. A negative harmonic reflects the center across zero.

**Definition 1.2 (Geometric decay).**

$$\forall p\in P, \forall x\in \mathbb{R}, \operatorname{r}(p,x)=p^{-x\varphi}$$

*Formalization.* `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.braggRatio` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The floor lies between v+1 and 2v+1 inclusive. Thus beta(v) lies between v phi and v phi squared. For x positive, the modulus of term v is at most r(p,x) to the power v.

**Definition 1.3 (Residual phase per index).**

$$\forall m\in \mathbb{Z}, \forall k\in \mathbb{N}, \operatorname{d}(m,k)=2\pi \lvert m \rvert\varphi^{-k}$$

*Formalization.* `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.braggDefect` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtracting phi F(k) from F(k+1) gives (1-phi)^k. Since beta(v) differs from v phi by an integer, m F(k) beta(v) equals an integer minus m v (1-phi)^k. At the center the angle in the exponential therefore reduces to 2 pi m v (1-phi)^k modulo whole turns.

**Definition 1.4 (Error at a displaced frequency).**

$$\forall p\in P, \forall x\in \mathbb{R}, \forall m\in \mathbb{Z}, \forall k\in \mathbb{N}, \forall t\in \mathbb{R}, \operatorname{B}(p,x,m,k,t)=\frac{\operatorname{r}(p,x)}{(1-\operatorname{r}(p,x))^{2}}(\operatorname{d}(m,k)+\varphi^{2}\operatorname{log}(p)\lvert t-\operatorname{c}(p,m,k) \rvert)$$

*Formalization.* `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.braggBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Moving from the center to t adds the angle -(t-c(p,m,k)) log(p) beta(v). Its magnitude is at most v times the second term in parentheses.

**Definition 1.5 (Signed radius at error one).**

$$\forall p\in P, \forall x\in \mathbb{R}, \forall m\in \mathbb{Z}, \forall k\in \mathbb{N}, \operatorname{R}(p,x,m,k)=\frac{\frac{(1-\operatorname{r}(p,x))^{2}}{\operatorname{r}(p,x)}-\operatorname{d}(m,k)}{\varphi^{2}\operatorname{log}(p)}$$

*Formalization.* `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.braggRadius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For positive x the bound B is at most one exactly when the distance to the center is at most R. A negative R gives an empty interval.

**Theorem 1.6 (Constructive interference).**

$$\forall p\in P, \forall x\in \mathbb{R}, \forall m\in \mathbb{Z}, \forall k\in \mathbb{N}, \forall t\in \mathbb{R}, \lvert \operatorname{L}(p,x+it)-\operatorname{L}(p,x) \rvert\leq \operatorname{B}(p,x,m,k,t)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.golden_bragg_deviation_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The chord from one to a unit complex exponential has length at most the absolute angle. Apply this to the reduced phase and sum the majorant using the sum of v r^v, which is r/(1-r)^2 for 0 < r < 1. At the center the error is bounded by r/(1-r)^2 times the defect. For nonpositive x the series diverge and their assigned sums are both zero. At x = 0 division by zero also has value zero.

**Theorem 1.7 (Convergence, positive real parts and strict separation).**

$$\begin{aligned}\forall p\in P, \forall x\in \mathbb{R}, 0<x \implies \forall m\in \mathbb{Z}, 1<\operatorname{Re}(\operatorname{L}(p,x)) \land \\\lim_{k\to \infty}\operatorname{L}(p,x+i\operatorname{c}(p,m,k))=\operatorname{L}(p,x) \land \\(\exists j\in \mathbb{N}, \forall k\in \mathbb{N}, j\leq k \implies 0<\operatorname{R}(p,x,m,k)) \land \\\forall k\in \mathbb{N}, (\forall t\in \mathbb{R}, \operatorname{Re}(\operatorname{L}(p,x))-\operatorname{B}(p,x,m,k,t)\leq \operatorname{Re}(\operatorname{L}(p,x+it)) \land \\(\operatorname{B}(p,x,m,k,t)<\operatorname{Re}(\operatorname{L}(p,x)) \implies 0<\operatorname{Re}(\operatorname{L}(p,x+it)) \land \operatorname{L}(p,x+it)\neq 0)) \land \\(\forall s\in \mathbb{C}, x\leq \operatorname{Re}(s) \land \lvert \operatorname{Im}(s)-\operatorname{c}(p,m,k) \rvert\leq \operatorname{R}(p,x,m,k) \implies 0<\operatorname{Re}(\operatorname{L}(p,s)) \land \operatorname{L}(p,s)\neq 0) \land \\\forall s\in \mathbb{C}, x\leq \operatorname{Re}(s) \land \operatorname{L}(p,s)=0 \implies \operatorname{Re}(\operatorname{L}(p,\operatorname{Re}(s)))\leq \operatorname{B}(p,\operatorname{Re}(s),m,k,\operatorname{Im}(s)) \land \operatorname{R}(p,x,m,k)<\lvert \operatorname{Im}(s)-\operatorname{c}(p,m,k) \rvert\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.golden_bragg_zero_avoidance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The defect tends to zero geometrically. The limiting real value exceeds one, so even the endpoints at error one have positive real part. As the real part increases, r decreases and (1-r)^2/r increases. A zero must therefore stay strictly outside the closed interval computed at the left edge of the half-plane.

**Theorem 1.8 (Two zeta tests under strict local bounds).**

$$\begin{aligned}\forall Z:\mathbb{C}\to \mathbb{C}, \operatorname{NF}(Z,\operatorname{H}(\frac{1}{\varphi^{4}})) \land \\(\forall s\in \operatorname{H}(\frac{1}{\varphi^{2}}), \operatorname{Z}(s)=\operatorname{G}(s)) \implies \\\forall s\in \mathbb{C}, \frac{1}{2\varphi^{2}}\leq \operatorname{Re}(s) \land \operatorname{Im}(s)\neq 0 \land \\(\forall p\in P, p\leq 3 \implies \exists m\in \mathbb{Z}, \exists k\in \mathbb{N}, \operatorname{B}(p,\operatorname{Re}(s),m,k,\operatorname{Im}(s))<\operatorname{Re}(\operatorname{L}(p,\operatorname{Re}(s)))) \implies \\\operatorname{An}(Z,s) \land (\operatorname{Z}(s)=0 \iff \operatorname{zeta}(\varphi^{2}s)=0 \lor \operatorname{zeta}(\varphi^{3}s)=0)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.golden_bragg_critical_zeros` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write H(a) for the open half-plane Re(s) > a, NF for meromorphy in normal form and An for complex analyticity at a point. G is the product of L over all primes. Away from the real axis, only two local factors can add zeros to the two scaled zeta tests here. For each of 2 and 3, choose a harmonic and index that make B smaller than the real part of L at the corresponding real argument. This leaves the local factor with positive real part. The closed windows qualify because there B is at most one and the real value exceeds one.

## References

- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.braggBound`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.braggDefect`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.braggFreq`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.braggRadius`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.braggRatio`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.golden_bragg_critical_zeros`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.golden_bragg_deviation_bound`
- Truth anchor: `D5/S3/Analytic/EulerGerm/GoldenBraggZeroAvoidance.golden_bragg_zero_avoidance`
- Dependency: [D5/S3/Analytic/EulerGerm/GoldenGermCriticalStripZeros](GoldenGermCriticalStripZeros.md)
- Dependency: [D5/S3/Analytic/EulerGerm/LocalFactorUniversalScaling](LocalFactorUniversalScaling.md)
