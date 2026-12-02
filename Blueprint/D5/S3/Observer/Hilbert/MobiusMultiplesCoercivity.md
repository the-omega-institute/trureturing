# Weighted finite multiples inversion

## Abstract

Finite upper-divisibility inversion yields a weighted energy estimate with linear cutoff loss.

All sums use the same natural cutoff N and the same complex coefficient sequence b. Only positive indices at most N enter. Let mu be the ordinary integer Mobius function. The square of its complex absolute value is its pointwise real square.

**Definition 1.1 (Truncated multiples transform).**

$$\forall N\in \mathbb{N}, \forall b:\mathbb{N}\to \mathbb{C}, \forall n\in \mathbb{N}, X_{N}(b;n)=\sum_{1\le d\le N,n\mid d}b_{d}$$

*Formalization.* `D5/S3/Observer/Hilbert/MobiusMultiplesCoercivity.multipleTransform` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

X_N(b;n) sums b_d over the positive multiples of n not exceeding N. For n positive it is equally sum_(1<=k<=N/n)b_(n*k). At n=0 the filtered positive window is empty.

**Definition 1.2 (Exact divisor weight).**

$$\forall d\in \mathbb{N}, A(d)=\sum_{n\mid d}n^{2}\lvert \operatorname{mu}(\frac{d}{n})\rvert ^{2}$$

*Formalization.* `D5/S3/Observer/Hilbert/MobiusMultiplesCoercivity.mobiusDivisorWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum is over the positive divisors of d; at d=0 the divisor set is empty by convention. Thus A(d)=sum_(n|d)n^2 mu(d/n)^2.

**Theorem 1.3 (Linear cutoff estimate).**

$$\forall N\in \mathbb{N}, \forall b:\mathbb{N}\to \mathbb{C}, \sum_{1\le n\le N}n^{3}\lvert b_{n}\rvert ^{2}\le N\sum_{1\le d\le N}A(d)\lvert X_{N}(b;d)\rvert ^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/MobiusMultiplesCoercivity.weighted_multiple_inversion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite Mobius inversion on multiples gives b_n=sum_(n|d,d<=N)mu(d/n)X_N(b;d). The coefficient of b_r in the expanded sum is sum_(n|d|r)mu(d/n), equal to one for r=n and zero otherwise. The proof uses the standard Mobius-zeta convolution cancellation after the exact substitution d=n*k.

Cauchy-Schwarz over precisely floor(N/n) multiples bounds |b_n|^2 by floor(N/n) times sum_(n|d,d<=N)mu(d/n)^2 |X_N(b;d)|^2. The arithmetic row budget n floor(N/n)<=N then gives the factor N after multiplication by n^3. Interchanging the two finite sums produces the exact divisor weight A(d). No harmonic sum is introduced. The estimate includes N=0, when both sides vanish.

For finite Nyman coefficients c_n, set b_n=c_n/n^2 on the positive window. Then the left side becomes sum_(n<=N)|c_n|^2/n. Converting the right side into the complete jump energy further requires A(d)<=(5/2)J_2(d), the Jordan divisor identity and the actual jump-energy Gram expansion. The estimate above proves the finite inversion and row-budget step; it does not prove the numerical (15/pi^2)N jump bound or the (75/pi^2)N actual-synthesis coercivity theorem.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/MobiusMultiplesCoercivity.mobiusDivisorWeight`
- Truth anchor: `D5/S3/Observer/Hilbert/MobiusMultiplesCoercivity.multipleTransform`
- Truth anchor: `D5/S3/Observer/Hilbert/MobiusMultiplesCoercivity.weighted_multiple_inversion`
